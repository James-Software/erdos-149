#include "../include/canonical.hpp"
#include "../include/coloring.hpp"
#include "../include/constraints.hpp"
#include "../include/graph.hpp"

#include <atomic>
#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

using namespace erdos149;
namespace fs = std::filesystem;

struct WorkUnit {
    int id = 0;
    int case_id = 0;  // 0: t_max=0, 1: t_max=1, 2: t_max=2, 3: deg3
    int start_u = 0;
    SmallGraph g;
    std::array<uint8_t, MAX_SMALL_N> target_deg = {};
    uint32_t deg3_mask = 0;
    uint32_t in_tri_mask = 0;
    bool forbid_triangles = false;
    bool max_one_tri_per_vertex = false;
};

struct UnitResult {
    int unit_id = 0;
    uint64_t raw_monotone_leaves = 0;
    uint64_t passed_connected = 0;
    uint64_t passed_deg3_exact = 0;
    uint64_t passed_ess5ec = 0;
    uint64_t dsatur_gt20 = 0;
    uint64_t sat_escalated = 0;
    uint64_t non20_found = 0;
    int max_dsatur = 0;
    std::vector<CanonKey> unique_before_ess5ec;
    std::vector<CanonKey> unique_eligible;
    std::vector<std::string> hard_graphs;  // serialized graphs with dsatur >= 19 or escalated
};

struct SearchStats {
    int n = 0;
    int n3 = 0;
    int num_units = 0;
    uint64_t raw_monotone_leaves = 0;
    uint64_t passed_connected = 0;
    uint64_t passed_deg3_exact = 0;
    uint64_t passed_ess5ec = 0;
    uint64_t unique_before_ess5ec = 0;
    uint64_t unique_eligible = 0;
    uint64_t dsatur_gt20 = 0;
    uint64_t sat_escalated = 0;
    uint64_t non20_found = 0;
    int max_dsatur = 0;
    double elapsed_sec = 0.0;
};

// Monotone check combining diamond-free, K23-free, C7-C10 short-cycle constraints, and deg-3.
static inline bool can_add_edge_all(const SmallGraph& g, int u, int v,
                                    const std::array<uint8_t, MAX_SMALL_N>& target_deg,
                                    uint32_t deg3_mask, uint32_t in_tri_mask,
                                    bool forbid_triangles, bool enforce_short_cycles) {
    if (g.deg[u] >= target_deg[u] || g.deg[v] >= target_deg[v]) return false;
    uint32_t common = g.adj[u] & g.adj[v];
    if (forbid_triangles && common) return false;
    if (!can_add_edge_diamond_k23(g, u, v)) return false;
    if (enforce_short_cycles && !forbid_triangles && !can_add_edge_short_cycles(g, u, v, in_tri_mask))
        return false;
    if (deg3_mask && !can_add_edge_deg3_monotone(g, u, v, deg3_mask)) return false;
    return true;
}

// Generic recursive expander: either collects WorkUnits at depth `stop_u`, or solves leaves completely.
static void expand_state(SmallGraph& g, int u, int stop_u,
                         const std::array<uint8_t, MAX_SMALL_N>& target_deg,
                         uint32_t deg3_mask, uint32_t in_tri_mask,
                         bool forbid_triangles, bool max_one_tri_per_vertex,
                         int case_id,
                         std::vector<WorkUnit>* collect_units,
                         UnitResult* out_res,
                         std::unordered_set<CanonKey, CanonKey::Hash>* local_before_ec,
                         std::unordered_set<CanonKey, CanonKey::Hash>* local_eligible,
                         bool track_before_ec) {
    int n = g.n;
    while (u < n && g.deg[u] == target_deg[u]) u++;

    if (collect_units && u >= stop_u) {
        WorkUnit wu;
        wu.id = (int)collect_units->size();
        wu.case_id = case_id;
        wu.start_u = u;
        wu.g = g;
        wu.target_deg = target_deg;
        wu.deg3_mask = deg3_mask;
        wu.in_tri_mask = in_tri_mask;
        wu.forbid_triangles = forbid_triangles;
        wu.max_one_tri_per_vertex = max_one_tri_per_vertex;
        collect_units->push_back(wu);
        return;
    }

    if (u == n) {
        out_res->raw_monotone_leaves++;
        if (!g.is_connected()) return;
        out_res->passed_connected++;

        if (deg3_mask && !check_deg3_extension_exact(g)) return;
        if (max_one_tri_per_vertex && !forbid_triangles && !check_short_cycles_exact(g)) return;
        out_res->passed_deg3_exact++;

        bool ess5 = is_essentially_5_edge_connected(g);

        if (track_before_ec) {
            CanonKey ck = Canonicalizer::canonical_key(g);
            local_before_ec->insert(ck);
            if (!ess5) return;
            out_res->passed_ess5ec++;
            auto [it, inserted] = local_eligible->insert(ck);
            if (!inserted) return;  // Already verified this exact isomorphism class in this unit!
        } else {
            if (!ess5) return;
            out_res->passed_ess5ec++;
            CanonKey ck = Canonicalizer::canonical_key(g);
            auto [it, inserted] = local_eligible->insert(ck);
            if (!inserted) return;
        }

        // Exact strong 20-colorability verification on this eligible unique isomorphism class
        auto cr = check_small_k_colorable(g, 20);
        if (cr.dsatur_colors > out_res->max_dsatur) out_res->max_dsatur = cr.dsatur_colors;
        if (cr.dsatur_colors > 20) out_res->dsatur_gt20++;
        if (cr.dsatur_colors >= 18 || cr.needs_sat || !cr.colored_le_k) {
            out_res->hard_graphs.push_back(Graph::from_small(g).serialize());
        }
        if (cr.needs_sat) out_res->sat_escalated++;
        if (!cr.colored_le_k) {
            out_res->non20_found++;
        }
        return;
    }

    int need = target_deg[u] - g.deg[u];
    int avail[MAX_SMALL_N], acnt = 0;
    for (int v = u + 1; v < n; ++v) {
        if (g.deg[v] < target_deg[v]) avail[acnt++] = v;
    }
    if (acnt < need) return;

    // Precompute twin-class signatures (adj, target_deg) BEFORE adding edges from u.
    uint32_t snap_adj[MAX_SMALL_N];
    uint8_t snap_tdeg[MAX_SMALL_N];
    for (int i = 0; i < acnt; ++i) {
        snap_adj[i] = g.adj[avail[i]];
        snap_tdeg[i] = target_deg[avail[i]];
    }

    uint32_t chosen_mask = 0;

    auto choose = [&](auto&& self, int idx, int rem, uint32_t cur_tri_mask) -> void {
        if (rem == 0) {
            // Feasibility check: remaining deficiency of each vertex w > u must be <= # remaining unsaturated vertices
            int rem_verts = 0;
            int sum_rem = 0;
            for (int w = u + 1; w < n; ++w) {
                int d = target_deg[w] - g.deg[w];
                if (d > 0) {
                    rem_verts++;
                    sum_rem += d;
                }
            }
            if (sum_rem & 1) return;  // Parity check
            for (int w = u + 1; w < n; ++w) {
                int d = target_deg[w] - g.deg[w];
                if (d > 0 && d > rem_verts - 1) return;
            }
            expand_state(g, u + 1, stop_u, target_deg, deg3_mask, cur_tri_mask,
                         forbid_triangles, max_one_tri_per_vertex, case_id,
                         collect_units, out_res, local_before_ec, local_eligible, track_before_ec);
            return;
        }
        if (acnt - idx < rem) return;

        int v = avail[idx];

        // Twin-class prefix symmetry breaking (100% lossless)
        bool skip = false;
        for (int j = idx - 1; j >= 0; --j) {
            if (snap_adj[j] == snap_adj[idx] && snap_tdeg[j] == snap_tdeg[idx]) {
                if (!((chosen_mask >> j) & 1u)) skip = true;
                break;
            }
        }

        if (!skip && can_add_edge_all(g, u, v, target_deg, deg3_mask, cur_tri_mask,
                                      forbid_triangles, max_one_tri_per_vertex)) {
            uint32_t new_tri_mask = cur_tri_mask;
            if (max_one_tri_per_vertex) {
                uint32_t common = g.adj[u] & g.adj[v];
                if (common) new_tri_mask |= (1u << u) | (1u << v) | common;
            }
            g.add_edge(u, v);
            chosen_mask |= (1u << idx);
            self(self, idx + 1, rem - 1, new_tri_mask);
            chosen_mask &= ~(1u << idx);
            g.remove_edge(u, v);
        }
        self(self, idx + 1, rem, cur_tri_mask);
    };

    choose(choose, 0, need, in_tri_mask);
}

// Build root WorkUnits for 4-regular diamond-free K23-free graphs (3 disjoint cases t_max = 0, 1, 2).
static std::vector<WorkUnit> build_work_units_4reg(int n, int split_u) {
    std::vector<WorkUnit> units;
    std::array<uint8_t, MAX_SMALL_N> tdeg = {};
    for (int i = 0; i < n; ++i) tdeg[i] = 4;

    // Case 0: t_max = 0 (triangle-free, K23-free)
    if (n >= 10) {
        // Subcase 0A: N(0)={1,2,3,4}, N(1)={0,5,6,7}, N(2)={0,5,8,9}
        {
            SmallGraph g(n);
            for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
            g.add_edge(1, 5); g.add_edge(1, 6); g.add_edge(1, 7);
            g.add_edge(2, 5); g.add_edge(2, 8); g.add_edge(2, 9);
            expand_state(g, 3, split_u, tdeg, 0, 0, true, false, 0, &units, nullptr, nullptr, nullptr, false);
        }
        // Subcase 0B: N(0)={1,2,3,4}, N(1)={0,5,6,7}, N(2)={0,8,9,10}
        if (n >= 11) {
            SmallGraph g(n);
            for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
            g.add_edge(1, 5); g.add_edge(1, 6); g.add_edge(1, 7);
            g.add_edge(2, 8); g.add_edge(2, 9); g.add_edge(2, 10);
            expand_state(g, 3, split_u, tdeg, 0, 0, true, false, 0, &units, nullptr, nullptr, nullptr, false);
        }
    }

    // Case 1: Contains at least one triangle (0,1,2).
    // By Lean theorems `minimal_counterexample_no_bowtie_20`, `no_house_20`, `no_dumbbell_20`,
    // `no_c3_c4_vertex_20`, and `minimal_counterexample_triangle_card_ge_15`:
    //   - {3..8} are pairwise distinct outer neighbors forming an independent set
    //   - N(3)\{0} = {9,10,11} and N(4)\{0} = {12,13,14} are disjoint from {0..8} and from each other
    //   - Hence n >= 15 is mathematically forced!
    if (n >= 15) {
        SmallGraph g(n);
        g.add_edge(0, 1); g.add_edge(0, 2); g.add_edge(1, 2);
        g.add_edge(0, 3); g.add_edge(0, 4);
        g.add_edge(1, 5); g.add_edge(1, 6);
        g.add_edge(2, 7); g.add_edge(2, 8);
        g.add_edge(3, 9); g.add_edge(3, 10); g.add_edge(3, 11);
        g.add_edge(4, 12); g.add_edge(4, 13); g.add_edge(4, 14);
        uint32_t tri_mask = (1u << 0) | (1u << 1) | (1u << 2);
        expand_state(g, 5, std::max(split_u, 7), tdeg, 0, tri_mask, false, true, 1, &units, nullptr, nullptr, nullptr, false);
    }

    return units;
}

// Build root WorkUnits for graphs with n3 >= 2 degree-3 vertices.
// Vertex layout:
//   0             : deg 3
//   1, 2, 3       : deg 4 (N1(0))
//   4 .. 3+r      : r = n3 - 1 other deg-3 vertices (filled FIRST for maximum pruning!)
//   4+r .. 12+r   : N2(0) (three triples, all deg 4)
//   13+r .. n-1   : remaining deg-4 vertices
static std::vector<WorkUnit> build_work_units_deg3(int n, int n3, int split_u) {
    std::vector<WorkUnit> units;
    if (n3 < 2 || (n3 & 1) || n - n3 < 12 || 4 * n3 > n) return units;

    int r = n3 - 1;
    SmallGraph g(n);
    std::array<uint8_t, MAX_SMALL_N> tdeg = {};
    uint32_t d3mask = 0;

    for (int i = 0; i < n; ++i) tdeg[i] = 4;
    tdeg[0] = 3;
    d3mask |= (1u << 0);
    for (int i = 4; i < 4 + r; ++i) {
        tdeg[i] = 3;
        d3mask |= (1u << i);
    }

    // Fix B_2(0) tree (12 edges)
    g.add_edge(0, 1); g.add_edge(0, 2); g.add_edge(0, 3);
    int b = 4 + r;
    for (int k = 0; k < 3; ++k) g.add_edge(1, b + k);
    for (int k = 0; k < 3; ++k) g.add_edge(2, b + 3 + k);
    for (int k = 0; k < 3; ++k) g.add_edge(3, b + 6 + k);

    expand_state(g, 4, split_u, tdeg, d3mask, 0, false, true, 3, &units, nullptr, nullptr, nullptr, false);
    return units;
}

// Checkpoint I/O: store completed work unit summaries + canonical keys in compact hex text format
static std::string canon_to_hex(const CanonKey& ck) {
    std::ostringstream oss;
    oss << ck.n << ":";
    for (int i = 0; i < ck.n; ++i) {
        if (i) oss << ",";
        oss << std::hex << ck.row[i];
    }
    return oss.str();
}

static CanonKey hex_to_canon(const std::string& s) {
    CanonKey ck;
    auto colon = s.find(':');
    ck.n = std::stoi(s.substr(0, colon));
    std::istringstream iss(s.substr(colon + 1));
    std::string tok;
    int idx = 0;
    while (std::getline(iss, tok, ',')) {
        ck.row[idx++] = (uint32_t)std::stoul(tok, nullptr, 16);
    }
    return ck;
}

static SearchStats run_parallel_search(int n, int n3, int num_threads, int split_u,
                                       const std::string& ckpt_dir,
                                       const std::string& hard_out_path,
                                       bool track_before_ec) {
    auto t0 = std::chrono::steady_clock::now();
    std::vector<WorkUnit> units = (n3 == 0) ? build_work_units_4reg(n, split_u)
                                            : build_work_units_deg3(n, n3, split_u);

    SearchStats st;
    st.n = n;
    st.n3 = n3;
    st.num_units = (int)units.size();

    if (units.empty()) {
        st.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        return st;
    }

    std::string ckpt_path = ckpt_dir + "/exhaustive_n" + std::to_string(n) +
                            "_n3_" + std::to_string(n3) + ".ckpt";

    std::unordered_set<int> done_units;
    std::unordered_set<CanonKey, CanonKey::Hash> global_before_ec;
    std::unordered_set<CanonKey, CanonKey::Hash> global_eligible;
    std::vector<std::string> all_hard;

    // Load existing checkpoint if present and matching num_units
    if (!ckpt_dir.empty() && fs::exists(ckpt_path)) {
        std::ifstream ifs(ckpt_path);
        std::string header;
        if (std::getline(ifs, header)) {
            std::istringstream hiss(header);
            std::string tag;
            int cn = 0, cn3 = 0, cunits = 0;
            hiss >> tag >> cn >> cn3 >> cunits;
            if (tag == "HEADER" && cn == n && cn3 == n3 && cunits == (int)units.size()) {
                std::string line;
                while (std::getline(ifs, line)) {
                    if (line.rfind("UNIT ", 0) == 0) {
                        std::istringstream uiss(line);
                        std::string utag;
                        int uid = 0, mds = 0;
                        uint64_t rml = 0, pc = 0, pd3 = 0, p5 = 0, d20 = 0, se = 0, n20 = 0;
                        uiss >> utag >> uid >> rml >> pc >> pd3 >> p5 >> d20 >> se >> n20 >> mds;
                        done_units.insert(uid);
                        st.raw_monotone_leaves += rml;
                        st.passed_connected += pc;
                        st.passed_deg3_exact += pd3;
                        st.passed_ess5ec += p5;
                        st.dsatur_gt20 += d20;
                        st.sat_escalated += se;
                        st.non20_found += n20;
                        st.max_dsatur = std::max(st.max_dsatur, mds);
                    } else if (line.rfind("KEY_PRE ", 0) == 0) {
                        global_before_ec.insert(hex_to_canon(line.substr(8)));
                    } else if (line.rfind("KEY_ELIG ", 0) == 0) {
                        global_eligible.insert(hex_to_canon(line.substr(9)));
                    } else if (line.rfind("HARD ", 0) == 0) {
                        all_hard.push_back(line.substr(5));
                    }
                }
            }
        }
    }

    // Open checkpoint for append (or create with header)
    std::ofstream ckpt_ofs;
    if (!ckpt_dir.empty()) {
        fs::create_directories(ckpt_dir);
        bool exists = fs::exists(ckpt_path) && !done_units.empty();
        ckpt_ofs.open(ckpt_path, exists ? (std::ios::out | std::ios::app) : std::ios::out);
        if (!exists) {
            ckpt_ofs << "HEADER " << n << " " << n3 << " " << units.size() << "\n";
            ckpt_ofs.flush();
        }
    }

    std::vector<int> pending;
    for (int i = 0; i < (int)units.size(); ++i) {
        if (!done_units.count(i)) pending.push_back(i);
    }

    std::atomic<size_t> next_idx{0};
    std::mutex merge_mtx;

    int actual_threads = std::max(1, std::min(num_threads, (int)pending.size()));
    std::vector<std::thread> workers;
    for (int t = 0; t < actual_threads; ++t) {
        workers.emplace_back([&]() {
            while (true) {
                size_t pi = next_idx.fetch_add(1);
                if (pi >= pending.size()) break;
                int uid = pending[pi];
                WorkUnit wu = units[uid];

                UnitResult ur;
                ur.unit_id = uid;
                std::unordered_set<CanonKey, CanonKey::Hash> local_pre, local_elig;
                expand_state(wu.g, wu.start_u, wu.g.n + 1, wu.target_deg, wu.deg3_mask,
                             wu.in_tri_mask, wu.forbid_triangles, wu.max_one_tri_per_vertex,
                             wu.case_id, nullptr, &ur, &local_pre, &local_elig, track_before_ec);

                std::lock_guard<std::mutex> lk(merge_mtx);
                st.raw_monotone_leaves += ur.raw_monotone_leaves;
                st.passed_connected += ur.passed_connected;
                st.passed_deg3_exact += ur.passed_deg3_exact;
                st.passed_ess5ec += ur.passed_ess5ec;
                st.dsatur_gt20 += ur.dsatur_gt20;
                st.sat_escalated += ur.sat_escalated;
                st.non20_found += ur.non20_found;
                st.max_dsatur = std::max(st.max_dsatur, ur.max_dsatur);

                std::vector<CanonKey> new_pre, new_elig;
                for (const auto& ck : local_pre) {
                    if (global_before_ec.insert(ck).second) new_pre.push_back(ck);
                }
                for (const auto& ck : local_elig) {
                    if (global_eligible.insert(ck).second) new_elig.push_back(ck);
                }
                for (const auto& hg : ur.hard_graphs) all_hard.push_back(hg);

                if (ckpt_ofs.is_open()) {
                    ckpt_ofs << "UNIT " << uid << " " << ur.raw_monotone_leaves << " "
                             << ur.passed_connected << " " << ur.passed_deg3_exact << " "
                             << ur.passed_ess5ec << " " << ur.dsatur_gt20 << " "
                             << ur.sat_escalated << " " << ur.non20_found << " "
                             << ur.max_dsatur << "\n";
                    for (const auto& ck : new_pre) ckpt_ofs << "KEY_PRE " << canon_to_hex(ck) << "\n";
                    for (const auto& ck : new_elig) ckpt_ofs << "KEY_ELIG " << canon_to_hex(ck) << "\n";
                    for (const auto& hg : ur.hard_graphs) ckpt_ofs << "HARD " << hg << "\n";
                    ckpt_ofs.flush();
                }
            }
        });
    }
    for (auto& th : workers) th.join();

    if (!hard_out_path.empty() && !all_hard.empty()) {
        std::ofstream hofs(hard_out_path, std::ios::out | std::ios::app);
        for (const auto& hg : all_hard) hofs << hg << "\n";
    }

    st.unique_before_ess5ec = global_before_ec.size();
    st.unique_eligible = global_eligible.size();
    st.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return st;
}

// Cross-check constrained 4-reg generator against unconstrained OEIS enumeration (for n <= 12)
static void verify_zero_loss_vs_unconstrained(int n) {
    SmallGraph g(n);
    std::unordered_set<CanonKey, CanonKey::Hash> unc_all, unc_diam_k23, unc_elig;

    auto bt = [&](auto&& self, int u) -> void {
        while (u < n && g.deg[u] == 4) u++;
        if (u == n) {
            if (!g.is_connected()) return;
            CanonKey ck = Canonicalizer::canonical_key(g);
            if (!unc_all.insert(ck).second) return;
            if (is_diamond_free(g) && is_k23_free(g) && check_short_cycles_exact(g)) {
                unc_diam_k23.insert(ck);
                if (is_essentially_5_edge_connected(g)) unc_elig.insert(ck);
            }
            return;
        }
        int need = 4 - g.deg[u];
        int avail[MAX_SMALL_N], acnt = 0;
        for (int v = u + 1; v < n; ++v) if (g.deg[v] < 4) avail[acnt++] = v;
        if (acnt < need) return;
        if (u == 0) {
            for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
            self(self, 1);
            for (int v = 1; v <= 4; ++v) g.remove_edge(0, v);
            return;
        }
        uint32_t snap[MAX_SMALL_N];
        for (int i = 0; i < acnt; ++i) snap[i] = g.adj[avail[i]];
        uint32_t chosen = 0;
        auto choose = [&](auto&& cself, int idx, int rem) -> void {
            if (rem == 0) {
                int rv = 0;
                for (int w = u + 1; w < n; ++w) if (g.deg[w] < 4) rv++;
                for (int w = u + 1; w < n; ++w) if (g.deg[w] < 4 && 4 - g.deg[w] > rv - 1) return;
                self(self, u + 1);
                return;
            }
            if (acnt - idx < rem) return;
            int v = avail[idx];
            bool skip = false;
            for (int j = idx - 1; j >= 0; --j) {
                if (snap[j] == snap[idx]) {
                    if (!((chosen >> j) & 1u)) skip = true;
                    break;
                }
            }
            if (!skip) {
                g.add_edge(u, v);
                chosen |= (1u << idx);
                cself(cself, idx + 1, rem - 1);
                chosen &= ~(1u << idx);
                g.remove_edge(u, v);
            }
            cself(cself, idx + 1, rem);
        };
        choose(choose, 0, need);
    };
    bt(bt, 0);

    SearchStats cst = run_parallel_search(n, 0, 1, 4, "", "", true);
    std::cout << "[ZERO-LOSS VERIFY n=" << std::setw(2) << n << "] "
              << "unconstrained_unique=" << std::setw(5) << unc_all.size()
              << " | unc_diam_k23=" << std::setw(4) << unc_diam_k23.size()
              << " vs con_diam_k23=" << std::setw(4) << cst.unique_before_ess5ec
              << " | unc_elig=" << std::setw(4) << unc_elig.size()
              << " vs con_elig=" << std::setw(4) << cst.unique_eligible
              << " | reduction=" << std::fixed << std::setprecision(2)
              << (unc_all.empty() ? 0.0 : 100.0 * (1.0 - (double)unc_elig.size() / (double)unc_all.size()))
              << "%\n" << std::flush;
    assert(unc_diam_k23.size() == cst.unique_before_ess5ec);
    assert(unc_elig.size() == cst.unique_eligible);
}

int main(int argc, char** argv) {
    int min_n = 12, max_n = 14;
    std::string mode = "all";
    int threads = (int)std::thread::hardware_concurrency();
    if (threads <= 0) threads = 8;
    int split_u = 4;
    std::string ckpt_dir = "";
    std::string hard_out = "";
    bool verify_zero_loss = false;
    bool track_pre = true;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--n" && i + 1 < argc) { min_n = max_n = std::stoi(argv[++i]); }
        else if (a == "--min-n" && i + 1 < argc) { min_n = std::stoi(argv[++i]); }
        else if (a == "--max-n" && i + 1 < argc) { max_n = std::stoi(argv[++i]); }
        else if (a == "--mode" && i + 1 < argc) { mode = argv[++i]; }
        else if (a == "--threads" && i + 1 < argc) { threads = std::stoi(argv[++i]); }
        else if (a == "--split-u" && i + 1 < argc) { split_u = std::stoi(argv[++i]); }
        else if (a == "--checkpoint-dir" && i + 1 < argc) { ckpt_dir = argv[++i]; }
        else if (a == "--save-hard" && i + 1 < argc) { hard_out = argv[++i]; }
        else if (a == "--verify-zero-loss") { verify_zero_loss = true; }
        else if (a == "--no-track-pre") { track_pre = false; }
    }

    if (verify_zero_loss) {
        std::cout << "=== Verifying Zero-Loss Completeness of Constrained 3-Case Generator vs Unconstrained OEIS ===\n";
        for (int n = 5; n <= std::min(max_n, 12); ++n) {
            verify_zero_loss_vs_unconstrained(n);
        }
        std::cout << "=== ZERO-LOSS VERIFICATION PASSED 100% ===\n";
        return 0;
    }

    std::cout << "=== Phase 2: Constrained Isomorphism-Free Exhaustive Search (Delta <= 4, k = 20) ===\n";
    std::cout << "Threads: " << threads << " | Range: n=" << min_n << ".." << max_n
              << " | Mode: " << mode << " | Split u=" << split_u << "\n\n" << std::flush;

    for (int n = min_n; n <= max_n; ++n) {
        auto n3_list = valid_deg3_counts(n);
        for (int n3 : n3_list) {
            if (mode == "4reg" && n3 != 0) continue;
            if (mode == "deg3" && n3 == 0) continue;
            int eff_split = (n3 == 0) ? split_u : std::max(split_u, 5 + (n3 - 1));
            SearchStats st = run_parallel_search(n, n3, threads, eff_split, ckpt_dir, hard_out, track_pre);
            std::cout << "[n=" << std::setw(2) << st.n << " n3=" << std::setw(2) << st.n3
                      << " m=" << std::setw(2) << (4 * st.n - st.n3) / 2
                      << "] units=" << std::setw(5) << st.num_units
                      << " raw_leaves=" << std::setw(10) << st.raw_monotone_leaves
                      << " ess5_raw=" << std::setw(9) << st.passed_ess5ec
                      << " uniq_pre_ec=" << std::setw(8) << st.unique_before_ess5ec
                      << " uniq_elig=" << std::setw(8) << st.unique_eligible
                      << " max_dsat=" << std::setw(2) << st.max_dsatur
                      << " dsat>20=" << st.dsatur_gt20
                      << " sat_esc=" << st.sat_escalated
                      << " non20=" << st.non20_found
                      << " (" << std::fixed << std::setprecision(2) << st.elapsed_sec << "s)\n"
                      << std::flush;
        }
    }
    return 0;
}
