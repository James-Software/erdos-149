#pragma once

#include "coloring.hpp"
#include "graph.hpp"

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace erdos149 {

// ============================================================================
// Phase 4: Exact DIMACS CNF Encoder + Proof-Producing CDCL SAT Solver (DRAT)
// ============================================================================

struct CNF {
    int num_vars = 0;
    std::vector<std::vector<int>> clauses;  // DIMACS signed literals (+v / -v, 1-indexed)

    void add_clause(std::vector<int> cl) {
        clauses.push_back(std::move(cl));
    }

    bool write_dimacs(const std::string& path) const {
        std::ofstream ofs(path);
        if (!ofs) return false;
        ofs << "p cnf " << num_vars << " " << clauses.size() << "\n";
        for (const auto& cl : clauses) {
            for (int lit : cl) ofs << lit << " ";
            ofs << "0\n";
        }
        return ofs.good();
    }
};

struct ColorEncodingMeta {
    int m = 0;
    int k = 0;
    std::vector<int> clique_used;  // Clique in L(G)^2 pre-colored for sound symmetry breaking
    inline int var(int edge_idx, int color) const { return edge_idx * k + color + 1; }
};

// Encodes strong k-edge-colorability of G (i.e., proper k-vertex-colorability of L(G)^2) as CNF.
// If `use_clique_symbreak` is true, computes an exact maximum clique Q of L(G)^2 (verified
// pairwise conflicting) and fixes Q[r] -> color r for r < min(|Q|, k). This is 100% equisatisfiable
// because any proper k-coloring assigns distinct colors to Q and color permutations preserve validity.
inline CNF encode_strong_coloring_cnf(const Graph& g, const ConflictGraph& cg, int k,
                                      bool use_clique_symbreak, ColorEncodingMeta& meta) {
    CNF cnf;
    meta.m = cg.m;
    meta.k = k;
    meta.clique_used.clear();
    cnf.num_vars = cg.m * k;

    // 1. At-least-one color per edge of G
    for (int e = 0; e < cg.m; ++e) {
        std::vector<int> cl;
        cl.reserve(k);
        for (int c = 0; c < k; ++c) cl.push_back(meta.var(e, c));
        cnf.add_clause(std::move(cl));
    }

    // 2. At-most-one color per edge of G
    for (int e = 0; e < cg.m; ++e) {
        for (int c1 = 0; c1 < k; ++c1) {
            for (int c2 = c1 + 1; c2 < k; ++c2) {
                cnf.add_clause({-meta.var(e, c1), -meta.var(e, c2)});
            }
        }
    }

    // 3. Conflict exclusion: no two conflicting edges receive the same color
    for (int e1 = 0; e1 < cg.m; ++e1) {
        for (int e2 : cg.nbrs[e1]) {
            if (e1 < e2) {
                for (int c = 0; c < k; ++c) {
                    cnf.add_clause({-meta.var(e1, c), -meta.var(e2, c)});
                }
            }
        }
    }

    // 4. Optional sound clique symmetry breaking
    if (use_clique_symbreak && cg.m > 0) {
        auto clq = exact_max_clique(cg);
        // Independently verify clq is a true clique in L(G)^2
        std::vector<std::vector<uint8_t>> mat(g.n, std::vector<uint8_t>(g.n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
        for (size_t i = 0; i < clq.size(); ++i) {
            for (size_t j = i + 1; j < clq.size(); ++j) {
                auto [u1, v1] = g.edges[clq[i]];
                auto [u2, v2] = g.edges[clq[j]];
                bool conf = (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2 ||
                             mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]);
                assert(conf);
            }
        }
        meta.clique_used = clq;
        int fix_cnt = std::min((int)clq.size(), k);
        for (int r = 0; r < fix_cnt; ++r) {
            cnf.add_clause({meta.var(clq[r], r)});
        }
    }

    return cnf;
}

enum class SatStatus { SAT, UNSAT, TIMEOUT };

struct SatResult {
    SatStatus status = SatStatus::TIMEOUT;
    std::vector<int8_t> model;       // 1-indexed: model[v] in {0, 1}
    uint64_t conflicts = 0;
    uint64_t decisions = 0;
    uint64_t propagations = 0;
    uint64_t learned_clauses = 0;
    double elapsed_sec = 0.0;
};

// Self-contained CDCL SAT solver with 2-watched literals, 1-UIP learning, local clause
// minimization, EVSIDS branching, phase saving, Luby restarts, and exact DRAT proof emission.
class CDCLSolver {
   public:
    SatResult solve(const CNF& cnf, double timeout_sec = 60.0,
                    const std::string& drat_out_path = "") {
        auto t0 = std::chrono::steady_clock::now();
        SatResult res;

        nvars = cnf.num_vars;
        if (!drat_out_path.empty()) {
            drat_ofs.open(drat_out_path);
            emit_drat = drat_ofs.is_open();
        } else {
            emit_drat = false;
        }

        val.assign(nvars + 1, -1);       // -1 unassigned, 0 false, 1 true
        saved_phase.assign(nvars + 1, 0);
        level.assign(nvars + 1, 0);
        reason.assign(nvars + 1, -1);
        activity.assign(nvars + 1, 0.0);
        seen.assign(nvars + 1, 0);
        watches.assign(2 * (nvars + 1), {});
        clauses.clear();
        trail.clear();
        trail_lim.clear();
        qhead = 0;

        // Add original clauses
        bool trivially_unsat = false;
        for (const auto& raw : cnf.clauses) {
            std::vector<int> cl;
            cl.reserve(raw.size());
            bool taut = false;
            for (int lit : raw) {
                int il = to_ilit(lit);
                bool dup = false;
                for (int existing : cl) {
                    if (existing == il) { dup = true; break; }
                    if (existing == (il ^ 1)) { taut = true; break; }
                }
                if (taut) break;
                if (!dup) cl.push_back(il);
            }
            if (taut) continue;
            if (cl.empty()) {
                trivially_unsat = true;
                break;
            }
            if (cl.size() == 1) {
                int l0 = cl[0];
                int lv = lit_val(l0);
                if (lv == 0) {
                    trivially_unsat = true;
                    break;
                }
                if (lv == -1) enqueue(l0, -1);
            } else {
                add_clause_internal(std::move(cl), false);
            }
        }

        if (trivially_unsat) {
            emit_drat_empty();
            res.status = SatStatus::UNSAT;
            res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return res;
        }

        // Initial propagation at decision level 0
        if (propagate(res) != -1) {
            emit_drat_empty();
            res.status = SatStatus::UNSAT;
            res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            return res;
        }

        // Main CDCL loop
        uint64_t luby_idx = 1;
        uint64_t next_restart = 100;
        uint64_t conflicts_since_restart = 0;

        while (true) {
            if ((res.conflicts & 1023ULL) == 0) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= timeout_sec) {
                    res.status = SatStatus::TIMEOUT;
                    res.elapsed_sec = el;
                    return res;
                }
            }

            int confl = propagate(res);
            if (confl != -1) {
                res.conflicts++;
                conflicts_since_restart++;
                if (decision_level() == 0) {
                    emit_drat_empty();
                    res.status = SatStatus::UNSAT;
                    res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return res;
                }

                std::vector<int> learnt;
                int bt_level = 0;
                analyze(confl, learnt, bt_level);

                if (emit_drat) emit_drat_clause(learnt);
                res.learned_clauses++;

                backtrack(bt_level);
                if (learnt.size() == 1) {
                    enqueue(learnt[0], -1);
                } else {
                    int cid = add_clause_internal(std::move(learnt), true);
                    enqueue(clauses[cid].lits[0], cid);
                }
                var_decay_activity();
            } else {
                if (conflicts_since_restart >= next_restart) {
                    backtrack(0);
                    conflicts_since_restart = 0;
                    luby_idx++;
                    next_restart = 100ULL * luby(luby_idx);
                }

                int next_v = pick_branch_var();
                if (next_v == -1) {
                    // All variables assigned -> SAT!
                    res.status = SatStatus::SAT;
                    res.model = val;
                    res.elapsed_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    return res;
                }
                res.decisions++;
                trail_lim.push_back((int)trail.size());
                int lit = (next_v << 1) | (saved_phase[next_v] ? 0 : 1);
                enqueue(lit, -1);
            }
        }
    }

   private:
    struct Clause {
        std::vector<int> lits;
        bool learnt = false;
    };

    int nvars = 0;
    std::vector<Clause> clauses;
    std::vector<std::vector<int>> watches;
    std::vector<int8_t> val;
    std::vector<int8_t> saved_phase;
    std::vector<int> level;
    std::vector<int> reason;
    std::vector<double> activity;
    std::vector<uint8_t> seen;
    std::vector<int> trail;
    std::vector<int> trail_lim;
    size_t qhead = 0;
    double var_inc = 1.0;

    std::ofstream drat_ofs;
    bool emit_drat = false;

    static inline int to_ilit(int dimacs_lit) {
        int v = std::abs(dimacs_lit);
        return (v << 1) | (dimacs_lit < 0 ? 1 : 0);
    }

    static inline int to_dimacs(int ilit) {
        int v = ilit >> 1;
        return (ilit & 1) ? -v : v;
    }

    inline int decision_level() const { return (int)trail_lim.size(); }

    inline int lit_val(int ilit) const {
        int8_t v = val[ilit >> 1];
        if (v == -1) return -1;
        return (ilit & 1) ? (1 - v) : v;
    }

    inline void enqueue(int ilit, int r_cid) {
        int v = ilit >> 1;
        int8_t assign = (ilit & 1) ? 0 : 1;
        val[v] = assign;
        saved_phase[v] = assign;
        level[v] = decision_level();
        reason[v] = r_cid;
        trail.push_back(ilit);
    }

    inline void backtrack(int target_level) {
        if (decision_level() <= target_level) return;
        for (int i = (int)trail.size() - 1; i >= trail_lim[target_level]; --i) {
            int v = trail[i] >> 1;
            val[v] = -1;
            reason[v] = -1;
        }
        trail.resize(trail_lim[target_level]);
        trail_lim.resize(target_level);
        qhead = trail.size();
    }

    int add_clause_internal(std::vector<int> lits, bool learnt) {
        int cid = (int)clauses.size();
        watches[lits[0] ^ 1].push_back(cid);
        watches[lits[1] ^ 1].push_back(cid);
        clauses.push_back(Clause{std::move(lits), learnt});
        return cid;
    }

    int propagate(SatResult& res) {
        while (qhead < trail.size()) {
            int p = trail[qhead++];
            res.propagations++;
            auto& ws = watches[p];
            size_t i = 0, j = 0;
            int confl = -1;
            while (i < ws.size()) {
                int cid = ws[i++];
                auto& lits = clauses[cid].lits;
                int false_lit = p ^ 1;
                if (lits[0] == false_lit) std::swap(lits[0], lits[1]);
                assert(lits[1] == false_lit);
                if (lit_val(lits[0]) == 1) {
                    ws[j++] = cid;
                    continue;
                }
                bool found_new = false;
                for (size_t k = 2; k < lits.size(); ++k) {
                    if (lit_val(lits[k]) != 0) {
                        std::swap(lits[1], lits[k]);
                        watches[lits[1] ^ 1].push_back(cid);
                        found_new = true;
                        break;
                    }
                }
                if (found_new) continue;
                ws[j++] = cid;
                if (lit_val(lits[0]) == 0) {
                    confl = cid;
                    while (i < ws.size()) ws[j++] = ws[i++];
                    break;
                } else {
                    enqueue(lits[0], cid);
                }
            }
            ws.resize(j);
            if (confl != -1) return confl;
        }
        return -1;
    }

    void bump_var(int v) {
        activity[v] += var_inc;
        if (activity[v] > 1e100) {
            for (int i = 1; i <= nvars; ++i) activity[i] *= 1e-100;
            var_inc *= 1e-100;
        }
    }

    void var_decay_activity() { var_inc *= (1.0 / 0.95); }

    void analyze(int confl_cid, std::vector<int>& out_learnt, int& out_btlevel) {
        int pathC = 0;
        int p = -1;
        out_learnt.clear();
        out_learnt.push_back(0);  // placeholder for 1-UIP asserting literal
        int idx = (int)trail.size() - 1;
        int cur_level = decision_level();

        std::vector<int> to_clear;
        int cid = confl_cid;

        do {
            const auto& lits = clauses[cid].lits;
            size_t start = (p == -1) ? 0 : 1;
            for (size_t i = start; i < lits.size(); ++i) {
                int q = lits[i];
                int v = q >> 1;
                if (!seen[v] && level[v] > 0) {
                    bump_var(v);
                    seen[v] = 1;
                    to_clear.push_back(v);
                    if (level[v] >= cur_level) {
                        pathC++;
                    } else {
                        out_learnt.push_back(q);
                    }
                }
            }
            while (!seen[trail[idx] >> 1]) idx--;
            p = trail[idx--];
            cid = reason[p >> 1];
            seen[p >> 1] = 0;
            pathC--;
        } while (pathC > 0);

        out_learnt[0] = p ^ 1;

        // Simple sound local clause minimization (preserves RUP):
        // drop literal q from out_learnt[1..] if reason[var(q)] has all other literals already seen or level 0.
        size_t j = 1;
        for (size_t i = 1; i < out_learnt.size(); ++i) {
            int q = out_learnt[i];
            int r = reason[q >> 1];
            if (r == -1) {
                out_learnt[j++] = q;
            } else {
                const auto& rlits = clauses[r].lits;
                bool redundant = true;
                for (size_t k = 1; k < rlits.size(); ++k) {
                    int rv = rlits[k] >> 1;
                    if (level[rv] > 0 && !seen[rv]) {
                        redundant = false;
                        break;
                    }
                }
                if (!redundant) out_learnt[j++] = q;
            }
        }
        out_learnt.resize(j);

        for (int v : to_clear) seen[v] = 0;

        // Compute backtrack level and place highest-level literal at out_learnt[1]
        if (out_learnt.size() == 1) {
            out_btlevel = 0;
        } else {
            size_t max_i = 1;
            int max_lvl = level[out_learnt[1] >> 1];
            for (size_t i = 2; i < out_learnt.size(); ++i) {
                int lv = level[out_learnt[i] >> 1];
                if (lv > max_lvl) {
                    max_lvl = lv;
                    max_i = i;
                }
            }
            std::swap(out_learnt[1], out_learnt[max_i]);
            out_btlevel = max_lvl;
        }
    }

    int pick_branch_var() const {
        int best = -1;
        double best_act = -1.0;
        for (int v = 1; v <= nvars; ++v) {
            if (val[v] == -1 && activity[v] > best_act) {
                best_act = activity[v];
                best = v;
            }
        }
        return best;
    }

    static uint64_t luby(uint64_t i) {
        uint64_t size = 1, seq = 0;
        while (size < i + 1) {
            seq++;
            size = 2 * size + 1;
        }
        while (size - 1 != i) {
            size = (size - 1) >> 1;
            seq--;
            i = i % size;
        }
        return 1ULL << seq;
    }

    void emit_drat_clause(const std::vector<int>& lits) {
        if (!emit_drat) return;
        for (int il : lits) drat_ofs << to_dimacs(il) << " ";
        drat_ofs << "0\n";
    }

    void emit_drat_empty() {
        if (!emit_drat) return;
        drat_ofs << "0\n";
        drat_ofs.flush();
    }
};

// Extract edge coloring from a SAT model and independently verify it directly on G!
inline bool extract_and_verify_coloring(const Graph& g, const ColorEncodingMeta& meta,
                                        const std::vector<int8_t>& model,
                                        std::vector<int>& out_col) {
    out_col.assign(meta.m, -1);
    for (int e = 0; e < meta.m; ++e) {
        for (int c = 0; c < meta.k; ++c) {
            int v = meta.var(e, c);
            if (v < (int)model.size() && model[v] == 1) {
                out_col[e] = c;
                break;
            }
        }
        if (out_col[e] == -1) return false;
    }
    return verify_strong_coloring(g, out_col, meta.k);
}

}  // namespace erdos149
