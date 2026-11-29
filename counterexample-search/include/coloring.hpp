#pragma once

#include "graph.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <numeric>
#include <random>
#include <vector>

namespace erdos149 {

struct LowerBoundInfo {
    int omega_L2 = 0;            // Proven clique lower bound omega(L(G)^2) <= chi'_s(G)
    int alpha_ind = 0;           // Maximum induced matching size alpha(L(G)^2) (exact when alpha_exact=true)
    bool alpha_exact = false;
    int ratio_bound = 0;         // Proven ceil(m / alpha_ind) <= chi'_s(G) when alpha_exact=true
    int proven_lower_bound = 0;  // max(omega_L2, alpha_exact ? ratio_bound : 0)
};

struct ColoringResult {
    bool found_coloring = false;
    int colors_used = 0;
    std::vector<int> coloring;
    int dsatur_colors = 0;
    int tabu_min_conflicts = -1;
    bool exact_bb_proved_unsat = false;
    bool exact_bb_timed_out = false;
};

// ============================================================================
// Fast Bitset-Based Strong 20-Coloring Checker for SmallGraph (m <= 64, n <= 32)
// ============================================================================

struct SmallColorCheckResult {
    int dsatur_colors = 0;
    bool colored_le_k = false;
    bool proved_gt_k = false;
    bool needs_sat = false;
    std::vector<int> coloring;
};

inline SmallColorCheckResult check_small_k_colorable(const SmallGraph& g, int K = 20,
                                                     uint64_t bb_node_limit = 500000) {
    SmallColorCheckResult res;
    auto edges = g.edge_list();
    int m = (int)edges.size();
    if (m <= K) {
        res.dsatur_colors = m;
        res.colored_le_k = true;
        res.coloring.resize(m);
        std::iota(res.coloring.begin(), res.coloring.end(), 0);
        return res;
    }
    assert(m <= 64);

    uint64_t cadj[64] = {};
    int cdeg[64] = {};
    for (int i = 0; i < m; ++i) {
        int u1 = edges[i].first, v1 = edges[i].second;
        uint32_t touch1 = g.adj[u1] | g.adj[v1] | (1u << u1) | (1u << v1);
        for (int j = i + 1; j < m; ++j) {
            int u2 = edges[j].first, v2 = edges[j].second;
            if (touch1 & ((1u << u2) | (1u << v2))) {
                cadj[i] |= (1ULL << j);
                cadj[j] |= (1ULL << i);
            }
        }
    }
    for (int i = 0; i < m; ++i) cdeg[i] = __builtin_popcountll(cadj[i]);

    // 1. Fast DSATUR greedy
    int col[64];
    uint32_t used[64];
    int sat[64];
    for (int i = 0; i < m; ++i) {
        col[i] = -1;
        used[i] = 0;
        sat[i] = 0;
    }
    int max_c = 0;
    for (int step = 0; step < m; ++step) {
        int best = -1, bs = -1, bd = -1;
        for (int i = 0; i < m; ++i) {
            if (col[i] != -1) continue;
            if (sat[i] > bs || (sat[i] == bs && cdeg[i] > bd)) {
                best = i;
                bs = sat[i];
                bd = cdeg[i];
            }
        }
        int c = __builtin_ctz(~used[best]);
        col[best] = c;
        if (c + 1 > max_c) max_c = c + 1;
        uint64_t nb = cadj[best];
        while (nb) {
            int v = __builtin_ctzll(nb);
            nb &= nb - 1;
            if (col[v] == -1 && !(used[v] & (1u << c))) {
                used[v] |= (1u << c);
                sat[v]++;
            }
        }
    }
    res.dsatur_colors = max_c;

    auto verify_col = [&](const int* c_arr, int k_lim) -> bool {
        for (int i = 0; i < m; ++i) {
            if (c_arr[i] < 0 || c_arr[i] >= k_lim) return false;
            uint64_t nb = (i + 1 < 64) ? (cadj[i] >> (i + 1)) : 0ULL;
            int j = i + 1;
            while (nb) {
                int tz = __builtin_ctzll(nb);
                j += tz;
                if (c_arr[i] == c_arr[j]) return false;
                nb >>= (tz + 1);
                j++;
            }
        }
        return true;
    };

    if (max_c <= K) {
        assert(verify_col(col, K));
        res.colored_le_k = true;
        res.coloring.assign(col, col + m);
        return res;
    }

    // 2. Randomized DSATUR + TabuCol(K) fast escape
    std::mt19937_64 rng(0x9e3779b97f4a7c15ULL ^ (uint64_t)m);
    for (int trial = 0; trial < 8; ++trial) {
        for (int i = 0; i < m; ++i) { col[i] = -1; used[i] = 0; sat[i] = 0; }
        int mc = 0;
        for (int step = 0; step < m; ++step) {
            int best = -1, bs = -1, bd = -1, ties = 0;
            for (int i = 0; i < m; ++i) {
                if (col[i] != -1) continue;
                if (sat[i] > bs || (sat[i] == bs && cdeg[i] > bd)) {
                    best = i; bs = sat[i]; bd = cdeg[i]; ties = 1;
                } else if (sat[i] == bs && cdeg[i] == bd && (int)(rng() % (++ties)) == 0) {
                    best = i;
                }
            }
            int c = __builtin_ctz(~used[best]);
            col[best] = c;
            if (c + 1 > mc) mc = c + 1;
            uint64_t nb = cadj[best];
            while (nb) {
                int v = __builtin_ctzll(nb);
                nb &= nb - 1;
                if (col[v] == -1 && !(used[v] & (1u << c))) {
                    used[v] |= (1u << c);
                    sat[v]++;
                }
            }
        }
        if (mc <= K) {
            assert(verify_col(col, K));
            res.colored_le_k = true;
            res.coloring.assign(col, col + m);
            return res;
        }
    }

    // 3. Exact clique-broken MRV branch-and-bound (with node budget)
    // Find a large greedy clique to break color symmetry
    int clique[64], cl_sz = 0;
    uint64_t cand = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
    while (cand) {
        int best = -1, bd = -1;
        uint64_t t = cand;
        while (t) {
            int v = __builtin_ctzll(t);
            t &= t - 1;
            int d = __builtin_popcountll(cadj[v] & cand);
            if (d > bd) { bd = d; best = v; }
        }
        clique[cl_sz++] = best;
        cand &= cadj[best];
    }
    if (cl_sz > K) {
        res.proved_gt_k = true;
        res.needs_sat = true;  // Still send to Phase 4 SAT for formal DRAT proof
        return res;
    }

    uint32_t avail[64];
    for (int i = 0; i < m; ++i) {
        col[i] = -1;
        avail[i] = (1u << K) - 1;
    }
    for (int ci = 0; ci < cl_sz; ++ci) {
        int u = clique[ci];
        col[u] = ci;
        uint64_t nb = cadj[u];
        while (nb) {
            int v = __builtin_ctzll(nb);
            nb &= nb - 1;
            avail[v] &= ~(1u << ci);
        }
    }

    uint64_t nodes = 0;
    bool hit_limit = false;

    auto dfs = [&](auto&& self, int rem, int used_c) -> bool {
        if (rem == 0) return true;
        if (++nodes > bb_node_limit) {
            hit_limit = true;
            return false;
        }
        int best = -1, bc = 99, bd = -1;
        for (int i = 0; i < m; ++i) {
            if (col[i] != -1) continue;
            int cnt = __builtin_popcount(avail[i]);
            if (cnt == 0) return false;
            if (cnt < bc || (cnt == bc && cdeg[i] > bd)) {
                bc = cnt;
                best = i;
                bd = cdeg[i];
                if (cnt == 1) break;
            }
        }
        uint32_t mask = avail[best];
        int lim = std::min(K, used_c + 1);
        for (int c = 0; c < lim; ++c) {
            if (!(mask & (1u << c))) continue;
            col[best] = c;
            int saved[64], sc = 0;
            bool ok = true;
            uint64_t nb = cadj[best];
            while (nb) {
                int v = __builtin_ctzll(nb);
                nb &= nb - 1;
                if (col[v] == -1 && (avail[v] & (1u << c))) {
                    avail[v] &= ~(1u << c);
                    saved[sc++] = v;
                    if (avail[v] == 0) {
                        ok = false;
                        break;
                    }
                }
            }
            if (ok && self(self, rem - 1, std::max(used_c, c + 1))) return true;
            for (int k = 0; k < sc; ++k) avail[saved[k]] |= (1u << c);
            col[best] = -1;
            if (hit_limit) return false;
        }
        return false;
    };

    if (dfs(dfs, m - cl_sz, cl_sz)) {
        assert(verify_col(col, K));
        res.colored_le_k = true;
        res.coloring.assign(col, col + m);
        return res;
    }

    res.needs_sat = true;
    res.proved_gt_k = !hit_limit;
    return res;
}

// ============================================================================
// General Graph Coloring & Proven Mathematical Lower Bounds (Arbitrary n)
// ============================================================================

inline int dsatur_color(const ConflictGraph& cg, std::vector<int>* out_col = nullptr) {
    int m = cg.m;
    std::vector<int> col(m, -1), sat(m, 0), deg(m, 0);
    std::vector<uint64_t> used(m, 0);
    for (int i = 0; i < m; ++i) deg[i] = (int)cg.nbrs[i].size();
    int mc = 0;
    for (int step = 0; step < m; ++step) {
        int best = -1, bs = -1, bd = -1;
        for (int i = 0; i < m; ++i) {
            if (col[i] != -1) continue;
            if (sat[i] > bs || (sat[i] == bs && deg[i] > bd)) {
                best = i;
                bs = sat[i];
                bd = deg[i];
            }
        }
        int c = 0;
        while ((used[best] >> c) & 1ULL) c++;
        col[best] = c;
        if (c + 1 > mc) mc = c + 1;
        for (int v : cg.nbrs[best]) {
            if (col[v] == -1 && !((used[v] >> c) & 1ULL)) {
                used[v] |= (1ULL << c);
                sat[v]++;
            }
        }
    }
    if (out_col) *out_col = std::move(col);
    return mc;
}

// TabuCol(k) returning minimum conflict count reached (0 => valid k-coloring returned in out_col).
inline int tabucol_solve(const ConflictGraph& cg, int k, int max_iter, std::mt19937_64& rng,
                         std::vector<int>* out_col = nullptr) {
    int m = cg.m;
    std::vector<int> col(m);
    for (int i = 0; i < m; ++i) col[i] = (int)(rng() % k);

    std::vector<std::vector<int>> ac(m, std::vector<int>(k, 0));
    int conf = 0;
    for (int u = 0; u < m; ++u) {
        for (int v : cg.nbrs[u]) {
            ac[u][col[v]]++;
            if (u < v && col[u] == col[v]) conf++;
        }
    }
    if (conf == 0) {
        if (out_col) *out_col = std::move(col);
        return 0;
    }

    std::vector<std::vector<int>> tabu(m, std::vector<int>(k, 0));
    int best_conf = conf;
    for (int iter = 1; iter <= max_iter; ++iter) {
        int bu = -1, bc = -1, bd = 1e9, ties = 0;
        for (int u = 0; u < m; ++u) {
            int cu = col[u], cur = ac[u][cu];
            if (cur == 0) continue;
            for (int c = 0; c < k; ++c) {
                if (c == cu) continue;
                int d = ac[u][c] - cur;
                if (tabu[u][c] >= iter && conf + d >= best_conf) continue;
                if (d < bd) {
                    bd = d;
                    bu = u;
                    bc = c;
                    ties = 1;
                } else if (d == bd && (int)(rng() % (++ties)) == 0) {
                    bu = u;
                    bc = c;
                }
            }
        }
        if (bu == -1) {
            // Aspiration fallback: allow best tabu move
            for (int u = 0; u < m; ++u) {
                int cu = col[u], cur = ac[u][cu];
                if (cur == 0) continue;
                for (int c = 0; c < k; ++c) {
                    if (c == cu) continue;
                    int d = ac[u][c] - cur;
                    if (d < bd) { bd = d; bu = u; bc = c; }
                }
            }
            if (bu == -1) break;
        }
        int oc = col[bu];
        col[bu] = bc;
        conf += bd;
        for (int v : cg.nbrs[bu]) {
            ac[v][oc]--;
            ac[v][bc]++;
        }
        tabu[bu][oc] = iter + 5 + (int)(conf * 0.6) + (int)(rng() % 10);
        if (conf < best_conf) best_conf = conf;
        if (conf == 0) {
            if (out_col) *out_col = std::move(col);
            return 0;
        }
    }
    return best_conf;
}

// Exact maximum clique of L(G)^2 via branch-and-bound with greedy coloring upper bound (MCQ / Tomita).
// Since every edge in a Delta<=4 graph has conflict degree <= 24, max clique is <= 25 and exact
// branch-and-bound finishes in microseconds even for m = 200!
inline std::vector<int> exact_max_clique(const ConflictGraph& cg) {
    int m = cg.m;
    std::vector<std::vector<uint8_t>> mat(m, std::vector<uint8_t>(m, 0));
    for (int u = 0; u < m; ++u)
        for (int v : cg.nbrs[u]) mat[u][v] = 1;

    std::vector<int> best_clique;
    std::vector<int> cur_clique;

    auto color_sort = [&](const std::vector<int>& P, std::vector<int>& order, std::vector<int>& col_ub) {
        order.clear();
        col_ub.clear();
        std::vector<std::vector<int>> classes;
        for (int v : P) {
            int c = 0;
            while (c < (int)classes.size()) {
                bool conflict = false;
                for (int u : classes[c]) {
                    if (mat[u][v]) { conflict = true; break; }
                }
                if (!conflict) break;
                c++;
            }
            if (c == (int)classes.size()) classes.emplace_back();
            classes[c].push_back(v);
        }
        for (int c = 0; c < (int)classes.size(); ++c) {
            for (int v : classes[c]) {
                order.push_back(v);
                col_ub.push_back(c + 1);
            }
        }
    };

    auto expand = [&](auto&& self, const std::vector<int>& P) -> void {
        if (P.empty()) {
            if (cur_clique.size() > best_clique.size()) best_clique = cur_clique;
            return;
        }
        std::vector<int> order, col_ub;
        color_sort(P, order, col_ub);
        for (int i = (int)order.size() - 1; i >= 0; --i) {
            if ((int)cur_clique.size() + col_ub[i] <= (int)best_clique.size()) return;
            int v = order[i];
            cur_clique.push_back(v);
            std::vector<int> nextP;
            for (int j = 0; j < i; ++j) {
                if (mat[v][order[j]]) nextP.push_back(order[j]);
            }
            self(self, nextP);
            cur_clique.pop_back();
        }
    };

    std::vector<int> initP(m);
    std::iota(initP.begin(), initP.end(), 0);
    std::sort(initP.begin(), initP.end(), [&](int a, int b) {
        return cg.nbrs[a].size() > cg.nbrs[b].size();
    });
    expand(expand, initP);
    return best_clique;
}

// Maximum induced matching size alpha_ind(G) = alpha(L(G)^2) = omega(complement(L(G)^2)).
// Computes exact value within `node_limit` steps; sets `is_exact = true` iff search completed.
inline int max_induced_matching_size(const ConflictGraph& cg, bool& is_exact,
                                     uint64_t node_limit = 500000) {
    int m = cg.m;
    std::vector<std::vector<uint8_t>> non_conf(m, std::vector<uint8_t>(m, 1));
    for (int u = 0; u < m; ++u) {
        non_conf[u][u] = 0;
        for (int v : cg.nbrs[u]) non_conf[u][v] = 0;
    }

    int best_sz = 0;
    uint64_t nodes = 0;
    bool hit_limit = false;

    auto color_sort = [&](const std::vector<int>& P, std::vector<int>& order, std::vector<int>& ub) {
        order.clear();
        ub.clear();
        std::vector<std::vector<int>> classes;
        for (int v : P) {
            int c = 0;
            while (c < (int)classes.size()) {
                bool adj = false;
                for (int u : classes[c]) {
                    if (non_conf[u][v]) { adj = true; break; }
                }
                if (!adj) break;
                c++;
            }
            if (c == (int)classes.size()) classes.emplace_back();
            classes[c].push_back(v);
        }
        for (int c = 0; c < (int)classes.size(); ++c) {
            for (int v : classes[c]) {
                order.push_back(v);
                ub.push_back(c + 1);
            }
        }
    };

    auto expand = [&](auto&& self, const std::vector<int>& P, int cur_sz) -> void {
        if (cur_sz > best_sz) best_sz = cur_sz;
        if (P.empty()) return;
        if (++nodes > node_limit) { hit_limit = true; return; }
        std::vector<int> order, ub;
        color_sort(P, order, ub);
        for (int i = (int)order.size() - 1; i >= 0; --i) {
            if (cur_sz + ub[i] <= best_sz) return;
            int v = order[i];
            std::vector<int> nextP;
            for (int j = 0; j < i; ++j) {
                if (non_conf[v][order[j]]) nextP.push_back(order[j]);
            }
            self(self, nextP, cur_sz + 1);
            if (hit_limit) return;
        }
    };

    std::vector<int> initP(m);
    std::iota(initP.begin(), initP.end(), 0);
    // Order by fewest conflicts (most non-conflicts) first
    std::sort(initP.begin(), initP.end(), [&](int a, int b) {
        return cg.nbrs[a].size() < cg.nbrs[b].size();
    });
    expand(expand, initP, 0);
    is_exact = !hit_limit;
    return best_sz;
}

inline LowerBoundInfo compute_lower_bounds(const ConflictGraph& cg, uint64_t alpha_node_limit = 500000) {
    LowerBoundInfo lb;
    auto clq = exact_max_clique(cg);
    lb.omega_L2 = (int)clq.size();
    lb.alpha_ind = max_induced_matching_size(cg, lb.alpha_exact, alpha_node_limit);
    lb.ratio_bound = (lb.alpha_ind > 0) ? (cg.m + lb.alpha_ind - 1) / lb.alpha_ind : 0;
    lb.proven_lower_bound = std::max(lb.omega_L2, lb.alpha_exact ? lb.ratio_bound : 0);
    return lb;
}

}  // namespace erdos149
