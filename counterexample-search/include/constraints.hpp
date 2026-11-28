#pragma once

#include "graph.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <queue>
#include <vector>

namespace erdos149 {

// ============================================================================
// Phase 1: Formally Verified Minimal-Counterexample Constraints (Delta <= 4, k = 20)
// Every mandatory constraint here maps directly to a Lean 4 theorem in ErdosProof/.
// ============================================================================

struct ConstraintReport {
    bool simple_and_max_deg4 = true;      // minimal_counterexample_simple_18
    bool min_deg_ge3 = true;              // minimal_counterexample_min_deg_three
    bool diamond_free = true;             // minimal_counterexample_no_diamond_19 (also implies no K4)
    bool k23_free = true;                 // minimal_counterexample_no_k23_20 + no_diamond_19 (implies no K24, K33)
    bool deg3_valid = true;               // deg_three_extension_20 (subsumes adj/dist2/C3/C4/nbr-C3)
    bool connected = true;                // minimal_simple_counterexample_no_nontrivial_4cut_19
    bool essentially_5_ec = true;         // minimal_simple_counterexample_no_nontrivial_4cut_19

    bool all_ok() const {
        return simple_and_max_deg4 && min_deg_ge3 && diamond_free && k23_free &&
               deg3_valid && connected && essentially_5_ec;
    }
};

// Incremental O(Delta) monotone check before adding edge (u, v) to a partial SmallGraph g.
// Enforces:
//   - deg <= 4
//   - diamond-free (no adjacent pair with >= 2 common neighbors)
//   - K_{2,3}-free (no pair with >= 3 common neighbors)
// Note: Both diamond-free and K_{2,3}-free are strictly hereditary (monotone under edge addition).
inline bool can_add_edge_diamond_k23(const SmallGraph& g, int u, int v) {
    if (u == v || g.has_edge(u, v)) return false;
    if (g.deg[u] >= 4 || g.deg[v] >= 4) return false;

    uint32_t au = g.adj[u];
    uint32_t av = g.adj[v];
    uint32_t common_uv = au & av;

    // 1. (u, v) becomes adjacent => |N(u) & N(v)| must be <= 1 (diamond-free).
    if (__builtin_popcount(common_uv) > 1) return false;

    // 2. For every w in N(v): pair (u, w) gains common neighbor v.
    //    If u ~ w (so w in common_uv), |N(u) & N(w)| must currently be 0 (becomes 1 <= 1).
    //    If u !~ w, |N(u) & N(w)| must currently be <= 1 (becomes <= 2).
    uint32_t nb = av;
    while (nb) {
        int w = __builtin_ctz(nb);
        nb &= nb - 1;
        int cur_cn = __builtin_popcount(au & g.adj[w]);
        if ((au >> w) & 1u) {
            if (cur_cn >= 1) return false;
        } else {
            if (cur_cn >= 2) return false;
        }
    }

    // 3. For every w in N(u): pair (v, w) gains common neighbor u.
    nb = au;
    while (nb) {
        int w = __builtin_ctz(nb);
        nb &= nb - 1;
        int cur_cn = __builtin_popcount(av & g.adj[w]);
        if ((av >> w) & 1u) {
            if (cur_cn >= 1) return false;
        } else {
            if (cur_cn >= 2) return false;
        }
    }

    return true;
}

// Incremental monotone check when target degree-3 vertex mask `deg3_mask` is fixed.
// Enforces all monotone consequences of deg_three_extension_20:
//   - no adjacent deg-3 vertices
//   - no distance-2 deg-3 vertices
//   - no deg-3 vertex in C3 or C4
//   - no neighbor of a deg-3 vertex in C3
inline bool can_add_edge_deg3_monotone(const SmallGraph& g, int u, int v, uint32_t deg3_mask) {
    if (deg3_mask == 0) return true;
    bool u3 = (deg3_mask >> u) & 1u;
    bool v3 = (deg3_mask >> v) & 1u;

    // No adjacent deg-3
    if (u3 && v3) return false;

    uint32_t au = g.adj[u];
    uint32_t av = g.adj[v];
    uint32_t common = au & av;

    // No distance-2 deg-3
    if (u3 && (av & deg3_mask)) return false;
    if (v3 && (au & deg3_mask)) return false;

    // No deg-3 in C3:
    // Case A: u or v is deg-3 and they share a common neighbor
    if ((u3 || v3) && common) return false;
    // Case B: a common neighbor of u,v is deg-3
    if (common & deg3_mask) return false;

    // No deg-3 in C4:
    // Any path u - v - w - x where one of {u,v,w,x} is deg-3 and x ~ u:
    // Case A: u is deg-3 => check if any neighbor of u is adjacent to any neighbor of v
    if (u3) {
        uint32_t nu = au;
        while (nu) {
            int x = __builtin_ctz(nu);
            nu &= nu - 1;
            if (g.adj[x] & av) return false;
        }
    }
    if (v3) {
        uint32_t nv = av;
        while (nv) {
            int x = __builtin_ctz(nv);
            nv &= nv - 1;
            if (g.adj[x] & au) return false;
        }
    }
    // Case B: a deg-3 vertex d is adjacent to u (or v) and forms a C4 d - u - v - w - d
    // i.e., d in N(u) & deg3_mask and v has a neighbor in N(d), or symmetrically for v.
    uint32_t du = au & deg3_mask;
    while (du) {
        int d = __builtin_ctz(du);
        du &= du - 1;
        if (g.adj[d] & av) return false;
    }
    uint32_t dv = av & deg3_mask;
    while (dv) {
        int d = __builtin_ctz(dv);
        dv &= dv - 1;
        if (g.adj[d] & au) return false;
    }

    // No neighbor of a deg-3 vertex in a triangle (directly implied by deg_three_extension_20):
    // Adding (u, v) creates triangles (u, v, w) for w in common.
    // Such a triangle contains a neighbor of a deg-3 vertex iff u, v, or w is adjacent to deg3_mask.
    if (common) {
        if ((au & deg3_mask) || (av & deg3_mask)) return false;
        uint32_t cm = common;
        while (cm) {
            int w = __builtin_ctz(cm);
            cm &= cm - 1;
            if (g.adj[w] & deg3_mask) return false;
        }
    }

    return true;
}

// ============================================================================
// Exact Max-Flow (Unit-Capacity) for Essential 5-Edge-Connectivity
// ============================================================================

// Computes min(cap_limit, edge-connectivity between S_mask and T_mask) in SmallGraph.
// Uses augmenting-path BFS (unit capacities, terminates as soon as flow == cap_limit).
inline int small_edge_connectivity_capped(const SmallGraph& g, uint32_t src_mask, uint32_t dst_mask,
                                          int cap_limit) {
    // Residual adjacency bitmasks: res[u] has bit v set iff directed edge u->v has residual cap 1.
    uint32_t res[MAX_SMALL_N];
    for (int i = 0; i < g.n; ++i) res[i] = g.adj[i];

    int flow = 0;
    int parent[MAX_SMALL_N];
    int q[MAX_SMALL_N];

    while (flow < cap_limit) {
        uint32_t vis = src_mask;
        int qh = 0, qt = 0;
        uint32_t s = src_mask;
        while (s) {
            int u = __builtin_ctz(s);
            s &= s - 1;
            parent[u] = -1;
            q[qt++] = u;
        }
        int hit = -1;
        while (qh < qt && hit == -1) {
            int u = q[qh++];
            uint32_t nb = res[u] & ~vis;
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                parent[v] = u;
                if ((dst_mask >> v) & 1u) {
                    hit = v;
                    break;
                }
                vis |= (1u << v);
                q[qt++] = v;
            }
        }
        if (hit == -1) break;
        // Augment along path
        int cur = hit;
        while (parent[cur] != -1) {
            int p = parent[cur];
            res[p] &= ~(1u << cur);
            res[cur] |= (1u << p);
            cur = p;
        }
        flow++;
    }
    return flow;
}

// Exact essential 5-edge-connectivity test for SmallGraph (assumes delta(g) >= 3).
// Proof of exactness:
//   1. First verify 3-edge-connectivity: lambda(0, v) >= 3 for all v != 0.
//      If not, there is a cut of size <= 2; since delta >= 3, both sides have size >= 2.
//   2. Once 3-edge-connected, any nontrivial cut S (2 <= |S| <= n-2) with |E(S, S^c)| <= 4
//      and 0 in S must contain at least one edge e1 = (0, u) incident to 0 (otherwise moving 0
//      to S^c yields a nonempty proper cut of size <= 4 - deg(0) <= 1, impossible) and at least
//      one edge e2 = (x, y) inside S^c (otherwise |E(S, S^c)| = sum_{w in S^c} deg(w) >= 6 > 4).
//      Conversely, any disjoint edges e1 = (0, u), e2 = (x, y) with lambda({0, u}, {x, y}) <= 4
//      witnesses a nontrivial cut of size <= 4.
inline bool is_essentially_5_edge_connected(const SmallGraph& g) {
    if (g.n < 4) return true;
    for (int i = 0; i < g.n; ++i) {
        if (g.deg[i] < 3) return false;
    }
    if (!g.is_connected()) return false;

    // Step 1: 3-edge-connectivity from vertex 0
    for (int v = 1; v < g.n; ++v) {
        if (small_edge_connectivity_capped(g, 1u, 1u << v, 3) < 3) return false;
    }

    // Step 2: Check all pairs (e1 incident to 0, e2 disjoint from e1)
    auto edges = g.edge_list();
    uint32_t nb0 = g.adj[0];
    while (nb0) {
        int u = __builtin_ctz(nb0);
        nb0 &= nb0 - 1;
        uint32_t src = (1u << 0) | (1u << u);
        for (auto [x, y] : edges) {
            uint32_t dst = (1u << x) | (1u << y);
            if (src & dst) continue;
            if (small_edge_connectivity_capped(g, src, dst, 5) < 5) return false;
        }
    }
    return true;
}

// General Graph version of exact essential 5-edge-connectivity test (arbitrary n).
inline int graph_edge_connectivity_capped(const Graph& g, const std::vector<int>& srcs,
                                          const std::vector<uint8_t>& is_dst, int cap_limit) {
    int n = g.n;
    // Build unit-capacity directed residual graph
    std::vector<std::vector<std::pair<int, int>>> res(n);
    // Store edge capacity in flat array
    int m = (int)g.edges.size();
    std::vector<int> to(2 * m), rev(2 * m);
    std::vector<uint8_t> cap(2 * m, 1);
    std::vector<std::vector<int>> head(n);
    for (int i = 0; i < m; ++i) {
        auto [u, v] = g.edges[i];
        int e1 = 2 * i, e2 = 2 * i + 1;
        to[e1] = v;
        rev[e1] = e2;
        head[u].push_back(e1);
        to[e2] = u;
        rev[e2] = e1;
        head[v].push_back(e2);
    }

    int flow = 0;
    std::vector<int> par_v(n), par_e(n);
    std::vector<uint8_t> vis(n);
    std::queue<int> q;

    while (flow < cap_limit) {
        std::fill(vis.begin(), vis.end(), 0);
        while (!q.empty()) q.pop();
        for (int s : srcs) {
            vis[s] = 1;
            par_v[s] = -1;
            par_e[s] = -1;
            q.push(s);
        }
        int hit = -1;
        while (!q.empty() && hit == -1) {
            int u = q.front();
            q.pop();
            for (int ei : head[u]) {
                if (!cap[ei]) continue;
                int v = to[ei];
                if (vis[v]) continue;
                vis[v] = 1;
                par_v[v] = u;
                par_e[v] = ei;
                if (is_dst[v]) {
                    hit = v;
                    break;
                }
                q.push(v);
            }
        }
        if (hit == -1) break;
        int cur = hit;
        while (par_v[cur] != -1) {
            int ei = par_e[cur];
            cap[ei] = 0;
            cap[rev[ei]] = 1;
            cur = par_v[cur];
        }
        flow++;
    }
    return flow;
}

inline bool is_essentially_5_edge_connected(const Graph& g) {
    if (g.n < 4) return true;
    if (g.min_degree() < 3) return false;
    if (!g.is_connected()) return false;
    if (g.n <= MAX_SMALL_N) return is_essentially_5_edge_connected(g.to_small());

    std::vector<uint8_t> dst(g.n, 0);
    for (int v = 1; v < g.n; ++v) {
        dst[v] = 1;
        int f = graph_edge_connectivity_capped(g, {0}, dst, 3);
        dst[v] = 0;
        if (f < 3) return false;
    }

    for (int u : g.adj[0]) {
        std::vector<int> srcs = {0, u};
        for (auto [x, y] : g.edges) {
            if (x == 0 || x == u || y == 0 || y == u) continue;
            dst[x] = dst[y] = 1;
            int f = graph_edge_connectivity_capped(g, srcs, dst, 5);
            dst[x] = dst[y] = 0;
            if (f < 5) return false;
        }
    }
    return true;
}

// ============================================================================
// Exact Degree-3 Extension Check Directly Matching `deg_three_extension_20`
// ============================================================================

inline bool check_deg3_extension_exact(const Graph& g) {
    int m = (int)g.edges.size();
    std::vector<std::vector<uint8_t>> mat(g.n, std::vector<uint8_t>(g.n, 0));
    for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;

    for (int v0 = 0; v0 < g.n; ++v0) {
        if ((int)g.adj[v0].size() != 3) continue;
        // For every edge e* incident to v0, count edges in G - v0 conflicting with e*.
        for (int i = 0; i < m; ++i) {
            auto [a, b] = g.edges[i];
            if (a != v0 && b != v0) continue;
            int cnt = 0;
            for (int j = 0; j < m; ++j) {
                auto [c, d] = g.edges[j];
                if (c == v0 || d == v0) continue;
                bool conf = (a == c || a == d || b == c || b == d ||
                             mat[a][c] || mat[a][d] || mat[b][c] || mat[b][d]);
                if (conf) cnt++;
            }
            if (cnt <= 17) return false;
        }
    }
    return true;
}

inline bool check_deg3_extension_exact(const SmallGraph& g) {
    // Fast bitset check directly computing conflicting edges in G - v0 for every deg-3 vertex v0.
    for (int v0 = 0; v0 < g.n; ++v0) {
        if (g.deg[v0] != 3) continue;
        uint32_t nv0 = g.adj[v0];
        uint32_t tmp = nv0;
        while (tmp) {
            int u = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            // Edges in G - v0 conflicting with (v0, u):
            // An edge (x, y) with x, y != v0 conflicts with (v0, u) iff
            // {x, y} intersects {u} U N(v0) U N(u).
            uint32_t touch = (nv0 | g.adj[u] | (1u << u)) & ~(1u << v0);
            int cnt = 0;
            for (int x = 0; x < g.n; ++x) {
                if (x == v0) continue;
                uint32_t nb = g.adj[x] & ~(1u << v0);
                nb &= (~0u << (x + 1));  // only y > x
                if ((touch >> x) & 1u) {
                    cnt += __builtin_popcount(nb);
                } else {
                    cnt += __builtin_popcount(nb & touch);
                }
            }
            if (cnt <= 17) return false;
        }
    }
    return true;
}

// ============================================================================
// Standalone Full Constraint Validation (SmallGraph & Graph)
// ============================================================================

inline bool is_diamond_free(const SmallGraph& g) {
    for (int u = 0; u < g.n; ++u) {
        uint32_t nb = g.adj[u] >> (u + 1);
        int v = u + 1;
        while (nb) {
            int tz = __builtin_ctz(nb);
            v += tz;
            if (__builtin_popcount(g.adj[u] & g.adj[v]) >= 2) return false;
            nb >>= (tz + 1);
            v++;
        }
    }
    return true;
}

inline bool is_k23_free(const SmallGraph& g) {
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (__builtin_popcount(g.adj[u] & g.adj[v]) >= 3) return false;
        }
    }
    return true;
}

inline ConstraintReport check_all_constraints(const SmallGraph& g) {
    ConstraintReport r;
    for (int u = 0; u < g.n; ++u) {
        if ((g.adj[u] >> u) & 1u) r.simple_and_max_deg4 = false;
        if (g.deg[u] > 4) r.simple_and_max_deg4 = false;
        if (g.deg[u] < 3) r.min_deg_ge3 = false;
    }
    r.diamond_free = is_diamond_free(g);
    r.k23_free = is_k23_free(g);
    r.deg3_valid = check_deg3_extension_exact(g);
    r.connected = g.is_connected();
    r.essentially_5_ec = (r.min_deg_ge3 && r.connected) ? is_essentially_5_edge_connected(g) : false;
    return r;
}

inline ConstraintReport check_all_constraints(const Graph& g) {
    if (g.n <= MAX_SMALL_N && g.is_simple()) {
        return check_all_constraints(g.to_small());
    }
    ConstraintReport r;
    r.simple_and_max_deg4 = g.is_simple() && g.max_degree() <= 4;
    r.min_deg_ge3 = g.min_degree() >= 3;
    // Build adjacency matrix
    std::vector<std::vector<uint8_t>> mat(g.n, std::vector<uint8_t>(g.n, 0));
    for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            int cn = 0;
            for (int w : g.adj[u]) if (mat[v][w]) cn++;
            if (mat[u][v] && cn >= 2) r.diamond_free = false;
            if (cn >= 3) r.k23_free = false;
        }
    }
    r.deg3_valid = check_deg3_extension_exact(g);
    r.connected = g.is_connected();
    r.essentially_5_ec = (r.min_deg_ge3 && r.connected) ? is_essentially_5_edge_connected(g) : false;
    return r;
}

// Explicit induced-subgraph detectors for independent unit-test validation
inline bool has_induced_k23(const SmallGraph& g) {
    for (int a1 = 0; a1 < g.n; ++a1) {
        for (int a2 = a1 + 1; a2 < g.n; ++a2) {
            if (g.has_edge(a1, a2)) continue;
            uint32_t cn = g.adj[a1] & g.adj[a2];
            if (__builtin_popcount(cn) < 3) continue;
            int verts[32], cnt = 0;
            uint32_t t = cn;
            while (t) { verts[cnt++] = __builtin_ctz(t); t &= t - 1; }
            for (int i = 0; i < cnt; ++i)
                for (int j = i + 1; j < cnt; ++j)
                    if (!g.has_edge(verts[i], verts[j]))
                        for (int k = j + 1; k < cnt; ++k)
                            if (!g.has_edge(verts[i], verts[k]) && !g.has_edge(verts[j], verts[k]))
                                return true;
        }
    }
    return false;
}

inline bool has_induced_k24(const SmallGraph& g) {
    for (int a1 = 0; a1 < g.n; ++a1) {
        for (int a2 = a1 + 1; a2 < g.n; ++a2) {
            if (g.has_edge(a1, a2)) continue;
            uint32_t cn = g.adj[a1] & g.adj[a2];
            if (__builtin_popcount(cn) < 4) continue;
            int verts[32], cnt = 0;
            uint32_t t = cn;
            while (t) { verts[cnt++] = __builtin_ctz(t); t &= t - 1; }
            for (int i = 0; i < cnt; ++i)
                for (int j = i + 1; j < cnt; ++j) if (!g.has_edge(verts[i], verts[j]))
                    for (int k = j + 1; k < cnt; ++k)
                        if (!g.has_edge(verts[i], verts[k]) && !g.has_edge(verts[j], verts[k]))
                            for (int l = k + 1; l < cnt; ++l)
                                if (!g.has_edge(verts[i], verts[l]) && !g.has_edge(verts[j], verts[l]) &&
                                    !g.has_edge(verts[k], verts[l]))
                                    return true;
        }
    }
    return false;
}

inline bool has_induced_k33(const SmallGraph& g) {
    for (int a = 0; a < g.n; ++a)
        for (int b = a + 1; b < g.n; ++b) if (!g.has_edge(a, b))
            for (int c = b + 1; c < g.n; ++c) if (!g.has_edge(a, c) && !g.has_edge(b, c)) {
                uint32_t cn = g.adj[a] & g.adj[b] & g.adj[c];
                if (__builtin_popcount(cn) < 3) continue;
                int verts[32], cnt = 0;
                uint32_t t = cn;
                while (t) { verts[cnt++] = __builtin_ctz(t); t &= t - 1; }
                for (int i = 0; i < cnt; ++i)
                    for (int j = i + 1; j < cnt; ++j) if (!g.has_edge(verts[i], verts[j]))
                        for (int k = j + 1; k < cnt; ++k)
                            if (!g.has_edge(verts[i], verts[k]) && !g.has_edge(verts[j], verts[k]))
                                return true;
            }
    return false;
}

// Valid degree-3 vertex counts n3 for a minimal counterexample on n vertices:
//   - n3 must be even (handshaking: 4n - n3 = 2|E|)
//   - if n3 > 0: B_2(v0) has 1 + 3 + 9 = 13 vertices with 12 of degree 4 => n - n3 >= 12
//   - closed neighborhoods N[v] of deg-3 vertices are pairwise disjoint of size 4 => 4 * n3 <= n
inline std::vector<int> valid_deg3_counts(int n) {
    std::vector<int> res;
    res.push_back(0);
    int max_n3 = std::min(n - 12, n / 4);
    for (int n3 = 2; n3 <= max_n3; n3 += 2) {
        res.push_back(n3);
    }
    return res;
}

}  // namespace erdos149
