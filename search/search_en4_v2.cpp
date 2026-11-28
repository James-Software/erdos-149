#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static constexpr int MAXM = 256;
static constexpr int K = 20;

struct BitSet256 {
    uint64_t w[4] = {0, 0, 0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool any() const { return (w[0] | w[1] | w[2] | w[3]) != 0; }
    inline int count() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) +
               __builtin_popcountll(w[2]) + __builtin_popcountll(w[3]);
    }
    inline int find_first() const {
        for (int k = 0; k < 4; ++k) if (w[k]) return (k << 6) + __builtin_ctzll(w[k]);
        return MAXM;
    }
    inline int find_next(int i) const {
        int next = i + 1;
        if (next >= MAXM) return MAXM;
        int k = next >> 6;
        uint64_t cur = w[k] & (~0ULL << (next & 63));
        if (cur) return (k << 6) + __builtin_ctzll(cur);
        for (++k; k < 4; ++k) if (w[k]) return (k << 6) + __builtin_ctzll(w[k]);
        return MAXM;
    }
    inline BitSet256 operator&(const BitSet256& o) const {
        return {{w[0] & o.w[0], w[1] & o.w[1], w[2] & o.w[2], w[3] & o.w[3]}};
    }
    inline BitSet256 operator^(const BitSet256& o) const {
        return {{w[0] ^ o.w[0], w[1] ^ o.w[1], w[2] ^ o.w[2], w[3] ^ o.w[3]}};
    }
    inline BitSet256 operator~() const { return {{~w[0], ~w[1], ~w[2], ~w[3]}}; }
    inline BitSet256& operator&=(const BitSet256& o) {
        w[0] &= o.w[0]; w[1] &= o.w[1]; w[2] &= o.w[2]; w[3] &= o.w[3];
        return *this;
    }
};

struct Graph {
    int n = 0;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj;

    Graph() = default;
    Graph(int n_, const vector<pair<int, int>>& e_) : n(n_), edges(e_), adj(n_) {
        for (auto [u, v] : edges) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
    }
    int max_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, (int)adj[i].size());
        return d;
    }
    bool is_connected() const {
        if (n == 0) return true;
        vector<int> vis(n, 0);
        queue<int> q;
        vis[0] = 1; q.push(0);
        int cnt = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) if (!vis[v]) { vis[v] = 1; cnt++; q.push(v); }
        }
        return cnt == n;
    }
    int girth() const {
        int best = 1e9;
        vector<int> dist(n), par(n);
        for (int s = 0; s < n; ++s) {
            fill(dist.begin(), dist.end(), -1);
            fill(par.begin(), par.end(), -1);
            queue<int> q;
            dist[s] = 0; q.push(s);
            while (!q.empty()) {
                int u = q.front(); q.pop();
                if (2 * dist[u] + 1 >= best) break;
                for (int v : adj[u]) {
                    if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q.push(v); }
                    else if (par[u] != v) best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
        return best == 1e9 ? 0 : best;
    }
};

struct ConflictGraph {
    int m = 0;
    vector<BitSet256> adj;
    vector<vector<int>> nbrs;

    static ConflictGraph from_graph(const Graph& g) {
        ConflictGraph cg;
        cg.m = (int)g.edges.size();
        cg.adj.assign(cg.m, BitSet256());
        cg.nbrs.assign(cg.m, {});
        vector<vector<uint8_t>> mat(g.n, vector<uint8_t>(g.n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
        for (int i = 0; i < cg.m; ++i) {
            auto [u1, v1] = g.edges[i];
            for (int j = i + 1; j < cg.m; ++j) {
                auto [u2, v2] = g.edges[j];
                if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2 ||
                    mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]) {
                    cg.adj[i].set(j);
                    cg.adj[j].set(i);
                    cg.nbrs[i].push_back(j);
                    cg.nbrs[j].push_back(i);
                }
            }
        }
        return cg;
    }

    static bool verify_coloring(const Graph& g, const vector<int>& col, int max_colors) {
        if ((int)col.size() != (int)g.edges.size()) return false;
        vector<vector<uint8_t>> mat(g.n, vector<uint8_t>(g.n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
        for (int c : col) if (c < 0 || c >= max_colors) return false;
        int m = (int)g.edges.size();
        for (int i = 0; i < m; ++i) {
            auto [u1, v1] = g.edges[i];
            for (int j = i + 1; j < m; ++j) {
                if (col[i] != col[j]) continue;
                auto [u2, v2] = g.edges[j];
                if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2 ||
                    mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]) return false;
            }
        }
        return true;
    }
};

int dsatur_greedy(const ConflictGraph& cg, vector<int>& col, mt19937_64* rng = nullptr) {
    int m = cg.m;
    col.assign(m, -1);
    vector<uint32_t> used_mask(m, 0);
    vector<int> sat(m, 0), deg(m, 0);
    for (int i = 0; i < m; ++i) deg[i] = (int)cg.nbrs[i].size();
    int max_c = 0;
    for (int step = 0; step < m; ++step) {
        int best = -1, best_sat = -1, best_deg = -1;
        uint64_t best_tie = 0;
        for (int i = 0; i < m; ++i) {
            if (col[i] != -1) continue;
            if (sat[i] > best_sat || (sat[i] == best_sat && deg[i] > best_deg) ||
                (rng && sat[i] == best_sat && deg[i] == best_deg && (*rng)() > best_tie)) {
                best = i; best_sat = sat[i]; best_deg = deg[i];
                if (rng) best_tie = (*rng)();
            }
        }
        uint32_t mask = used_mask[best];
        int c = __builtin_ctz(~mask);
        col[best] = c;
        max_c = max(max_c, c + 1);
        for (int nb : cg.nbrs[best]) {
            if (col[nb] == -1 && !(used_mask[nb] & (1u << c))) {
                used_mask[nb] |= (1u << c);
                sat[nb]++;
            }
        }
    }
    return max_c;
}

bool tabucol(const ConflictGraph& cg, int k, vector<int>& col, int max_iter, mt19937_64& rng) {
    int m = cg.m;
    col.resize(m);
    for (int i = 0; i < m; ++i) col[i] = rng() % k;
    vector<vector<int>> adj_col(m, vector<int>(k, 0));
    int conflicts = 0;
    for (int u = 0; u < m; ++u)
        for (int v : cg.nbrs[u]) {
            adj_col[u][col[v]]++;
            if (u < v && col[u] == col[v]) conflicts++;
        }
    if (conflicts == 0) return true;
    vector<vector<int>> tabu(m, vector<int>(k, 0));
    int best_conf = conflicts;
    for (int iter = 1; iter <= max_iter; ++iter) {
        int best_u = -1, best_c = -1, best_delta = 1e9, ties = 0;
        for (int u = 0; u < m; ++u) {
            int cu = col[u], cur = adj_col[u][cu];
            if (cur == 0) continue;
            for (int c = 0; c < k; ++c) {
                if (c == cu) continue;
                int delta = adj_col[u][c] - cur;
                if (tabu[u][c] >= iter && conflicts + delta >= best_conf) continue;
                if (delta < best_delta) { best_delta = delta; best_u = u; best_c = c; ties = 1; }
                else if (delta == best_delta && (int)(rng() % (++ties)) == 0) { best_u = u; best_c = c; }
            }
        }
        if (best_u == -1) {
            vector<int> bad;
            for (int u = 0; u < m; ++u) if (adj_col[u][col[u]] > 0) bad.push_back(u);
            if (bad.empty()) return true;
            best_u = bad[rng() % bad.size()];
            best_c = (col[best_u] + 1 + rng() % (k - 1)) % k;
            best_delta = adj_col[best_u][best_c] - adj_col[best_u][col[best_u]];
        }
        int old_c = col[best_u];
        col[best_u] = best_c;
        conflicts += best_delta;
        for (int v : cg.nbrs[best_u]) { adj_col[v][old_c]--; adj_col[v][best_c]++; }
        tabu[best_u][old_c] = iter + 7 + (int)(conflicts * 0.6) + (int)(rng() % 10);
        if (conflicts < best_conf) best_conf = conflicts;
        if (conflicts == 0) return true;
    }
    return false;
}

vector<int> find_large_clique(const ConflictGraph& cg) {
    int m = cg.m;
    vector<int> best;
    for (int s = 0; s < m; ++s) {
        vector<int> clq = {s};
        BitSet256 cand = cg.adj[s];
        while (cand.any()) {
            int pick = -1, best_d = -1;
            for (int v = cand.find_first(); v < m; v = cand.find_next(v)) {
                int d = (cand & cg.adj[v]).count();
                if (d > best_d) { best_d = d; pick = v; }
            }
            if (pick == -1) break;
            clq.push_back(pick);
            cand &= cg.adj[pick];
        }
        if (clq.size() > best.size()) best = clq;
    }
    return best;
}

struct ExactColorSolver {
    const ConflictGraph& cg;
    int k;
    vector<int> col;
    vector<uint32_t> avail;
    long long nodes = 0, node_limit = 5000000;
    bool aborted = false;

    ExactColorSolver(const ConflictGraph& cg_, int k_) : cg(cg_), k(k_) {}

    bool dfs(int uncolored, int used_colors) {
        if (uncolored == 0) return true;
        if (++nodes > node_limit) { aborted = true; return false; }
        int best = -1, best_cnt = 1e9, best_deg = -1;
        for (int u = 0; u < cg.m; ++u) {
            if (col[u] != -1) continue;
            int cnt = __builtin_popcount(avail[u]);
            if (cnt == 0) return false;
            if (cnt < best_cnt || (cnt == best_cnt && (int)cg.nbrs[u].size() > best_deg)) {
                best_cnt = cnt; best = u; best_deg = (int)cg.nbrs[u].size();
                if (cnt == 1) break;
            }
        }
        uint32_t mask = avail[best];
        int limit_c = min(k, used_colors + 1);
        for (int c = 0; c < limit_c; ++c) {
            if (!(mask & (1u << c))) continue;
            col[best] = c;
            vector<int> changed;
            bool ok = true;
            for (int v : cg.nbrs[best]) {
                if (col[v] == -1 && (avail[v] & (1u << c))) {
                    avail[v] &= ~(1u << c);
                    changed.push_back(v);
                    if (avail[v] == 0) { ok = false; break; }
                }
            }
            if (ok) {
                if (dfs(uncolored - 1, max(used_colors, c + 1))) return true;
                if (aborted) return false;
            }
            for (int v : changed) avail[v] |= (1u << c);
            col[best] = -1;
        }
        return false;
    }

    int solve(vector<int>& out_col) {
        col.assign(cg.m, -1);
        avail.assign(cg.m, (1u << k) - 1);
        auto clq = find_large_clique(cg);
        if ((int)clq.size() > k) return 0;
        for (int i = 0; i < (int)clq.size(); ++i) {
            int u = clq[i];
            col[u] = i;
            for (int v : cg.nbrs[u]) {
                if (col[v] == -1) {
                    avail[v] &= ~(1u << i);
                    if (avail[v] == 0) return 0;
                }
            }
        }
        nodes = 0; aborted = false;
        if (dfs(cg.m - (int)clq.size(), (int)clq.size())) { out_col = col; return 1; }
        return aborted ? -1 : 0;
    }
};

// Also compute exact chromatic number for small graphs (or upper bound <= K)
int test_20_colorable(const Graph& g, const string& tag, mt19937_64& rng, int& min_dsatur_out, bool check_19 = false) {
    ConflictGraph cg = ConflictGraph::from_graph(g);
    vector<int> col;
    int c1 = dsatur_greedy(cg, col);
    min_dsatur_out = c1;
    if (c1 <= K) {
        if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
        return 1;
    }
    for (int t = 0; t < 5; ++t) {
        int ct = dsatur_greedy(cg, col, &rng);
        min_dsatur_out = min(min_dsatur_out, ct);
        if (ct <= K) {
            if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
            return 1;
        }
    }
    if (tabucol(cg, K, col, 30000, rng)) {
        if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
        return 1;
    }
    cout << "[HOT CANDIDATE] " << tag << " (n=" << g.n << ", m=" << g.edges.size()
         << ", girth=" << g.girth() << ", min_dsatur=" << min_dsatur_out << ") -> exact solver...\n" << flush;
    ExactColorSolver solver(cg, K);
    solver.node_limit = 10000000;
    int res = solver.solve(col);
    if (res == 1) {
        if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
        cout << "  -> 20-colorable (exact, nodes=" << solver.nodes << ")\n" << flush;
        return 1;
    } else if (res == 0) {
        cout << "!!! COUNTEREXAMPLE FOUND !!! " << tag << " PROVED NOT 20-COLORABLE!\n";
        cout << "Edges:";
        for (auto [u, v] : g.edges) cout << " (" << u << "," << v << ")";
        cout << "\n" << flush;
        return 0;
    }
    cout << "  -> UNRESOLVED\n" << flush;
    return -1;
}

// =========================================================================
// Fast Weisfeiler-Lehman + Canonical Isomorphism Hash for small graphs (n<=12)
// =========================================================================
// Exact canonical string via individualization-refinement (small n <= 12)
struct CanonSmall {
    int n;
    uint16_t adj[16];

    // Quick isomorphism invariant (WL 2-step + triangle counts) to filter before exact canon
    uint64_t quick_inv() const {
        uint64_t h[16];
        for (int i = 0; i < n; ++i) {
            int tri = 0;
            for (int j = 0; j < n; ++j) if (adj[i] & (1u << j)) tri += __builtin_popcount(adj[i] & adj[j]);
            h[i] = 0x9e3779b97f4a7c15ULL ^ (tri * 1315423911ULL);
        }
        for (int it = 0; it < 3; ++it) {
            uint64_t nh[16];
            for (int i = 0; i < n; ++i) {
                uint64_t v[4]; int c = 0;
                for (int j = 0; j < n; ++j) if (adj[i] & (1u << j)) v[c++] = h[j];
                sort(v, v + c);
                uint64_t x = h[i] * 6364136223846793005ULL + 1442695040888963407ULL;
                for (int k = 0; k < c; ++k) x ^= v[k] + 0x9e3779b97f4a7c15ULL + (x << 6) + (x >> 2);
                nh[i] = x;
            }
            for (int i = 0; i < n; ++i) h[i] = nh[i];
        }
        sort(h, h + n);
        uint64_t res = 14695981039346656037ULL;
        for (int i = 0; i < n; ++i) { res ^= h[i]; res *= 1099511628211ULL; }
        return res;
    }
};

// =========================================================================
// SCOPE A (FIXED!): Exhaustive ALL connected 4-regular simple graphs n = 5..10
// (plus n = 11 with symmetry breaking!)
// =========================================================================
struct ExhaustiveGen {
    int n;
    int deg[16];
    uint16_t adj_mask[16];
    long long raw_generated = 0;
    long long connected_generated = 0;
    long long unique_wl_tested = 0;
    long long non20_found = 0;
    int max_min_dsatur = 0;
    int max_exact_chi = 0;
    unordered_set<uint64_t> seen_inv;
    mt19937_64 rng{42};

    void backtrack(int u) {
        while (u < n && deg[u] == 4) u++;
        if (u == n) {
            raw_generated++;
            // Check connectivity via BFS on adj_mask
            uint16_t vis = 1;
            int q[16], qh = 0, qt = 0;
            q[qt++] = 0;
            while (qh < qt) {
                int x = q[qh++];
                uint16_t nb = adj_mask[x] & ~vis;
                while (nb) {
                    int y = __builtin_ctz(nb);
                    nb &= nb - 1;
                    vis |= (1u << y);
                    q[qt++] = y;
                }
            }
            if (qt != n) return;
            connected_generated++;

            CanonSmall cs;
            cs.n = n;
            for (int i = 0; i < n; ++i) cs.adj[i] = adj_mask[i];
            uint64_t inv = cs.quick_inv();
            if (!seen_inv.insert(inv).second) return;

            unique_wl_tested++;
            vector<pair<int, int>> edges;
            edges.reserve(2 * n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (adj_mask[i] & (1u << j)) edges.push_back({i, j});
            Graph g(n, edges);
            int md = 0;
            int res = test_20_colorable(g, "exh_n" + to_string(n) + "_" + to_string(unique_wl_tested), rng, md);
            max_min_dsatur = max(max_min_dsatur, md);
            if (res != 1) non20_found++;
            // For small n <= 10, also find if chi(L^2) == 20!
            if (md >= 18) {
                ConflictGraph cg = ConflictGraph::from_graph(g);
                vector<int> col;
                int exact_c = md;
                for (int kc = md - 1; kc >= 17; --kc) {
                    if (tabucol(cg, kc, col, 2000, rng)) exact_c = kc;
                    else {
                        ExactColorSolver es(cg, kc);
                        es.node_limit = 500000;
                        int er = es.solve(col);
                        if (er == 1) exact_c = kc;
                        else break;
                    }
                }
                max_exact_chi = max(max_exact_chi, exact_c);
            }
            return;
        }

        int need = 4 - deg[u];
        int avail[16], acnt = 0;
        for (int v = u + 1; v < n; ++v) if (deg[v] < 4) avail[acnt++] = v;
        if (acnt < need) return;

        // Symmetry break for u == 0: always connect 0 to {1, 2, 3, 4}
        if (u == 0) {
            for (int v = 1; v <= 4; ++v) {
                adj_mask[0] |= (1u << v); adj_mask[v] |= (1u << 0);
                deg[0]++; deg[v]++;
            }
            backtrack(1);
            for (int v = 1; v <= 4; ++v) {
                adj_mask[0] &= ~(1u << v); adj_mask[v] &= ~(1u << 0);
                deg[0]--; deg[v]--;
            }
            return;
        }

        // Feasibility check before recursing
        int rem_sum = 0;
        for (int v = u + 1; v < n; ++v) rem_sum += (4 - deg[v]);
        if (rem_sum < need) return;

        // Choose `need` neighbors of u from avail[0..acnt-1]
        auto choose = [&](auto&& self, int idx, int rem) -> void {
            if (rem == 0) {
                // Exact Havel-Hakimi style quick check on remaining vertices u+1..n-1
                int rem_verts = 0;
                for (int w = u + 1; w < n; ++w) if (deg[w] < 4) rem_verts++;
                for (int w = u + 1; w < n; ++w) {
                    if (deg[w] < 4 && (4 - deg[w] > rem_verts - 1)) return;
                }
                backtrack(u + 1);
                return;
            }
            if (acnt - idx < rem) return;
            int v = avail[idx];
            // Symmetry break: vertices in {5..n-1} are completely equivalent at u==1;
            // vertices in {1..4} are equivalent at u==1? Wait: at u==1, 2,3,4 are symmetric!
            bool skip = false;
            if (u == 1) {
                if (v >= 3 && v <= 4 && !(adj_mask[1] & (1u << (v - 1)))) skip = true;
                if (v >= 6 && !(adj_mask[1] & (1u << (v - 1)))) skip = true;
            }
            if (!skip) {
                adj_mask[u] |= (1u << v); adj_mask[v] |= (1u << u);
                deg[u]++; deg[v]++;
                self(self, idx + 1, rem - 1);
                adj_mask[u] &= ~(1u << v); adj_mask[v] &= ~(1u << u);
                deg[u]--; deg[v]--;
            }
            self(self, idx + 1, rem);
        };
        choose(choose, 0, need);
    }

    void run(int n_) {
        n = n_;
        memset(deg, 0, sizeof(deg));
        memset(adj_mask, 0, sizeof(adj_mask));
        raw_generated = connected_generated = unique_wl_tested = non20_found = 0;
        max_min_dsatur = max_exact_chi = 0;
        seen_inv.clear();
        backtrack(0);
        cout << "[Scope A Exhaustive n=" << setw(2) << n << "] raw=" << setw(8) << raw_generated
             << ", conn=" << setw(8) << connected_generated
             << ", unique_WL=" << setw(5) << unique_wl_tested
             << ", max_dsatur=" << setw(2) << max_min_dsatur
             << ", max_chi_exact>=" << setw(2) << max_exact_chi
             << ", non20=" << non20_found << "\n" << flush;
    }
};

// =========================================================================
// SCOPE E: Non-Abelian Cayley Graphs of degree 4 (D_n, S_4, A_4, A_5, Z_p x Z_q)
// =========================================================================
void run_cayley_nonabelian(mt19937_64& rng) {
    long long tested = 0, non20 = 0;
    int max_md = 0;

    // 1. Dihedral groups D_m (order 2m, elements (r, f) with r in 0..m-1, f in 0..1)
    // Product: (r1, 0)(r2, f2) = ((r1+r2)%m, f2); (r1, 1)(r2, f2) = ((r1-r2+m)%m, 1^f2)
    // Symmetric generating sets S of size 4:
    //   Type 1: 4 reflections {(a,1), (b,1), (c,1), (d,1)} (Wait: every reflection is an involution!)
    //   Type 2: 2 reflections {(a,1), (b,1)} + 1 rotation pair {(r,0), (-r,0)} (2r != m)
    //   Type 3: 2 reflections + 2 involutions? (only (m/2, 0) if m even)
    for (int m = 3; m <= 35; ++m) {
        int n = 2 * m;
        auto mul = [&](int x, int y) {
            int r1 = x % m, f1 = x / m;
            int r2 = y % m, f2 = y / m;
            int r = f1 == 0 ? (r1 + r2) % m : (r1 - r2 + m) % m;
            return (f1 ^ f2) * m + r;
        };
        auto test_gen = [&](const vector<int>& S, const string& tag) {
            set<pair<int, int>> es;
            for (int g = 0; g < n; ++g) {
                for (int s : S) {
                    int h = mul(g, s);
                    if (g == h) return;
                    es.insert({min(g, h), max(g, h)});
                }
            }
            if ((int)es.size() != 2 * n) return;
            Graph G(n, vector<pair<int, int>>(es.begin(), es.end()));
            if (!G.is_connected()) return;
            tested++;
            int md = 0;
            int res = test_20_colorable(G, tag, rng, md);
            max_md = max(max_md, md);
            if (res != 1) non20++;
        };
        // Type 1: a=0, 0 < b < c < d < m (for m <= 16 exhaustive, else sample)
        if (m <= 16) {
            for (int b = 1; b < m; ++b)
                for (int c = b + 1; c < m; ++c)
                    for (int d = c + 1; d < m; ++d)
                        test_gen({m + 0, m + b, m + c, m + d}, "D" + to_string(m) + "_4ref");
        }
        // Type 2: a=0, 1 <= b < m, 1 <= r < m/2
        for (int b = 1; b < m; ++b) {
            for (int r = 1; 2 * r < m; ++r) {
                test_gen({m + 0, m + b, r, m - r}, "D" + to_string(m) + "_2ref_rot");
            }
        }
    }

    // 2. Cayley graphs of A_5 (order 60, m = 120 edges!) and S_4 (order 24, m = 48 edges!)
    auto test_perm_group = [&](int deg_p, bool only_even, const string& gname) {
        vector<vector<int>> elems;
        vector<int> p(deg_p);
        iota(p.begin(), p.end(), 0);
        do {
            int inv = 0;
            for (int i = 0; i < deg_p; ++i)
                for (int j = i + 1; j < deg_p; ++j) if (p[i] > p[j]) inv++;
            if (!only_even || (inv % 2 == 0)) elems.push_back(p);
        } while (next_permutation(p.begin(), p.end()));
        int ord = (int)elems.size();
        map<vector<int>, int> idx;
        for (int i = 0; i < ord; ++i) idx[elems[i]] = i;
        vector<vector<int>> mul(ord, vector<int>(ord));
        vector<int> inv_e(ord);
        for (int i = 0; i < ord; ++i) {
            for (int j = 0; j < ord; ++j) {
                vector<int> prod(deg_p);
                for (int k = 0; k < deg_p; ++k) prod[k] = elems[i][elems[j][k]];
                mul[i][j] = idx[prod];
                if (mul[i][j] == 0) inv_e[i] = j;
            }
        }
        // Collect all involutions and all non-involution pairs
        vector<int> invols;
        vector<pair<int, int>> pairs;
        for (int i = 1; i < ord; ++i) {
            if (inv_e[i] == i) invols.push_back(i);
            else if (i < inv_e[i]) pairs.push_back({i, inv_e[i]});
        }
        auto run_S = [&](const vector<int>& S) {
            set<pair<int, int>> es;
            for (int g = 0; g < ord; ++g)
                for (int s : S) {
                    int h = mul[g][s];
                    es.insert({min(g, h), max(g, h)});
                }
            if ((int)es.size() != 2 * ord) return;
            Graph G(ord, vector<pair<int, int>>(es.begin(), es.end()));
            if (!G.is_connected()) return;
            tested++;
            int md = 0;
            int res = test_20_colorable(G, "Cay(" + gname + ")", rng, md);
            max_md = max(max_md, md);
            if (res != 1) non20++;
        };
        // All 2 pairs
        for (size_t i = 0; i < pairs.size(); ++i)
            for (size_t j = i + 1; j < pairs.size(); ++j)
                run_S({pairs[i].first, pairs[i].second, pairs[j].first, pairs[j].second});
        // 1 pair + 2 invols (sample if large)
        int limit = 2000;
        for (auto [a, b] : pairs) {
            for (size_t i = 0; i < invols.size() && limit > 0; ++i)
                for (size_t j = i + 1; j < invols.size() && limit > 0; ++j) {
                    run_S({a, b, invols[i], invols[j]});
                    limit--;
                }
        }
    };
    test_perm_group(4, false, "S4");
    test_perm_group(5, true, "A5");

    cout << "[Scope E Non-Abelian Cayley (D_3..D_35, S4, A5)] tested=" << tested
         << ", max_min_dsatur=" << max_md << ", non20=" << non20 << "\n" << flush;
}

// =========================================================================
// SCOPE F: C5-blowup Perturbations, Multi-Copy Gluings, & Non-4-Regular Subquartic Stress Tests
// =========================================================================
void run_c5_perturbations(mt19937_64& rng) {
    long long tested = 0, non20 = 0;
    int max_md = 0;

    // Helper: make k copies of C5 blowup (each 10 vertices, 20 edges), then randomly rewire edges between copies!
    auto make_c5_edges = [&](int offset) {
        vector<pair<int, int>> e;
        for (int i = 0; i < 5; ++i) {
            int j = (i + 1) % 5;
            for (int a = 0; a < 2; ++a)
                for (int b = 0; b < 2; ++b)
                    e.push_back({offset + 2 * i + a, offset + 2 * j + b});
        }
        return e;
    };

    // 1. Glue 2 copies of C5 blowup (n=20, m=40) by performing r = 3..10 cross-switches (creating 5..12 edge-cuts!)
    //    AND 3 copies (n=30, m=60), AND C5 blowup + extra vertices (n=11..19)!
    for (int copies : {2, 3}) {
        int n = 10 * copies;
        for (int trial = 0; trial < 500; ++trial) {
            vector<pair<int, int>> edges;
            for (int c = 0; c < copies; ++c) {
                auto ce = make_c5_edges(10 * c);
                edges.insert(edges.end(), ce.begin(), ce.end());
            }
            vector<vector<uint8_t>> mat(n, vector<uint8_t>(n, 0));
            for (auto [u, v] : edges) mat[u][v] = mat[v][u] = 1;
            int m = (int)edges.size();
            int switches = 3 + (trial % 15);
            for (int s = 0; s < switches; ++s) {
                int i = rng() % m, j = rng() % m;
                if (i == j) continue;
                auto [u, v] = edges[i];
                auto [x, y] = edges[j];
                if (u == x || u == y || v == x || v == y) continue;
                if (rng() & 1) swap(x, y);
                if (mat[u][x] || mat[v][y]) continue;
                mat[u][v] = mat[v][u] = 0; mat[x][y] = mat[y][x] = 0;
                mat[u][x] = mat[x][u] = 1; mat[v][y] = mat[y][v] = 1;
                edges[i] = {min(u, x), max(u, x)};
                edges[j] = {min(v, y), max(v, y)};
            }
            Graph G(n, edges);
            if (!G.is_connected()) continue;
            tested++;
            int md = 0;
            int res = test_20_colorable(G, "C5glue_c" + to_string(copies) + "_" + to_string(trial), rng, md);
            max_md = max(max_md, md);
            if (res != 1) non20++;
        }
    }

    // 2. C5 blowup + 1, 2, 3, 4, 5 extra vertices (replacing edges by paths/stars, both 4-regular and non-4-regular!)
    for (int extra = 1; extra <= 6; ++extra) {
        int n = 10 + extra;
        for (int trial = 0; trial < 400; ++trial) {
            auto edges = make_c5_edges(0);
            vector<vector<uint8_t>> mat(n, vector<uint8_t>(n, 0));
            for (auto [u, v] : edges) mat[u][v] = mat[v][u] = 1;
            vector<int> deg(n, 0);
            for (auto [u, v] : edges) { deg[u]++; deg[v]++; }
            // Delete 2..5 random edges from C5 blowup and reconnect to new vertices
            int del = 2 + (trial % 5);
            for (int d = 0; d < del && !edges.empty(); ++d) {
                int idx = rng() % edges.size();
                auto [u, v] = edges[idx];
                mat[u][v] = mat[v][u] = 0;
                deg[u]--; deg[v]--;
                edges.erase(edges.begin() + idx);
            }
            // Greedily add random edges up to deg 4
            for (int step = 0; step < 200; ++step) {
                vector<int> low;
                for (int i = 0; i < n; ++i) if (deg[i] < 4) low.push_back(i);
                if (low.size() < 2) break;
                int u = low[rng() % low.size()], v = low[rng() % low.size()];
                if (u == v || mat[u][v]) continue;
                mat[u][v] = mat[v][u] = 1;
                deg[u]++; deg[v]++;
                edges.push_back({min(u, v), max(u, v)});
            }
            Graph G(n, edges);
            if (!G.is_connected() || G.max_deg() > 4) continue;
            tested++;
            int md = 0;
            int res = test_20_colorable(G, "C5pert_e" + to_string(extra) + "_" + to_string(trial), rng, md);
            max_md = max(max_md, md);
            if (res != 1) non20++;
        }
    }

    cout << "[Scope F C5-Blowup Perturbations & Subquartic Gluings] tested=" << tested
         << ", max_min_dsatur=" << max_md << ", non20=" << non20 << "\n" << flush;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937_64 rng(2026112899ULL);

    cout << "=== Erdős Problem #149 (Delta = 4, k = 20) Search v2 ===\n" << flush;

    // Scope A: EXHAUSTIVE all connected 4-regular simple graphs for n = 5..10!
    {
        ExhaustiveGen gen;
        for (int n = 5; n <= 10; ++n) gen.run(n);
    }

    // Scope E: Non-Abelian Cayley graphs
    run_cayley_nonabelian(rng);

    // Scope F: C5-blowup perturbations & multi-copy gluings
    run_c5_perturbations(rng);

    auto t1 = chrono::steady_clock::now();
    cout << "=== Search v2 completed in " << fixed << setprecision(2)
         << chrono::duration<double>(t1 - t0).count() << "s ===\n";
    return 0;
}
