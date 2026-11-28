#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

// Maximum edges supported by fast bitset conflict graph (256 edges => n <= 128 for 4-regular)
static constexpr int MAXM = 256;
static constexpr int K = 20;

struct Graph {
    int n = 0;
    vector<pair<int, int>> edges;
    vector<vector<int>> adj; // vertex -> list of neighbors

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

    bool is_simple() const {
        for (int u = 0; u < n; ++u) {
            auto nb = adj[u];
            sort(nb.begin(), nb.end());
            for (size_t i = 0; i < nb.size(); ++i) {
                if (nb[i] == u) return false;
                if (i > 0 && nb[i] == nb[i - 1]) return false;
            }
        }
        return true;
    }

    int girth() const {
        int best = 1e9;
        vector<int> dist(n), par(n);
        for (int s = 0; s < n; ++s) {
            fill(dist.begin(), dist.end(), -1);
            fill(par.begin(), par.end(), -1);
            queue<int> q;
            dist[s] = 0;
            q.push(s);
            while (!q.empty()) {
                int u = q.front();
                q.pop();
                if (2 * dist[u] + 1 >= best) break;
                for (int v : adj[u]) {
                    if (dist[v] == -1) {
                        dist[v] = dist[u] + 1;
                        par[v] = u;
                        q.push(v);
                    } else if (par[u] != v) {
                        best = min(best, dist[u] + dist[v] + 1);
                    }
                }
            }
        }
        return best == 1e9 ? 0 : best;
    }

    bool is_connected() const {
        if (n == 0) return true;
        vector<int> vis(n, 0);
        queue<int> q;
        vis[0] = 1;
        q.push(0);
        int cnt = 1;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            for (int v : adj[u]) {
                if (!vis[v]) {
                    vis[v] = 1;
                    cnt++;
                    q.push(v);
                }
            }
        }
        return cnt == n;
    }
};

// Fast 256-bit bitset (portable across clang/libc++ and gcc/libstdc++)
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
    inline BitSet256 operator~() const {
        return {{~w[0], ~w[1], ~w[2], ~w[3]}};
    }
    inline BitSet256& operator&=(const BitSet256& o) {
        w[0] &= o.w[0]; w[1] &= o.w[1]; w[2] &= o.w[2]; w[3] &= o.w[3];
        return *this;
    }
};

struct ConflictGraph {
    int m = 0;
    vector<BitSet256> adj;
    vector<vector<int>> nbrs;

    static ConflictGraph from_graph(const Graph& g) {
        ConflictGraph cg;
        cg.m = (int)g.edges.size();
        if (cg.m > MAXM) {
            cerr << "Too many edges: " << cg.m << "\n";
            exit(1);
        }
        cg.adj.assign(cg.m, BitSet256());
        cg.nbrs.assign(cg.m, {});
        // Build vertex adjacency matrix for O(1) edge lookup
        vector<vector<uint8_t>> mat(g.n, vector<uint8_t>(g.n, 0));
        for (auto [u, v] : g.edges) {
            mat[u][v] = mat[v][u] = 1;
        }
        for (int i = 0; i < cg.m; ++i) {
            auto [u1, v1] = g.edges[i];
            for (int j = i + 1; j < cg.m; ++j) {
                auto [u2, v2] = g.edges[j];
                bool conflict = (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2 ||
                                 mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]);
                if (conflict) {
                    cg.adj[i].set(j);
                    cg.adj[j].set(i);
                    cg.nbrs[i].push_back(j);
                    cg.nbrs[j].push_back(i);
                }
            }
        }
        return cg;
    }

    // Verify a strong edge coloring directly on G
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
                    mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]) {
                    return false;
                }
            }
        }
        return true;
    }
};

// Fast greedy DSATUR coloring (returns number of colors used, fills col)
int dsatur_greedy(const ConflictGraph& cg, vector<int>& col, mt19937_64* rng = nullptr) {
    int m = cg.m;
    col.assign(m, -1);
    vector<uint32_t> used_mask(m, 0);
    vector<int> sat(m, 0), deg(m, 0);
    for (int i = 0; i < m; ++i) deg[i] = (int)cg.nbrs[i].size();

    int max_c = 0;
    for (int step = 0; step < m; ++step) {
        int best = -1;
        int best_sat = -1, best_deg = -1;
        uint64_t best_tie = 0;
        for (int i = 0; i < m; ++i) {
            if (col[i] != -1) continue;
            if (sat[i] > best_sat || (sat[i] == best_sat && deg[i] > best_deg) ||
                (rng && sat[i] == best_sat && deg[i] == best_deg && (*rng)() > best_tie)) {
                best = i;
                best_sat = sat[i];
                best_deg = deg[i];
                if (rng) best_tie = (*rng)();
            }
        }
        uint32_t mask = used_mask[best];
        int c = 0;
        while (mask & (1u << c)) c++;
        col[best] = c;
        max_c = max(max_c, c + 1);
        for (int nb : cg.nbrs[best]) {
            if (col[nb] == -1) {
                if (!(used_mask[nb] & (1u << c))) {
                    used_mask[nb] |= (1u << c);
                    sat[nb]++;
                }
            }
        }
    }
    return max_c;
}

// Fast TabuCol for k colors (returns true if valid k-coloring found)
bool tabucol(const ConflictGraph& cg, int k, vector<int>& col, int max_iter, mt19937_64& rng) {
    int m = cg.m;
    col.resize(m);
    for (int i = 0; i < m; ++i) col[i] = rng() % k;
    vector<vector<int>> adj_col(m, vector<int>(k, 0));
    int conflicts = 0;
    for (int u = 0; u < m; ++u) {
        for (int v : cg.nbrs[u]) {
            adj_col[u][col[v]]++;
            if (u < v && col[u] == col[v]) conflicts++;
        }
    }
    if (conflicts == 0) return true;
    vector<vector<int>> tabu(m, vector<int>(k, 0));
    int best_conf = conflicts;

    for (int iter = 1; iter <= max_iter; ++iter) {
        int best_u = -1, best_c = -1, best_delta = 1e9;
        int ties = 0;
        for (int u = 0; u < m; ++u) {
            int cu = col[u];
            int cur = adj_col[u][cu];
            if (cur == 0) continue;
            for (int c = 0; c < k; ++c) {
                if (c == cu) continue;
                int delta = adj_col[u][c] - cur;
                bool is_tabu = (tabu[u][c] >= iter);
                if (is_tabu && conflicts + delta >= best_conf) continue;
                if (delta < best_delta) {
                    best_delta = delta;
                    best_u = u;
                    best_c = c;
                    ties = 1;
                } else if (delta == best_delta) {
                    ties++;
                    if ((int)(rng() % ties) == 0) {
                        best_u = u;
                        best_c = c;
                    }
                }
            }
        }
        if (best_u == -1) {
            // Pick random conflicting move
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
        for (int v : cg.nbrs[best_u]) {
            adj_col[v][old_c]--;
            adj_col[v][best_c]++;
        }
        tabu[best_u][old_c] = iter + 7 + (int)(conflicts * 0.6) + (int)(rng() % 10);
        if (conflicts < best_conf) best_conf = conflicts;
        if (conflicts == 0) return true;
    }
    return false;
}

// Find a large clique in cg (for symmetry breaking in exact solver)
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
                if (d > best_d) {
                    best_d = d;
                    pick = v;
                }
            }
            if (pick == -1) break;
            clq.push_back(pick);
            cand &= cg.adj[pick];
        }
        if (clq.size() > best.size()) best = clq;
    }
    return best;
}

// Exact k-coloring solver via DSATUR + forward checking + symmetry breaking
struct ExactColorSolver {
    const ConflictGraph& cg;
    int k;
    vector<int> col;
    vector<uint32_t> avail;
    long long nodes = 0;
    long long node_limit = 5000000;
    bool aborted = false;

    ExactColorSolver(const ConflictGraph& cg_, int k_) : cg(cg_), k(k_) {}

    bool dfs(int uncolored, int used_colors) {
        if (uncolored == 0) return true;
        if (++nodes > node_limit) {
            aborted = true;
            return false;
        }
        // Choose uncolored vertex with minimum remaining colors (MRV), tie-break by max uncolored degree
        int best = -1, best_cnt = 1e9, best_deg = -1;
        for (int u = 0; u < cg.m; ++u) {
            if (col[u] != -1) continue;
            int cnt = __builtin_popcount(avail[u]);
            if (cnt == 0) return false;
            if (cnt < best_cnt) {
                best_cnt = cnt;
                best = u;
                best_deg = (int)cg.nbrs[u].size();
                if (cnt == 1) break;
            } else if (cnt == best_cnt) {
                int d = (int)cg.nbrs[u].size();
                if (d > best_deg) {
                    best = u;
                    best_deg = d;
                }
            }
        }
        uint32_t mask = avail[best];
        // Symmetry breaking: at most one brand-new color (used_colors)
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
                    if (avail[v] == 0) {
                        ok = false;
                        break;
                    }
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

    // Returns: 1 = k-colorable, 0 = PROVED NOT k-colorable, -1 = node limit hit
    int solve(vector<int>& out_col) {
        col.assign(cg.m, -1);
        uint32_t full = (1u << k) - 1;
        avail.assign(cg.m, full);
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
        nodes = 0;
        aborted = false;
        bool ok = dfs(cg.m - (int)clq.size(), (int)clq.size());
        if (ok) {
            out_col = col;
            return 1;
        }
        return aborted ? -1 : 0;
    }
};

// Exact maximum independent set in ConflictGraph (= maximum induced matching in G)
int exact_max_ind_matching(const ConflictGraph& cg, int time_node_limit = 200000) {
    int m = cg.m;
    vector<BitSet256> comp(m);
    BitSet256 all_mask;
    for (int i = 0; i < m; ++i) all_mask.set(i);
    for (int i = 0; i < m; ++i) {
        comp[i] = all_mask ^ cg.adj[i];
        comp[i].reset(i);
    }
    int best = 0;
    int nodes = 0;
    auto dfs = [&](auto&& self, BitSet256 cand, int sz) -> void {
        if (++nodes > time_node_limit) return;
        int rem = cand.count();
        if (sz + rem <= best) return;
        if (rem == 0) {
            best = max(best, sz);
            return;
        }
        int u = cand.find_first();
        BitSet256 branch = cand & ~comp[u];
        for (int v = branch.find_first(); v < m; v = branch.find_next(v)) {
            cand.reset(v);
            self(self, cand & comp[v], sz + 1);
            if (nodes > time_node_limit) return;
        }
    };
    dfs(dfs, all_mask, 0);
    return best;
}

// Check if G is 20-colorable; returns true if 20-colorable, false if COUNTEREXAMPLE or unresolved
// Sets status: 1 = 20-colorable (verified), 0 = PROVED NOT 20-colorable!, -1 = unresolved
int test_20_colorable(const Graph& g, const string& tag, mt19937_64& rng, int& min_dsatur_out) {
    ConflictGraph cg = ConflictGraph::from_graph(g);
    vector<int> col;
    int c1 = dsatur_greedy(cg, col);
    min_dsatur_out = c1;
    if (c1 <= K) {
        if (!ConflictGraph::verify_coloring(g, col, K)) {
            cerr << "INTERNAL BUG: dsatur invalid coloring!\n";
            exit(1);
        }
        return 1;
    }
    // Try randomized DSATUR 5 times
    for (int t = 0; t < 5; ++t) {
        int ct = dsatur_greedy(cg, col, &rng);
        min_dsatur_out = min(min_dsatur_out, ct);
        if (ct <= K) {
            if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
            return 1;
        }
    }
    // Try TabuCol
    if (tabucol(cg, K, col, 20000, rng)) {
        if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
        return 1;
    }
    // Try TabuCol longer
    if (tabucol(cg, K, col, 100000, rng)) {
        if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
        return 1;
    }
    // Exact solver!
    cout << "[HOT CANDIDATE] " << tag << " (n=" << g.n << ", m=" << g.edges.size()
         << ", girth=" << g.girth() << ", min_dsatur=" << min_dsatur_out << ") -> running exact solver...\n" << flush;
    ExactColorSolver solver(cg, K);
    solver.node_limit = 10000000;
    int res = solver.solve(col);
    if (res == 1) {
        if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
        cout << "  -> 20-colorable (exact solver, nodes=" << solver.nodes << ")\n" << flush;
        return 1;
    } else if (res == 0) {
        cout << "!!! COUNTEREXAMPLE FOUND !!! " << tag << " PROVED NOT 20-COLORABLE (nodes=" << solver.nodes << ")\n";
        cout << "Edges:";
        for (auto [u, v] : g.edges) cout << " (" << u << "," << v << ")";
        cout << "\n" << flush;
        return 0;
    } else {
        cout << "  -> UNRESOLVED within node limit (" << solver.node_limit << ")\n" << flush;
        return -1;
    }
}

// ============================================================
// SCOPE 1: Exhaustive generation of ALL 4-regular simple graphs on n vertices
// ============================================================
struct ExhaustiveGen {
    int n;
    vector<int> deg;
    vector<uint16_t> adj_mask;
    long long graphs_generated = 0;
    long long connected_tested = 0;
    long long non20_found = 0;
    int max_min_dsatur = 0;
    int max_omega = 0;
    mt19937_64 rng{42};

    // Canonical check / symmetry breaking via simple vertex ordering + degree sequence
    // For n <= 10, exact backtracking with fast degree-sequence pruning generates all 4-regular graphs
    void backtrack(int u, int v_start) {
        while (u < n && deg[u] == 4) u++;
        if (u == n) {
            graphs_generated++;
            vector<pair<int, int>> edges;
            edges.reserve(2 * n);
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (adj_mask[i] & (1u << j)) edges.push_back({i, j});
                }
            }
            Graph g(n, edges);
            if (!g.is_connected()) return;
            connected_tested++;
            int md = 0;
            int res = test_20_colorable(g, "exhaustive_n" + to_string(n) + "_" + to_string(connected_tested), rng, md);
            max_min_dsatur = max(max_min_dsatur, md);
            if (res != 1) non20_found++;
            return;
        }
        int need = 4 - deg[u];
        // Remaining available vertices with index >= v_start and deg < 4
        int avail[16], acnt = 0;
        for (int v = max(u + 1, v_start); v < n; ++v) {
            if (deg[v] < 4) avail[acnt++] = v;
        }
        if (acnt < need) return;
        // Choose `need` vertices from avail
        // Symmetry breaking for u == 0: always choose 1,2,3,4
        if (u == 0) {
            for (int v = 1; v <= 4; ++v) {
                adj_mask[0] |= (1u << v);
                adj_mask[v] |= (1u << 0);
                deg[0]++;
                deg[v]++;
            }
            backtrack(1, 2);
            for (int v = 1; v <= 4; ++v) {
                adj_mask[0] &= ~(1u << v);
                adj_mask[v] &= ~(1u << 0);
                deg[0]--;
                deg[v]--;
            }
            return;
        }
        // Recursive choose `need` items from avail[0..acnt-1]
        auto choose = [&](auto&& self, int idx, int rem) -> void {
            if (rem == 0) {
                // Quick feasibility check: sum of remaining degrees >= 0 and max rem deg <= #other vertices with rem deg > 0
                int rem_verts = 0;
                for (int w = u + 1; w < n; ++w) if (deg[w] < 4) rem_verts++;
                for (int w = u + 1; w < n; ++w) {
                    if (4 - deg[w] > rem_verts - 1) return;
                }
                backtrack(u + 1, u + 2);
                return;
            }
            if (acnt - idx < rem) return;
            int v = avail[idx];
            // Symmetry break: if u == 1 and v > 5, vertices 5..n-1 are symmetric so only pick smallest unused!
            if (u == 1 && v > 5 && deg[v - 1] == 0) {
                // skip symmetry duplicate
            } else {
                adj_mask[u] |= (1u << v);
                adj_mask[v] |= (1u << u);
                deg[u]++;
                deg[v]++;
                self(self, idx + 1, rem - 1);
                adj_mask[u] &= ~(1u << v);
                adj_mask[v] &= ~(1u << u);
                deg[u]--;
                deg[v]--;
            }
            self(self, idx + 1, rem);
        };
        choose(choose, 0, need);
    }

    void run(int n_) {
        n = n_;
        deg.assign(n, 0);
        adj_mask.assign(n, 0);
        graphs_generated = connected_tested = non20_found = max_min_dsatur = 0;
        backtrack(0, 1);
        cout << "[Scope A Exhaustive n=" << n << "] generated=" << graphs_generated
             << ", connected_tested=" << connected_tested
             << ", max_min_dsatur=" << max_min_dsatur
             << ", non20=" << non20_found << "\n" << flush;
    }
};

// ============================================================
// SCOPE 2: ALL 4-regular circulant graphs C_n(a, b)
// ============================================================
void run_circulants(int max_n, mt19937_64& rng) {
    long long tested = 0, non20 = 0;
    int max_md = 0;
    double max_ratio = 0.0;
    string best_ratio_tag;
    for (int n = 5; n <= max_n; ++n) {
        for (int a = 1; 2 * a < n; ++a) {
            for (int b = a + 1; 2 * b < n; ++b) {
                // Check connectivity: gcd(n, a, b) == 1
                if (gcd(n, gcd(a, b)) != 1) continue;
                // Avoid duplicate pairs via simple unit check: skip if a > 1 and gcd(a, n) == 1
                // (Actually testing all pairs is super fast up to n=120!)
                vector<pair<int, int>> edges;
                edges.reserve(2 * n);
                set<pair<int, int>> es;
                for (int i = 0; i < n; ++i) {
                    int j1 = (i + a) % n;
                    int j2 = (i + b) % n;
                    es.insert({min(i, j1), max(i, j1)});
                    es.insert({min(i, j2), max(i, j2)});
                }
                if ((int)es.size() != 2 * n) continue;
                edges.assign(es.begin(), es.end());
                Graph g(n, edges);
                tested++;
                int md = 0;
                string tag = "circ_n" + to_string(n) + "_" + to_string(a) + "_" + to_string(b);
                int res = test_20_colorable(g, tag, rng, md);
                max_md = max(max_md, md);
                if (res != 1) non20++;
                if (n <= 32) {
                    ConflictGraph cg = ConflictGraph::from_graph(g);
                    int alpha = exact_max_ind_matching(cg, 50000);
                    if (alpha > 0) {
                        double ratio = (double)cg.m / alpha;
                        if (ratio > max_ratio) {
                            max_ratio = ratio;
                            best_ratio_tag = tag + " (m=" + to_string(cg.m) + ", alpha=" + to_string(alpha) + ")";
                        }
                    }
                }
            }
        }
    }
    cout << "[Scope B Circulants n=5.." << max_n << "] tested=" << tested
         << ", max_min_dsatur=" << max_md
         << ", max(m/alpha_ind)=" << fixed << setprecision(3) << max_ratio << " [" << best_ratio_tag << "]"
         << ", non20=" << non20 << "\n" << flush;
}

// ============================================================
// SCOPE 3: Structured Families (Line graphs of cubic graphs, Cayley, Robertson/Cages, Blowups)
// ============================================================
Graph line_graph(const Graph& h) {
    int m = (int)h.edges.size();
    vector<pair<int, int>> edges;
    for (int i = 0; i < m; ++i) {
        auto [u1, v1] = h.edges[i];
        for (int j = i + 1; j < m; ++j) {
            auto [u2, v2] = h.edges[j];
            if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) {
                edges.push_back({i, j});
            }
        }
    }
    return Graph(m, edges);
}

Graph generalized_petersen(int n, int k) {
    vector<pair<int, int>> edges;
    for (int i = 0; i < n; ++i) {
        edges.push_back({i, (i + 1) % n});
        edges.push_back({i, n + i});
        int u = n + i, v = n + (i + k) % n;
        if (u < v) edges.push_back({u, v});
        else if (u > v && 2 * k != n) edges.push_back({v, u});
    }
    sort(edges.begin(), edges.end());
    edges.erase(unique(edges.begin(), edges.end()), edges.end());
    return Graph(2 * n, edges);
}

// Robertson (4,5)-cage on 19 vertices (unique 4-regular girth-5 graph on 19 vertices)
// Wait: construct Robertson (4,5)-cage via standard adjacency:
// 19 vertices: 12-cycle 0..11 + 6 vertices 12..17 + center 18?
// Exact construction of Robertson graph (19 vertices, 4-regular, girth 5):
// Vertices 0..18:
// Outer 12-cycle: i -- (i+1)%12
// Chords on 0..11: (0,4),(4,8),(8,0)? No, that's a triangle!
// Standard Robertson (4,5)-cage:
// Let's use the exact known adjacency of Robertson's 19-vertex graph:
// V = Z_12 U {a0,a1,a2, b0,b1,b2, c} (12 + 3 + 3 + 1 = 19)
// Wait: let's verify degree=4 and girth=5 programmatically!
Graph make_robertson_19() {
    // Standard Robertson graph construction (19 vertices):
    // 0..11 form a 12-cycle.
    // 12..15? Actually Robertson graph has automorphism group D_12 (order 24):
    // Orbit of size 12: 0..11 (Wait: let's use exact edge list from House of Graphs / Wikipedia)
    // Edges of Robertson graph (19 vertices, 38 edges):
    // Actually: 0..11 is a 12-cycle: (i, (i+1)%12) [12 edges]
    // Plus 6 vertices 12..17:
    //   for k = 0..5: vertex 12+k is adjacent to: k, (k+6)%12? No, wait:
    // Let's check: vertex 18 (center) adjacent to 12,13,14,15? No, 18 has deg 4.
    // Let's use the exact known construction:
    // Vertices: 0 (deg 4) -> neighbors 1,2,3,4
    // Level 2: 12 vertices: 1->{5,6,7}, 2->{8,9,10}, 3->{11,12,13}, 4->{14,15,16}
    // Level 3: 2 vertices 17, 18.
    // Let's construct via exact known adjacency or search for girth-5 4-regular on 19 vertices!
    // Even simpler: we can build the (4,6)-cage (incidence graph of PG(2,3), 26 vertices, 52 edges)!
    vector<pair<int, int>> edges;
    return Graph(0, edges);
}

// Incidence graph of PG(2, 3): 13 points (0..12) and 13 lines (13..25), 4-regular, girth 6!
Graph make_pg23_cage() {
    // Points of PG(2, 3): triples (x,y,z) in F_3^3 \ {0} up to scalar
    vector<array<int, 3>> pts;
    for (int x = 0; x < 3; ++x)
        for (int y = 0; y < 3; ++y)
            for (int z = 0; z < 3; ++z) {
                if (x == 0 && y == 0 && z == 0) continue;
                int first = (x != 0) ? x : (y != 0 ? y : z);
                if (first == 1) pts.push_back({x, y, z});
            }
    vector<pair<int, int>> edges;
    for (int i = 0; i < 13; ++i) {
        for (int j = 0; j < 13; ++j) {
            int dot = (pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1] + pts[i][2] * pts[j][2]) % 3;
            if (dot == 0) edges.push_back({i, 13 + j});
        }
    }
    return Graph(26, edges);
}

// C5 blowup K_{2,2,2,2,2} (10 vertices, 20 edges, omega = 20)
Graph make_c5_blowup() {
    vector<pair<int, int>> edges;
    for (int i = 0; i < 5; ++i) {
        int j = (i + 1) % 5;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                edges.push_back({2 * i + a, 2 * j + b});
    }
    return Graph(10, edges);
}

// Random 4-regular simple graph via configuration model + restarts
Graph random_4_regular(int n, mt19937_64& rng, int min_girth = 3) {
    vector<int> stubs(4 * n);
    for (int i = 0; i < n; ++i)
        for (int k = 0; k < 4; ++k) stubs[4 * i + k] = i;

    for (int attempt = 0; attempt < 50000; ++attempt) {
        shuffle(stubs.begin(), stubs.end(), rng);
        bool ok = true;
        vector<pair<int, int>> edges;
        edges.reserve(2 * n);
        vector<vector<uint8_t>> mat(n, vector<uint8_t>(n, 0));
        for (int i = 0; i < 4 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || mat[u][v]) {
                ok = false;
                break;
            }
            mat[u][v] = mat[v][u] = 1;
            edges.push_back({min(u, v), max(u, v)});
        }
        if (!ok) continue;
        Graph g(n, edges);
        if (!g.is_connected()) continue;
        if (min_girth > 3 && g.girth() < min_girth) continue;
        return g;
    }
    return Graph();
}

// Construct girth-5 4-regular graphs via greedy/SA 2-switches minimizing short cycles
Graph search_high_girth_4reg(int n, int target_girth, mt19937_64& rng) {
    Graph g = random_4_regular(n, rng, 3);
    if (g.n == 0) return g;
    vector<vector<uint8_t>> mat(n, vector<uint8_t>(n, 0));
    for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
    auto count_short = [&]() -> int {
        int c3 = 0, c4 = 0, c5 = 0;
        for (int u = 0; u < n; ++u)
            for (int v = u + 1; v < n; ++v)
                if (mat[u][v])
                    for (int w = v + 1; w < n; ++w)
                        if (mat[u][w] && mat[v][w]) c3++;
        if (target_girth <= 4) return c3;
        // Count 4-cycles: pairs (u, w) with >= 2 common neighbors
        for (int u = 0; u < n; ++u)
            for (int w = u + 1; w < n; ++w) {
                int cn = 0;
                for (int v = 0; v < n; ++v) if (mat[u][v] && mat[w][v]) cn++;
                c4 += cn * (cn - 1) / 2;
            }
        c4 /= 2;
        if (target_girth <= 5) return 10 * c3 + c4;
        // For girth 6, also count 5-cycles roughly
        for (auto [u, v] : g.edges) {
            for (int a = 0; a < n; ++a) if (mat[u][a] && a != v)
                for (int b = 0; b < n; ++b) if (mat[v][b] && b != u && b != a)
                    for (int c = 0; c < n; ++c) if (mat[a][c] && mat[b][c] && c != u && c != v) c5++;
        }
        return 100 * c3 + 10 * c4 + c5 / 5;
    };

    int cur_cost = count_short();
    int m = (int)g.edges.size();
    for (int step = 0; step < 30000 && cur_cost > 0; ++step) {
        int i = rng() % m, j = rng() % m;
        if (i == j) continue;
        auto [u, v] = g.edges[i];
        auto [x, y] = g.edges[j];
        if (u == x || u == y || v == x || v == y) continue;
        if (rng() & 1) swap(x, y);
        if (mat[u][x] || mat[v][y]) continue;
        // Apply 2-switch
        mat[u][v] = mat[v][u] = 0;
        mat[x][y] = mat[y][x] = 0;
        mat[u][x] = mat[x][u] = 1;
        mat[v][y] = mat[y][v] = 1;
        g.edges[i] = {min(u, x), max(u, x)};
        g.edges[j] = {min(v, y), max(v, y)};
        int nc = count_short();
        if (nc <= cur_cost || (step < 10000 && (rng() % 100) < 3)) {
            cur_cost = nc;
        } else {
            // Revert
            mat[u][x] = mat[x][u] = 0;
            mat[v][y] = mat[y][v] = 0;
            mat[u][v] = mat[v][u] = 1;
            mat[x][y] = mat[y][x] = 1;
            g.edges[i] = {min(u, v), max(u, v)};
            g.edges[j] = {min(x, y), max(x, y)};
        }
    }
    return Graph(n, g.edges);
}

// ============================================================
// SCOPE 4: Evolutionary / Simulated Annealing 2-switch search on 4-regular graphs
// directly targeting HARD / NON-20-COLORABLE graphs!
// ============================================================
void run_local_search(const vector<int>& ns, int trials_per_n, int steps_per_trial, mt19937_64& rng) {
    long long total_graphs = 0, non20 = 0;
    int global_max_md = 0;
    double global_max_ratio = 0.0;
    string best_tag;

    for (int n : ns) {
        int best_md_n = 0;
        double best_ratio_n = 0.0;
        int max_e_cg_n = 0;
        for (int tr = 0; tr < trials_per_n; ++tr) {
            Graph g;
            if (tr % 3 == 0 && n >= 19) {
                g = search_high_girth_4reg(n, (n >= 26 && tr % 6 == 0) ? 6 : 5, rng);
            } else {
                g = random_4_regular(n, rng, 3);
            }
            if (g.n == 0 || !g.is_connected()) continue;

            vector<vector<uint8_t>> mat(n, vector<uint8_t>(n, 0));
            for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
            int m = (int)g.edges.size();

            // Score function: maximize (dsatur_colors * 10000 + conflict_edges)
            auto eval = [&](const Graph& gg) -> tuple<int, int, int> {
                ConflictGraph cg = ConflictGraph::from_graph(gg);
                vector<int> col;
                int md = dsatur_greedy(cg, col);
                int e_cg = 0;
                for (int i = 0; i < cg.m; ++i) e_cg += (int)cg.nbrs[i].size();
                e_cg /= 2;
                int alpha = 0;
                if (gg.n <= 25) alpha = exact_max_ind_matching(cg, 5000);
                return {md, e_cg, alpha};
            };

            auto [cur_md, cur_ecg, cur_alpha] = eval(g);
            total_graphs++;
            int cur_score = cur_md * 10000 + cur_ecg - cur_alpha * 3000;

            if (cur_md > best_md_n) best_md_n = cur_md;
            if (cur_ecg > max_e_cg_n) max_e_cg_n = cur_ecg;
            if (cur_alpha > 0) best_ratio_n = max(best_ratio_n, (double)m / cur_alpha);
            if (cur_md > K) {
                int md_check = cur_md;
                int res = test_20_colorable(g, "SA_init_n" + to_string(n) + "_t" + to_string(tr), rng, md_check);
                if (res != 1) non20++;
            }

            for (int step = 0; step < steps_per_trial; ++step) {
                int i = rng() % m, j = rng() % m;
                if (i == j) continue;
                auto [u, v] = g.edges[i];
                auto [x, y] = g.edges[j];
                if (u == x || u == y || v == x || v == y) continue;
                if (rng() & 1) swap(x, y);
                if (mat[u][x] || mat[v][y]) continue;

                mat[u][v] = mat[v][u] = 0;
                mat[x][y] = mat[y][x] = 0;
                mat[u][x] = mat[x][u] = 1;
                mat[v][y] = mat[y][v] = 1;
                g.edges[i] = {min(u, x), max(u, x)};
                g.edges[j] = {min(v, y), max(v, y)};

                Graph cand(n, g.edges);
                if (!cand.is_connected()) {
                    mat[u][x] = mat[x][u] = 0;
                    mat[v][y] = mat[y][v] = 0;
                    mat[u][v] = mat[v][u] = 1;
                    mat[x][y] = mat[y][x] = 1;
                    g.edges[i] = {min(u, v), max(u, v)};
                    g.edges[j] = {min(x, y), max(x, y)};
                    continue;
                }
                total_graphs++;
                auto [nmd, necg, nalpha] = eval(cand);
                int nscore = nmd * 10000 + necg - nalpha * 3000;

                if (nmd > best_md_n) best_md_n = nmd;
                if (necg > max_e_cg_n) max_e_cg_n = necg;
                if (nalpha > 0) {
                    double r = (double)m / nalpha;
                    if (r > best_ratio_n) best_ratio_n = r;
                    if (r > global_max_ratio) {
                        global_max_ratio = r;
                        best_tag = "SA_n" + to_string(n) + " (m=" + to_string(m) + ", alpha=" + to_string(nalpha) + ")";
                    }
                }
                if (nmd > K) {
                    int md_check = nmd;
                    int res = test_20_colorable(cand, "SA_n" + to_string(n) + "_t" + to_string(tr) + "_s" + to_string(step), rng, md_check);
                    if (res != 1) non20++;
                }

                if (nscore >= cur_score || (rng() % 100) < 5) {
                    cur_score = nscore;
                    cur_md = nmd;
                    cur_ecg = necg;
                    cur_alpha = nalpha;
                } else {
                    mat[u][x] = mat[x][u] = 0;
                    mat[v][y] = mat[y][v] = 0;
                    mat[u][v] = mat[v][u] = 1;
                    mat[x][y] = mat[y][x] = 1;
                    g.edges[i] = {min(u, v), max(u, v)};
                    g.edges[j] = {min(x, y), max(x, y)};
                }
            }
        }
        global_max_md = max(global_max_md, best_md_n);
        cout << "  SA n=" << setw(2) << n << " (m=" << setw(2) << 2 * n << "): max_dsatur=" << setw(2) << best_md_n
             << ", max_|E(L^2)|=" << setw(4) << max_e_cg_n
             << ", max(m/alpha)=" << fixed << setprecision(2) << best_ratio_n << "\n" << flush;
    }
    cout << "[Scope D SA Total] evaluated=" << total_graphs
         << ", global_max_dsatur=" << global_max_md
         << ", global_max(m/alpha)=" << fixed << setprecision(3) << global_max_ratio << " [" << best_tag << "]"
         << ", non20=" << non20 << "\n" << flush;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937_64 rng(20261128ULL);

    cout << "=== Erdős Problem #149 (Delta = 4, k = 20) Counterexample Search ===\n" << flush;

    // Sanity check: C5 blowup has chi'_s = 20, omega = 20
    {
        Graph c5b = make_c5_blowup();
        ConflictGraph cg = ConflictGraph::from_graph(c5b);
        int md = 0;
        int res = test_20_colorable(c5b, "C5_blowup", rng, md);
        int alpha = exact_max_ind_matching(cg);
        cout << "[Sanity] C5 blowup (n=10, m=20): omega=" << find_large_clique(cg).size()
             << ", alpha_ind=" << alpha << ", 20-colorable=" << res << "\n" << flush;
    }

    // Scope A: Exhaustive all 4-regular simple graphs for n = 5..10
    {
        ExhaustiveGen gen;
        for (int n = 5; n <= 10; ++n) {
            gen.run(n);
        }
    }

    // Scope B: ALL 4-regular circulant graphs C_n(a, b) for n = 5..80
    run_circulants(80, rng);

    // Scope C: Structured families (Line graphs of Generalized Petersen, PG(2,3) cage, high-girth 4-regular)
    {
        long long tested = 0, non20 = 0;
        int max_md = 0;
        // PG(2,3) (4,6)-cage
        {
            Graph pg = make_pg23_cage();
            int md = 0;
            int res = test_20_colorable(pg, "PG23_cage_n26", rng, md);
            max_md = max(max_md, md);
            tested++;
            if (res != 1) non20++;
            cout << "  PG(2,3) cage (n=26, m=52, girth=" << pg.girth() << "): min_dsatur=" << md << ", 20-col=" << res << "\n";
        }
        // Line graphs of Generalized Petersen GP(n, k) (4-regular, 3n vertices, 6n edges)
        for (int n = 5; n <= 25; ++n) {
            for (int k = 1; 2 * k < n; ++k) {
                Graph gp = generalized_petersen(n, k);
                Graph lg = line_graph(gp);
                if (lg.max_deg() != 4 || (int)lg.edges.size() > MAXM) continue;
                int md = 0;
                int res = test_20_colorable(lg, "L(GP(" + to_string(n) + "," + to_string(k) + "))", rng, md);
                max_md = max(max_md, md);
                tested++;
                if (res != 1) non20++;
            }
        }
        // High-girth (girth >= 5 and girth >= 6) 4-regular graphs
        int g5_cnt = 0, g6_cnt = 0;
        for (int n : {19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 35, 40}) {
            for (int t = 0; t < 20; ++t) {
                Graph hg = search_high_girth_4reg(n, (n >= 26 && t < 10) ? 6 : 5, rng);
                if (hg.n == 0 || !hg.is_connected()) continue;
                int gval = hg.girth();
                if (gval >= 5) g5_cnt++;
                if (gval >= 6) g6_cnt++;
                int md = 0;
                int res = test_20_colorable(hg, "HighGirth_n" + to_string(n) + "_g" + to_string(gval) + "_" + to_string(t), rng, md);
                max_md = max(max_md, md);
                tested++;
                if (res != 1) non20++;
            }
        }
        cout << "[Scope C Structured] tested=" << tested << " (girth>=5: " << g5_cnt << ", girth>=6: " << g6_cnt
             << "), max_min_dsatur=" << max_md << ", non20=" << non20 << "\n" << flush;
    }

    // Scope D: Simulated Annealing / 2-switch local search
    run_local_search({11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 35, 40}, 8, 400, rng);

    auto t1 = chrono::steady_clock::now();
    double secs = chrono::duration<double>(t1 - t0).count();
    cout << "=== Completed in " << fixed << setprecision(2) << secs << "s ===\n";
    return 0;
}
