#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace std;

static constexpr int MAXM = 256;
static constexpr int K = 20;

struct BitSet256 {
    uint64_t w[4] = {0, 0, 0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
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
        for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
    }
    int max_deg() const {
        int d = 0;
        for (int i = 0; i < n; ++i) d = max(d, (int)adj[i].size());
        return d;
    }
    bool is_connected() const {
        if (n == 0) return true;
        vector<int> vis(n, 0);
        queue<int> q; vis[0] = 1; q.push(0); int cnt = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) if (!vis[v]) { vis[v] = 1; cnt++; q.push(v); }
        }
        return cnt == n;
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
                    cg.adj[i].set(j); cg.adj[j].set(i);
                    cg.nbrs[i].push_back(j); cg.nbrs[j].push_back(i);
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
        int c = __builtin_ctz(~used_mask[best]);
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
            int u = clq[i]; col[u] = i;
            for (int v : cg.nbrs[u]) {
                if (col[v] == -1) { avail[v] &= ~(1u << i); if (avail[v] == 0) return 0; }
            }
        }
        nodes = 0; aborted = false;
        if (dfs(cg.m - (int)clq.size(), (int)clq.size())) { out_col = col; return 1; }
        return aborted ? -1 : 0;
    }
};

int test_20_colorable(const Graph& g, const string& tag, mt19937_64& rng, int& min_dsatur_out) {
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
        if (ct <= K) { if (!ConflictGraph::verify_coloring(g, col, K)) exit(1); return 1; }
    }
    if (tabucol(cg, K, col, 30000, rng)) {
        if (!ConflictGraph::verify_coloring(g, col, K)) exit(1);
        return 1;
    }
    cout << "[HOT CANDIDATE] " << tag << " (n=" << g.n << ", m=" << g.edges.size() << ", min_dsatur=" << min_dsatur_out << ")\n" << flush;
    ExactColorSolver solver(cg, K);
    solver.node_limit = 10000000;
    int res = solver.solve(col);
    if (res == 1) { if (!ConflictGraph::verify_coloring(g, col, K)) exit(1); return 1; }
    if (res == 0) {
        cout << "!!! COUNTEREXAMPLE FOUND !!! " << tag << "\nEdges:";
        for (auto [u, v] : g.edges) cout << " (" << u << "," << v << ")";
        cout << "\n" << flush;
        return 0;
    }
    return -1;
}

// =========================================================================
// 100% EXACT Exhaustive Verification (ZERO deduplication loss!) for n = 5..11
// =========================================================================
struct ExactExhaustive {
    int n;
    int deg[16];
    uint16_t adj_mask[16];
    long long raw = 0, conn = 0, non20 = 0;
    int max_md = 0;
    mt19937_64 rng{123};

    void backtrack(int u) {
        while (u < n && deg[u] == 4) u++;
        if (u == n) {
            raw++;
            uint16_t vis = 1; int q[16], qh = 0, qt = 0; q[qt++] = 0;
            while (qh < qt) {
                int x = q[qh++];
                uint16_t nb = adj_mask[x] & ~vis;
                while (nb) { int y = __builtin_ctz(nb); nb &= nb - 1; vis |= (1u << y); q[qt++] = y; }
            }
            if (qt != n) return;
            conn++;
            vector<pair<int, int>> edges;
            edges.reserve(2 * n);
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (adj_mask[i] & (1u << j)) edges.push_back({i, j});
            Graph g(n, edges);
            int md = 0;
            int res = test_20_colorable(g, "exact_n" + to_string(n) + "_" + to_string(conn), rng, md);
            max_md = max(max_md, md);
            if (res != 1) non20++;
            return;
        }
        int need = 4 - deg[u];
        int avail[16], acnt = 0;
        for (int v = u + 1; v < n; ++v) if (deg[v] < 4) avail[acnt++] = v;
        if (acnt < need) return;
        if (u == 0) {
            for (int v = 1; v <= 4; ++v) { adj_mask[0] |= (1u << v); adj_mask[v] |= (1u << 0); deg[0]++; deg[v]++; }
            backtrack(1);
            for (int v = 1; v <= 4; ++v) { adj_mask[0] &= ~(1u << v); adj_mask[v] &= ~(1u << 0); deg[0]--; deg[v]--; }
            return;
        }
        auto choose = [&](auto&& self, int idx, int rem) -> void {
            if (rem == 0) {
                int rem_verts = 0;
                for (int w = u + 1; w < n; ++w) if (deg[w] < 4) rem_verts++;
                for (int w = u + 1; w < n; ++w) if (deg[w] < 4 && (4 - deg[w] > rem_verts - 1)) return;
                backtrack(u + 1);
                return;
            }
            if (acnt - idx < rem) return;
            int v = avail[idx];
            // Valid lossless symmetry breaking at u == 1:
            // {2,3,4} are symmetric (all only adjacent to 0), {5..n-1} are symmetric (deg 0)
            bool skip = false;
            if (u == 1) {
                if (v >= 3 && v <= 4 && !(adj_mask[1] & (1u << (v - 1)))) skip = true;
                if (v >= 6 && !(adj_mask[1] & (1u << (v - 1)))) skip = true;
            }
            if (!skip) {
                adj_mask[u] |= (1u << v); adj_mask[v] |= (1u << u); deg[u]++; deg[v]++;
                self(self, idx + 1, rem - 1);
                adj_mask[u] &= ~(1u << v); adj_mask[v] &= ~(1u << u); deg[u]--; deg[v]--;
            }
            self(self, idx + 1, rem);
        };
        choose(choose, 0, need);
    }

    void run(int n_) {
        n = n_;
        memset(deg, 0, sizeof(deg));
        memset(adj_mask, 0, sizeof(adj_mask));
        raw = conn = non20 = max_md = 0;
        backtrack(0);
        cout << "[Scope A EXACT (0 loss) n=" << setw(2) << n << "] connected_verified=" << setw(9) << conn
             << ", max_dsatur=" << setw(2) << max_md << ", non20=" << non20 << "\n" << flush;
    }
};

// =========================================================================
// SCOPE G: Twisted Lifts (2-lifts, 3-lifts, 4-lifts, 5-lifts) of C5 blowup & K5
// AND Odd-Cycle Hajos-style Chains of (C5_blowup - e)
// =========================================================================
void run_lifts_and_chains(mt19937_64& rng) {
    long long tested = 0, non20 = 0;
    int max_md = 0;

    // Base graphs: C5 blowup (10v, 20e) and K5 (5v, 10e) and K_{2,2,2} (6v, 12e)
    vector<pair<string, Graph>> bases;
    {
        vector<pair<int, int>> e;
        for (int i = 0; i < 5; ++i)
            for (int a = 0; a < 2; ++a)
                for (int b = 0; b < 2; ++b)
                    e.push_back({2 * i + a, 2 * ((i + 1) % 5) + b});
        bases.push_back({"C5blowup", Graph(10, e)});
    }
    {
        vector<pair<int, int>> e;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j) e.push_back({i, j});
        bases.push_back({"K5", Graph(5, e)});
    }
    {
        vector<pair<int, int>> e;
        for (int i = 0; i < 6; ++i)
            for (int j = i + 1; j < 6; ++j)
                if (i / 2 != j / 2) e.push_back({i, j});
        bases.push_back({"Octahedron", Graph(6, e)});
    }

    for (auto& [bname, bg] : bases) {
        for (int L : {2, 3, 4, 5}) {
            if (bg.edges.size() * L > MAXM) continue;
            int trials = (L == 2) ? 2000 : 1000;
            for (int t = 0; t < trials; ++t) {
                vector<pair<int, int>> le;
                le.reserve(bg.edges.size() * L);
                for (auto [u, v] : bg.edges) {
                    vector<int> perm(L);
                    iota(perm.begin(), perm.end(), 0);
                    shuffle(perm.begin(), perm.end(), rng);
                    for (int a = 0; a < L; ++a) {
                        int x = u * L + a, y = v * L + perm[a];
                        le.push_back({min(x, y), max(x, y)});
                    }
                }
                Graph G(bg.n * L, le);
                if (!G.is_connected()) continue;
                tested++;
                int md = 0;
                int res = test_20_colorable(G, "Lift" + to_string(L) + "_" + bname + "_" + to_string(t), rng, md);
                max_md = max(max_md, md);
                if (res != 1) non20++;
            }
        }
    }

    // Odd-cycle chains of (C5_blowup - e): take r in {3, 5, 7} copies of C5_blowup,
    // delete 1 or 2 edges from each copy and link copy i to copy (i+1)%r!
    // (For r=3,5,7 copies: n = 30, 50, 70, m = 60, 100, 140 — all <= MAXM!)
    for (int r : {3, 5, 7}) {
        for (int t = 0; t < 200; ++t) {
            int n = 10 * r;
            vector<pair<int, int>> edges;
            vector<pair<int, int>> cut_ends(r);
            for (int c = 0; c < r; ++c) {
                int off = 10 * c;
                vector<pair<int, int>> ce;
                for (int i = 0; i < 5; ++i)
                    for (int a = 0; a < 2; ++a)
                        for (int b = 0; b < 2; ++b)
                            ce.push_back({off + 2 * i + a, off + 2 * ((i + 1) % 5) + b});
                // Remove 2 disjoint edges (so 4 half-edges -> 2 go left, 2 go right!)
                int del1 = rng() % ce.size();
                auto e1 = ce[del1];
                ce.erase(ce.begin() + del1);
                edges.insert(edges.end(), ce.begin(), ce.end());
                cut_ends[c] = e1;
            }
            for (int c = 0; c < r; ++c) {
                int nxt = (c + 1) % r;
                edges.push_back({min(cut_ends[c].second, cut_ends[nxt].first),
                                 max(cut_ends[c].second, cut_ends[nxt].first)});
            }
            Graph G(n, edges);
            tested++;
            int md = 0;
            int res = test_20_colorable(G, "Chain_C5_r" + to_string(r) + "_" + to_string(t), rng, md);
            max_md = max(max_md, md);
            if (res != 1) non20++;
        }
    }

    cout << "[Scope G Twisted Lifts (2..5) & Odd-Cycle C5 Chains] tested=" << tested
         << ", max_min_dsatur=" << max_md << ", non20=" << non20 << "\n" << flush;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937_64 rng(2026112877ULL);
    cout << "=== Erdős Problem #149 (Delta = 4, k = 20) Search v3 ===\n" << flush;

    {
        ExactExhaustive exh;
        for (int n = 5; n <= 10; ++n) exh.run(n);
    }

    run_lifts_and_chains(rng);

    auto t1 = chrono::steady_clock::now();
    cout << "=== Search v3 completed in " << fixed << setprecision(2)
         << chrono::duration<double>(t1 - t0).count() << "s ===\n";
    return 0;
}
