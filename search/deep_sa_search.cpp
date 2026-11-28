#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;

// Deep TabuCol-guided Simulated Annealing targeting chi(L(G)^2) >= 20 on 4-regular graphs
// (specifically checking whether ANY 4-regular graph other than C5 blowup even reaches chi = 20 or 21!)
static constexpr int K_TARGET = 20;

struct Graph {
    int n;
    vector<pair<int, int>> edges;
    bool is_connected() const {
        vector<vector<int>> adj(n);
        for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
        vector<int> vis(n, 0);
        queue<int> q; vis[0] = 1; q.push(0); int cnt = 1;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : adj[u]) if (!vis[v]) { vis[v] = 1; cnt++; q.push(v); }
        }
        return cnt == n;
    }
    int girth() const {
        vector<vector<int>> adj(n);
        for (auto [u, v] : edges) { adj[u].push_back(v); adj[v].push_back(u); }
        int best = 1e9;
        vector<int> dist(n), par(n);
        for (int s = 0; s < n; ++s) {
            fill(dist.begin(), dist.end(), -1);
            fill(par.begin(), par.end(), -1);
            queue<int> q; dist[s] = 0; q.push(s);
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

struct CG {
    int m;
    vector<vector<int>> nbrs;
    static CG build(const Graph& g) {
        CG cg; cg.m = (int)g.edges.size(); cg.nbrs.assign(cg.m, {});
        vector<vector<uint8_t>> mat(g.n, vector<uint8_t>(g.n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
        for (int i = 0; i < cg.m; ++i) {
            auto [u1, v1] = g.edges[i];
            for (int j = i + 1; j < cg.m; ++j) {
                auto [u2, v2] = g.edges[j];
                if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2 ||
                    mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]) {
                    cg.nbrs[i].push_back(j); cg.nbrs[j].push_back(i);
                }
            }
        }
        return cg;
    }
};

int dsatur(const CG& cg) {
    int m = cg.m;
    vector<int> col(m, -1), sat(m, 0), deg(m, 0);
    vector<uint32_t> used(m, 0);
    for (int i = 0; i < m; ++i) deg[i] = (int)cg.nbrs[i].size();
    int mc = 0;
    for (int s = 0; s < m; ++s) {
        int best = -1, bs = -1, bd = -1;
        for (int i = 0; i < m; ++i) {
            if (col[i] != -1) continue;
            if (sat[i] > bs || (sat[i] == bs && deg[i] > bd)) { best = i; bs = sat[i]; bd = deg[i]; }
        }
        int c = __builtin_ctz(~used[best]);
        col[best] = c; mc = max(mc, c + 1);
        for (int v : cg.nbrs[best]) if (col[v] == -1 && !(used[v] & (1u << c))) { used[v] |= (1u << c); sat[v]++; }
    }
    return mc;
}

// Returns minimum conflicts reached by TabuCol(k) within max_iter
int tabucol_min_conf(const CG& cg, int k, int max_iter, mt19937_64& rng) {
    int m = cg.m;
    vector<int> col(m);
    for (int i = 0; i < m; ++i) col[i] = rng() % k;
    vector<vector<int>> ac(m, vector<int>(k, 0));
    int conf = 0;
    for (int u = 0; u < m; ++u)
        for (int v : cg.nbrs[u]) { ac[u][col[v]]++; if (u < v && col[u] == col[v]) conf++; }
    if (conf == 0) return 0;
    vector<vector<int>> tabu(m, vector<int>(k, 0));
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
                if (d < bd) { bd = d; bu = u; bc = c; ties = 1; }
                else if (d == bd && (int)(rng() % (++ties)) == 0) { bu = u; bc = c; }
            }
        }
        if (bu == -1) break;
        int oc = col[bu]; col[bu] = bc; conf += bd;
        for (int v : cg.nbrs[bu]) { ac[v][oc]--; ac[v][bc]++; }
        tabu[bu][oc] = iter + 5 + (int)(conf * 0.6) + (int)(rng() % 8);
        if (conf < best_conf) best_conf = conf;
        if (conf == 0) return 0;
    }
    return best_conf;
}

Graph random_4reg(int n, mt19937_64& rng) {
    vector<int> stubs(4 * n);
    for (int i = 0; i < n; ++i) for (int k = 0; k < 4; ++k) stubs[4 * i + k] = i;
    while (true) {
        shuffle(stubs.begin(), stubs.end(), rng);
        vector<vector<uint8_t>> mat(n, vector<uint8_t>(n, 0));
        vector<pair<int, int>> edges;
        bool ok = true;
        for (int i = 0; i < 4 * n; i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || mat[u][v]) { ok = false; break; }
            mat[u][v] = mat[v][u] = 1;
            edges.push_back({min(u, v), max(u, v)});
        }
        if (!ok) continue;
        Graph g{n, edges};
        if (g.is_connected()) return g;
    }
}

int main() {
    auto t0 = chrono::steady_clock::now();
    mt19937_64 rng(2026112842ULL);
    cout << "=== Deep TabuCol-Guided SA for Hard 4-Regular Graphs (k=17..20) ===\n" << flush;
    long long total_eval = 0, non20 = 0, non19 = 0;

    for (int n : {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 30, 31}) {
        int best_ds = 0, best_k_need = 0;
        Graph best_g;
        int m = 2 * n;
        for (int tr = 0; tr < 12; ++tr) {
            Graph g = random_4reg(n, rng);
            vector<vector<uint8_t>> mat(n, vector<uint8_t>(n, 0));
            for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
            CG cg = CG::build(g);
            int cur_ds = dsatur(cg);
            int cur_e = 0; for (auto& v : cg.nbrs) cur_e += (int)v.size(); cur_e /= 2;
            int cur_sc = cur_ds * 1000 + cur_e;
            total_eval++;

            for (int step = 0; step < 600; ++step) {
                int i = rng() % m, j = rng() % m;
                if (i == j) continue;
                auto [u, v] = g.edges[i];
                auto [x, y] = g.edges[j];
                if (u == x || u == y || v == x || v == y) continue;
                if (rng() & 1) swap(x, y);
                if (mat[u][x] || mat[v][y]) continue;
                mat[u][v] = mat[v][u] = 0; mat[x][y] = mat[y][x] = 0;
                mat[u][x] = mat[x][u] = 1; mat[v][y] = mat[y][v] = 1;
                g.edges[i] = {min(u, x), max(u, x)};
                g.edges[j] = {min(v, y), max(v, y)};
                if (!g.is_connected()) {
                    mat[u][x] = mat[x][u] = 0; mat[v][y] = mat[y][v] = 0;
                    mat[u][v] = mat[v][u] = 1; mat[x][y] = mat[y][x] = 1;
                    g.edges[i] = {min(u, v), max(u, v)}; g.edges[j] = {min(x, y), max(x, y)};
                    continue;
                }
                CG ncg = CG::build(g);
                total_eval++;
                int nds = dsatur(ncg);
                int ne = 0; for (auto& nb : ncg.nbrs) ne += (int)nb.size(); ne /= 2;
                int nsc = nds * 1000 + ne;

                if (nds > best_ds) { best_ds = nds; best_g = g; }
                if (nds >= 19) {
                    int c19 = tabucol_min_conf(ncg, 19, 10000, rng);
                    if (c19 > 0) {
                        non19++;
                        int c20 = tabucol_min_conf(ncg, 20, 50000, rng);
                        if (c20 > 0) {
                            non20++;
                            cout << "!!! HARD CANDIDATE n=" << n << " (girth=" << g.girth() << ") c20=" << c20 << "\n";
                        } else {
                            best_k_need = max(best_k_need, 20);
                        }
                    } else {
                        best_k_need = max(best_k_need, 19);
                    }
                }
                if (nsc >= cur_sc || (rng() % 100) < 4) {
                    cur_sc = nsc;
                } else {
                    mat[u][x] = mat[x][u] = 0; mat[v][y] = mat[y][v] = 0;
                    mat[u][v] = mat[v][u] = 1; mat[x][y] = mat[y][x] = 1;
                    g.edges[i] = {min(u, v), max(u, v)}; g.edges[j] = {min(x, y), max(x, y)};
                }
            }
        }
        // Check hardest graph found at this n for chi <= 16, 17, 18, 19, 20
        int min_k_found = best_ds;
        if (best_g.n > 0) {
            CG cg = CG::build(best_g);
            for (int k = best_ds - 1; k >= 12; --k) {
                if (tabucol_min_conf(cg, k, 5000, rng) == 0) min_k_found = k;
                else break;
            }
        }
        cout << "  n=" << setw(2) << n << " (m=" << setw(2) << m << "): max_dsatur=" << setw(2) << best_ds
             << ", best_graph_tabucol_upper=" << setw(2) << min_k_found
             << " (girth=" << (best_g.n ? best_g.girth() : 0) << ")\n" << flush;
    }
    auto t1 = chrono::steady_clock::now();
    cout << "=== Total evaluated=" << total_eval << ", non19_tabu=" << non19 << ", non20_tabu=" << non20
         << " in " << fixed << setprecision(2) << chrono::duration<double>(t1 - t0).count() << "s ===\n";
    return 0;
}
