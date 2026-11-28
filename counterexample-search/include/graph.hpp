#pragma once

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <queue>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace erdos149 {

static constexpr int MAX_SMALL_N = 32;

// Compact bitset graph representation for fast exhaustive search (n <= 32).
struct SmallGraph {
    int n = 0;
    uint32_t adj[MAX_SMALL_N] = {};
    uint8_t deg[MAX_SMALL_N] = {};

    SmallGraph() = default;
    explicit SmallGraph(int n_) : n(n_) {
        std::memset(adj, 0, sizeof(adj));
        std::memset(deg, 0, sizeof(deg));
    }

    inline bool has_edge(int u, int v) const {
        return (adj[u] >> v) & 1u;
    }

    inline void add_edge(int u, int v) {
        adj[u] |= (1u << v);
        adj[v] |= (1u << u);
        deg[u]++;
        deg[v]++;
    }

    inline void remove_edge(int u, int v) {
        adj[u] &= ~(1u << v);
        adj[v] &= ~(1u << u);
        deg[u]--;
        deg[v]--;
    }

    int num_edges() const {
        int s = 0;
        for (int i = 0; i < n; ++i) s += deg[i];
        return s / 2;
    }

    bool is_connected() const {
        if (n <= 1) return true;
        uint32_t vis = 1u;
        uint32_t frontier = 1u;
        while (frontier) {
            uint32_t next = 0;
            uint32_t f = frontier;
            while (f) {
                int u = __builtin_ctz(f);
                f &= f - 1;
                next |= adj[u];
            }
            frontier = next & ~vis;
            vis |= frontier;
        }
        return __builtin_popcount(vis) == n;
    }

    std::vector<std::pair<int, int>> edge_list() const {
        std::vector<std::pair<int, int>> es;
        es.reserve(2 * n);
        for (int u = 0; u < n; ++u) {
            uint32_t nb = adj[u] >> (u + 1);
            int v = u + 1;
            while (nb) {
                int tz = __builtin_ctz(nb);
                v += tz;
                es.emplace_back(u, v);
                nb >>= (tz + 1);
                v++;
            }
        }
        return es;
    }

    std::string to_edge_string() const {
        std::ostringstream oss;
        auto es = edge_list();
        oss << "n=" << n << " m=" << es.size() << " edges=[";
        for (size_t i = 0; i < es.size(); ++i) {
            if (i) oss << ",";
            oss << "(" << es[i].first << "," << es[i].second << ")";
        }
        oss << "]";
        return oss.str();
    }
};

// General simple graph representation for directed search and exact SAT certification (arbitrary n).
struct Graph {
    int n = 0;
    std::vector<std::vector<int>> adj;
    std::vector<std::pair<int, int>> edges;

    Graph() = default;
    explicit Graph(int n_) : n(n_), adj(n_) {}

    void rebuild_adj() {
        adj.assign(n, {});
        for (auto [u, v] : edges) {
            adj[u].push_back(v);
            adj[v].push_back(u);
        }
        for (int u = 0; u < n; ++u) std::sort(adj[u].begin(), adj[u].end());
    }

    void rebuild_edges() {
        edges.clear();
        for (int u = 0; u < n; ++u) {
            for (int v : adj[u]) {
                if (u < v) edges.emplace_back(u, v);
            }
        }
    }

    bool has_edge(int u, int v) const {
        for (int w : adj[u]) if (w == v) return true;
        return false;
    }

    void add_edge(int u, int v) {
        if (u > v) std::swap(u, v);
        adj[u].push_back(v);
        adj[v].push_back(u);
        edges.emplace_back(u, v);
    }

    int max_degree() const {
        int d = 0;
        for (int u = 0; u < n; ++u) d = std::max(d, (int)adj[u].size());
        return d;
    }

    int min_degree() const {
        if (n == 0) return 0;
        int d = n;
        for (int u = 0; u < n; ++u) d = std::min(d, (int)adj[u].size());
        return d;
    }

    bool is_simple() const {
        for (int u = 0; u < n; ++u) {
            std::vector<int> nb = adj[u];
            std::sort(nb.begin(), nb.end());
            for (size_t i = 0; i < nb.size(); ++i) {
                if (nb[i] == u || nb[i] < 0 || nb[i] >= n) return false;
                if (i > 0 && nb[i] == nb[i - 1]) return false;
            }
        }
        return true;
    }

    bool is_connected() const {
        if (n <= 1) return true;
        std::vector<uint8_t> vis(n, 0);
        std::queue<int> q;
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

    int girth() const {
        int best = n + 1;
        std::vector<int> dist(n), par(n);
        for (int s = 0; s < n; ++s) {
            std::fill(dist.begin(), dist.end(), -1);
            std::fill(par.begin(), par.end(), -1);
            std::queue<int> q;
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
                        best = std::min(best, dist[u] + dist[v] + 1);
                    }
                }
            }
        }
        return best > n ? 0 : best;
    }

    SmallGraph to_small() const {
        assert(n <= MAX_SMALL_N);
        SmallGraph sg(n);
        for (auto [u, v] : edges) sg.add_edge(u, v);
        return sg;
    }

    static Graph from_small(const SmallGraph& sg) {
        Graph g(sg.n);
        g.edges = sg.edge_list();
        g.rebuild_adj();
        return g;
    }

    std::string serialize() const {
        std::ostringstream oss;
        oss << n << " " << edges.size();
        for (auto [u, v] : edges) oss << " " << u << " " << v;
        return oss.str();
    }

    static Graph deserialize(const std::string& line) {
        std::istringstream iss(line);
        int n_, m_;
        iss >> n_ >> m_;
        Graph g(n_);
        for (int i = 0; i < m_; ++i) {
            int u, v;
            iss >> u >> v;
            g.add_edge(u, v);
        }
        for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
        return g;
    }
};

// Square of the line graph L(G)^2: vertices are edges of G; two distinct edges are adjacent iff
// they share an endpoint or have adjacent endpoints in G.
struct ConflictGraph {
    int m = 0;
    std::vector<std::vector<int>> nbrs;

    static ConflictGraph build(const Graph& g) {
        ConflictGraph cg;
        cg.m = (int)g.edges.size();
        cg.nbrs.assign(cg.m, {});
        std::vector<std::vector<uint8_t>> mat(g.n, std::vector<uint8_t>(g.n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
        for (int i = 0; i < cg.m; ++i) {
            auto [u1, v1] = g.edges[i];
            for (int j = i + 1; j < cg.m; ++j) {
                auto [u2, v2] = g.edges[j];
                if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2 ||
                    mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]) {
                    cg.nbrs[i].push_back(j);
                    cg.nbrs[j].push_back(i);
                }
            }
        }
        return cg;
    }

    int num_edges() const {
        int s = 0;
        for (const auto& nb : nbrs) s += (int)nb.size();
        return s / 2;
    }
};

// Independent edge-by-edge verifier of a strong k-edge-coloring directly against G.
inline bool verify_strong_coloring(const Graph& g, const std::vector<int>& col, int k) {
    if (!g.is_simple()) return false;
    if ((int)col.size() != (int)g.edges.size()) return false;
    for (int c : col) {
        if (c < 0 || c >= k) return false;
    }
    std::vector<std::vector<uint8_t>> mat(g.n, std::vector<uint8_t>(g.n, 0));
    for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
    int m = (int)g.edges.size();
    for (int i = 0; i < m; ++i) {
        auto [u1, v1] = g.edges[i];
        for (int j = i + 1; j < m; ++j) {
            auto [u2, v2] = g.edges[j];
            bool conflict = (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2 ||
                             mat[u1][u2] || mat[u1][v2] || mat[v1][u2] || mat[v1][v2]);
            if (conflict && col[i] == col[j]) return false;
        }
    }
    return true;
}

}  // namespace erdos149
