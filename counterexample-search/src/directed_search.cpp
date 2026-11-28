#include "../include/coloring.hpp"
#include "../include/constraints.hpp"
#include "../include/graph.hpp"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using namespace erdos149;

struct CandidateRecord {
    std::string source;
    int n = 0;
    int m = 0;
    int n3 = 0;
    int girth = 0;
    int conflict_edges = 0;
    int dsatur = 0;
    int tabu20_conf = 0;
    int tabu19_conf = 0;
    int omega_L2 = 0;
    int alpha_ind = 0;
    bool alpha_exact = false;
    int proven_lb = 0;
    bool satisfies_all_constraints = false;
    Graph graph;
};

struct SearchSummary {
    std::atomic<uint64_t> total_evaluated{0};
    std::atomic<uint64_t> constrained_evaluated{0};
    std::atomic<uint64_t> dsatur_ge19{0};
    std::atomic<uint64_t> dsatur_gt20{0};
    std::atomic<uint64_t> tabu19_failed{0};
    std::atomic<uint64_t> tabu20_failed{0};
    std::mutex mtx;
    int best_dsatur = 0;
    int best_proven_lb = 0;
    int best_con_dsatur = 0;
    int best_con_proven_lb = 0;
    std::vector<CandidateRecord> top_candidates;      // escalated to Phase 4 SAT certification
    std::vector<CandidateRecord> top_constrained;     // hardest candidates satisfying ALL Lean constraints
};

// Build random simple connected graph with target degree sequence (n - n3 vertices of deg 4, n3 of deg 3).
static Graph random_graph_degseq(int n, int n3, std::mt19937_64& rng) {
    std::vector<int> stubs;
    stubs.reserve(4 * n - n3);
    for (int i = 0; i < n; ++i) {
        int d = (i < n3) ? 3 : 4;
        for (int k = 0; k < d; ++k) stubs.push_back(i);
    }
    while (true) {
        std::shuffle(stubs.begin(), stubs.end(), rng);
        std::vector<std::vector<uint8_t>> mat(n, std::vector<uint8_t>(n, 0));
        Graph g(n);
        bool ok = true;
        for (size_t i = 0; i < stubs.size(); i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || mat[u][v]) { ok = false; break; }
            mat[u][v] = mat[v][u] = 1;
            g.add_edge(u, v);
        }
        if (!ok) continue;
        for (int u = 0; u < n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
        if (g.is_connected()) return g;
    }
}

// Fast adjacency matrix helper for 2-switch & 3-switch mutations
static bool try_2switch(Graph& g, std::vector<std::vector<uint8_t>>& mat, std::mt19937_64& rng,
                        bool enforce_constraints) {
    int m = (int)g.edges.size();
    if (m < 2) return false;
    int i = (int)(rng() % m), j = (int)(rng() % m);
    if (i == j) return false;
    auto [u, v] = g.edges[i];
    auto [x, y] = g.edges[j];
    if (u == x || u == y || v == x || v == y) return false;
    if (rng() & 1) std::swap(x, y);
    if (mat[u][x] || mat[v][y]) return false;

    // Apply swap
    mat[u][v] = mat[v][u] = 0;
    mat[x][y] = mat[y][x] = 0;
    mat[u][x] = mat[x][u] = 1;
    mat[v][y] = mat[y][v] = 1;
    g.edges[i] = {std::min(u, x), std::max(u, x)};
    g.edges[j] = {std::min(v, y), std::max(v, y)};
    g.rebuild_adj();

    bool ok = g.is_connected();
    if (ok && enforce_constraints) {
        ConstraintReport cr = check_all_constraints(g);
        ok = cr.diamond_free && cr.k23_free && cr.deg3_valid && cr.essentially_5_ec;
    }
    if (!ok) {
        mat[u][x] = mat[x][u] = 0;
        mat[v][y] = mat[y][v] = 0;
        mat[u][v] = mat[v][u] = 1;
        mat[x][y] = mat[y][x] = 1;
        g.edges[i] = {std::min(u, v), std::max(u, v)};
        g.edges[j] = {std::min(x, y), std::max(x, y)};
        g.rebuild_adj();
        return false;
    }
    return true;
}

static bool try_3switch(Graph& g, std::vector<std::vector<uint8_t>>& mat, std::mt19937_64& rng,
                        bool enforce_constraints) {
    int m = (int)g.edges.size();
    if (m < 3) return false;
    int i = (int)(rng() % m), j = (int)(rng() % m), k = (int)(rng() % m);
    if (i == j || j == k || i == k) return false;
    auto [u1, v1] = g.edges[i];
    auto [u2, v2] = g.edges[j];
    auto [u3, v3] = g.edges[k];
    if (rng() & 1) std::swap(u1, v1);
    if (rng() & 1) std::swap(u2, v2);
    if (rng() & 1) std::swap(u3, v3);
    int vs[6] = {u1, v1, u2, v2, u3, v3};
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            if (vs[a] == vs[b]) return false;
    if (mat[u1][v2] || mat[u2][v3] || mat[u3][v1]) return false;

    mat[u1][v1] = mat[v1][u1] = 0;
    mat[u2][v2] = mat[v2][u2] = 0;
    mat[u3][v3] = mat[v3][u3] = 0;
    mat[u1][v2] = mat[v2][u1] = 1;
    mat[u2][v3] = mat[v3][u2] = 1;
    mat[u3][v1] = mat[v1][u3] = 1;
    auto old_i = g.edges[i], old_j = g.edges[j], old_k = g.edges[k];
    g.edges[i] = {std::min(u1, v2), std::max(u1, v2)};
    g.edges[j] = {std::min(u2, v3), std::max(u2, v3)};
    g.edges[k] = {std::min(u3, v1), std::max(u3, v1)};
    g.rebuild_adj();

    bool ok = g.is_connected();
    if (ok && enforce_constraints) {
        ConstraintReport cr = check_all_constraints(g);
        ok = cr.diamond_free && cr.k23_free && cr.deg3_valid && cr.essentially_5_ec;
    }
    if (!ok) {
        mat[u1][v2] = mat[v2][u1] = 0;
        mat[u2][v3] = mat[v3][u2] = 0;
        mat[u3][v1] = mat[v1][u3] = 0;
        mat[u1][v1] = mat[v1][u1] = 1;
        mat[u2][v2] = mat[v2][u2] = 1;
        mat[u3][v3] = mat[v3][u3] = 1;
        g.edges[i] = old_i;
        g.edges[j] = old_j;
        g.edges[k] = old_k;
        g.rebuild_adj();
        return false;
    }
    return true;
}

// Generate a random valid constrained graph via greedy repair of diamond/K23/deg3 violations
static bool random_constrained_graph(int n, int n3, std::mt19937_64& rng, Graph& out_g,
                                     int max_attempts = 200) {
    for (int att = 0; att < max_attempts; ++att) {
        Graph g = random_graph_degseq(n, n3, rng);
        ConstraintReport cr = check_all_constraints(g);
        if (cr.all_ok()) {
            out_g = std::move(g);
            return true;
        }
        // Try local 2-switches to reduce constraint violations
        std::vector<std::vector<uint8_t>> mat(n, std::vector<uint8_t>(n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
        auto count_viol = [&]() {
            int v = 0;
            for (int a = 0; a < n; ++a)
                for (int b = a + 1; b < n; ++b) {
                    int cn = 0;
                    for (int w : g.adj[a]) if (mat[b][w]) cn++;
                    if (mat[a][b] && cn >= 2) v += (cn - 1) * 3;
                    if (cn >= 3) v += (cn - 2) * 3;
                }
            if (n3 > 0 && !check_deg3_extension_exact(g)) v += 5;
            return v;
        };
        int cur_v = count_viol();
        for (int step = 0; step < 300 && cur_v > 0; ++step) {
            Graph bak = g;
            auto bmat = mat;
            if (!try_2switch(g, mat, rng, false)) continue;
            int nv = count_viol();
            if (nv <= cur_v) {
                cur_v = nv;
            } else {
                g = std::move(bak);
                mat = std::move(bmat);
            }
        }
        if (cur_v == 0 && check_all_constraints(g).all_ok()) {
            out_g = std::move(g);
            return true;
        }
    }
    return false;
}

// Evaluate a candidate graph: computes heuristic difficulty AND (on promising graphs) proven lower bounds.
static void evaluate_and_record(const Graph& g, const std::string& source,
                                SearchSummary& summary, std::mt19937_64& rng,
                                bool is_constrained, bool deep_check = false) {
    summary.total_evaluated.fetch_add(1, std::memory_order_relaxed);
    if (is_constrained) summary.constrained_evaluated.fetch_add(1, std::memory_order_relaxed);

    ConflictGraph cg = ConflictGraph::build(g);
    int ds = dsatur_color(cg);
    int ce = cg.num_edges();

    if (ds >= 19) summary.dsatur_ge19.fetch_add(1, std::memory_order_relaxed);
    if (ds > 20) summary.dsatur_gt20.fetch_add(1, std::memory_order_relaxed);

    bool interesting = deep_check || (ds >= 19);
    int t19 = 0, t20 = 0;
    if (ds >= 19 || deep_check) {
        t19 = tabucol_solve(cg, 19, deep_check ? 8000 : 4000, rng);
        if (t19 > 0) {
            summary.tabu19_failed.fetch_add(1, std::memory_order_relaxed);
            t20 = tabucol_solve(cg, 20, 30000, rng);
            if (t20 > 0) {
                summary.tabu20_failed.fetch_add(1, std::memory_order_relaxed);
                interesting = true;
            }
        }
    }

    if (interesting) {
        LowerBoundInfo lb = compute_lower_bounds(cg, (cg.m <= 64) ? 150000 : 30000);
        ConstraintReport cr = check_all_constraints(g);
        int n3 = 0;
        for (int u = 0; u < g.n; ++u) if (g.adj[u].size() == 3) n3++;

        CandidateRecord rec;
        rec.source = source;
        rec.n = g.n;
        rec.m = cg.m;
        rec.n3 = n3;
        rec.girth = g.girth();
        rec.conflict_edges = ce;
        rec.dsatur = ds;
        rec.tabu19_conf = t19;
        rec.tabu20_conf = t20;
        rec.omega_L2 = lb.omega_L2;
        rec.alpha_ind = lb.alpha_ind;
        rec.alpha_exact = lb.alpha_exact;
        rec.proven_lb = lb.proven_lower_bound;
        rec.satisfies_all_constraints = cr.all_ok();
        rec.graph = g;

        std::lock_guard<std::mutex> lk(summary.mtx);
        if (ds > summary.best_dsatur) summary.best_dsatur = ds;
        if (lb.proven_lower_bound > summary.best_proven_lb) summary.best_proven_lb = lb.proven_lower_bound;
        if (rec.satisfies_all_constraints) {
            if (ds > summary.best_con_dsatur) summary.best_con_dsatur = ds;
            if (lb.proven_lower_bound > summary.best_con_proven_lb) summary.best_con_proven_lb = lb.proven_lower_bound;
            if (t20 > 0 || summary.top_constrained.size() < 400) {
                summary.top_constrained.push_back(rec);
            }
        }
        // Keep all tabu20_conf > 0, and bounded top interesting graphs (avoid memory blowup)
        if (t20 > 0 || t19 > 0 || lb.proven_lower_bound >= 17 || ds >= 19 ||
            summary.top_candidates.size() < 200) {
            if (t20 > 0 || summary.top_candidates.size() < 400) {
                summary.top_candidates.push_back(std::move(rec));
            }
        }
    } else {
        std::lock_guard<std::mutex> lk(summary.mtx);
        if (ds > summary.best_dsatur) summary.best_dsatur = ds;
        if (is_constrained && ds > summary.best_con_dsatur) summary.best_con_dsatur = ds;
    }
}

// ============================================================================
// Engine 3: Structured Graph Families (Circulants, Bicirculants, Line Graphs of
// Cubic Graphs / Snarks, Twisted Lifts, 5-Cut / 6-Cut Odd-Cycle Amalgamations,
// High-Girth Cages & Quasi-Random Girth>=5 Graphs)
// ============================================================================

static Graph build_c5_blowup() {
    Graph g(10);
    for (int i = 0; i < 5; ++i) {
        int j = (i + 1) % 5;
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 2; ++b)
                g.add_edge(2 * i + a, 2 * j + b);
    }
    for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
    return g;
}

// Line graph of any 3-regular simple graph is a 4-regular simple graph!
static Graph line_graph_of(const Graph& cubic) {
    int m = (int)cubic.edges.size();
    Graph lg(m);
    for (int i = 0; i < m; ++i) {
        auto [u1, v1] = cubic.edges[i];
        for (int j = i + 1; j < m; ++j) {
            auto [u2, v2] = cubic.edges[j];
            if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) lg.add_edge(i, j);
        }
    }
    for (int u = 0; u < lg.n; ++u) std::sort(lg.adj[u].begin(), lg.adj[u].end());
    return lg;
}

// Generalized Petersen graph GP(n, k) (cubic on 2n vertices -> line graph is 4-regular on 3n vertices)
static Graph gen_petersen(int n, int k) {
    Graph g(2 * n);
    for (int i = 0; i < n; ++i) {
        g.add_edge(i, (i + 1) % n);
        g.add_edge(i, n + i);
        g.add_edge(n + i, n + (i + k) % n);
    }
    for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
    return g;
}

// Isaacs Flower Snark J_k (odd k >= 5; cubic on 4k vertices -> L(J_k) is 4-regular on 6k vertices)
static Graph flower_snark(int k) {
    Graph g(4 * k);
    auto a = [&](int i) { return 4 * ((i % k + k) % k); };
    auto b = [&](int i) { return 4 * ((i % k + k) % k) + 1; };
    auto c = [&](int i) { return 4 * ((i % k + k) % k) + 2; };
    auto d = [&](int i) { return 4 * ((i % k + k) % k) + 3; };
    for (int i = 0; i < k; ++i) {
        g.add_edge(a(i), b(i));
        g.add_edge(a(i), c(i));
        g.add_edge(a(i), d(i));
        g.add_edge(b(i), b(i + 1));
        if (i < k - 1) {
            g.add_edge(c(i), c(i + 1));
            g.add_edge(d(i), d(i + 1));
        } else {
            // Twist!
            g.add_edge(c(k - 1), d(0));
            g.add_edge(d(k - 1), c(0));
        }
    }
    for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
    return g;
}

// Random r-lift of base graph H using random S_r voltage permutations on every edge
static Graph random_lift(const Graph& base, int r, std::mt19937_64& rng) {
    Graph g(base.n * r);
    std::vector<int> perm(r);
    std::iota(perm.begin(), perm.end(), 0);
    for (auto [u, v] : base.edges) {
        std::shuffle(perm.begin(), perm.end(), rng);
        for (int i = 0; i < r; ++i) {
            g.add_edge(u * r + i, v * r + perm[i]);
        }
    }
    for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
    return g;
}

// 5-cut / 6-cut odd-cycle amalgamation of k copies of a gadget obtained by deleting 3 edges
// from C5 blowup (creating 6 degree-3 stubs per copy) and wiring consecutive copies across a
// 5- or 6-edge cut in an odd ring!
static Graph odd_ring_5cut_amalgamation(int copies, std::mt19937_64& rng) {
    Graph base = build_c5_blowup();
    int bn = base.n;
    Graph g(copies * bn);
    // Delete 3 disjoint edges from each copy: (0,2), (4,6), (8,1) -> 6 stubs of deg 3
    std::vector<std::pair<int, int>> del_edges = {{0, 2}, {4, 6}, {1, 8}};
    auto is_del = [&](int u, int v) {
        for (auto [a, b] : del_edges)
            if ((u == a && v == b) || (u == b && v == a)) return true;
        return false;
    };
    for (int c = 0; c < copies; ++c) {
        for (auto [u, v] : base.edges) {
            if (!is_del(u, v)) g.add_edge(c * bn + u, c * bn + v);
        }
    }
    // Each copy has 6 open stubs: left {0, 4, 1}, right {2, 6, 8}
    // Wire copy c's right stubs to copy (c+1)'s left stubs via random permutation (gives 6-cuts between blocks,
    // or twist one pair to cross 2 steps for 5/6-cut entanglement!)
    int L[3] = {0, 4, 1};
    int R[3] = {2, 6, 8};
    for (int c = 0; c < copies; ++c) {
        int nxt = (c + 1) % copies;
        std::vector<int> p = {0, 1, 2};
        std::shuffle(p.begin(), p.end(), rng);
        for (int i = 0; i < 3; ++i) {
            g.add_edge(c * bn + R[i], nxt * bn + L[p[i]]);
        }
    }
    for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
    return g;
}

// Incidence graph of projective plane PG(2, 3): 26 vertices, 4-regular, girth 6 (unique (4,6)-cage)
static Graph build_pg23_cage() {
    std::vector<std::array<int, 3>> pts;
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 3; ++c) {
                if (a == 0 && b == 0 && c == 0) continue;
                int first = a ? a : (b ? b : c);
                if (first == 1) pts.push_back({a, b, c});
            }
    Graph g(26);
    for (int i = 0; i < 13; ++i)
        for (int j = 0; j < 13; ++j) {
            int dot = (pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1] + pts[i][2] * pts[j][2]) % 3;
            if (dot == 0) g.add_edge(i, 13 + j);
        }
    for (int u = 0; u < g.n; ++u) std::sort(g.adj[u].begin(), g.adj[u].end());
    return g;
}

// Fast 2-switch builder for girth >= 5 4-regular simple graphs (minimizing C3 + C4 count to 0).
static bool build_girth5_4reg(int n, std::mt19937_64& rng, Graph& out_g) {
    for (int att = 0; att < 12; ++att) {
        Graph g = random_graph_degseq(n, 0, rng);
        std::vector<std::vector<uint8_t>> mat(n, std::vector<uint8_t>(n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;
        auto count_c3_c4 = [&]() {
            int c = 0;
            for (int u = 0; u < n; ++u) {
                for (int v = u + 1; v < n; ++v) {
                    int cn = 0;
                    for (int w : g.adj[u]) if (mat[v][w]) cn++;
                    if (mat[u][v]) c += cn * 3;
                    c += cn * (cn - 1) / 2;
                }
            }
            return c;
        };
        int cur = count_c3_c4();
        for (int step = 0; step < 800 && cur > 0; ++step) {
            Graph bak = g;
            auto bmat = mat;
            if (!try_2switch(g, mat, rng, false)) continue;
            int nc = count_c3_c4();
            if (nc <= cur || (rng() % 50) == 0) {
                cur = nc;
            } else {
                g = std::move(bak);
                mat = std::move(bmat);
            }
        }
        if (cur == 0 && g.girth() >= 5 && g.is_connected()) {
            out_g = std::move(g);
            return true;
        }
    }
    return false;
}

static void run_structured_families(SearchSummary& summary) {
    std::mt19937_64 rng(314159265ULL);
    std::cout << "[Engine 3] Scanning structured graph families...\n" << std::flush;

    // 3A. All connected 4-regular circulants C_n(a, b) for 12 <= n <= 48
    int circ_cnt = 0;
    for (int n = 12; n <= 48; ++n) {
        for (int a = 1; a <= n / 2 - 1; ++a) {
            if (std::gcd(a, n) > 1 && a > 6) continue;
            for (int b = a + 1; b <= n / 2; ++b) {
                if (2 * b == n) continue;  // deg would be 3 instead of 4
                if (std::gcd(std::gcd(a, b), n) != 1) continue;
                Graph g(n);
                for (int i = 0; i < n; ++i) {
                    int v1 = (i + a) % n, v2 = (i + b) % n;
                    if (i < v1) g.add_edge(i, v1);
                    if (i < v2) g.add_edge(i, v2);
                }
                // Handle wrap-around edges cleanly
                Graph g2(n);
                std::vector<std::vector<uint8_t>> mat(n, std::vector<uint8_t>(n, 0));
                for (int i = 0; i < n; ++i) {
                    for (int step : {a, b}) {
                        int j = (i + step) % n;
                        if (i != j && !mat[i][j]) {
                            mat[i][j] = mat[j][i] = 1;
                            g2.add_edge(i, j);
                        }
                    }
                }
                for (int u = 0; u < n; ++u) std::sort(g2.adj[u].begin(), g2.adj[u].end());
                if (g2.max_degree() == 4 && g2.min_degree() == 4 && g2.is_connected()) {
                    evaluate_and_record(g2, "circulant_" + std::to_string(n) + "_" +
                                            std::to_string(a) + "_" + std::to_string(b),
                                        summary, rng, false, false);
                    circ_cnt++;
                }
            }
        }
    }

    // 3B. Line graphs of Generalized Petersen graphs GP(n, k) and Flower Snarks J_k
    int lg_cnt = 0;
    for (int n = 5; n <= 20; ++n) {
        for (int k = 1; k < n / 2; ++k) {
            Graph gp = gen_petersen(n, k);
            if (!gp.is_simple() || !gp.is_connected()) continue;
            Graph lg = line_graph_of(gp);
            evaluate_and_record(lg, "L_GP_" + std::to_string(n) + "_" + std::to_string(k),
                                summary, rng, false, (n <= 10));
            lg_cnt++;
        }
    }
    for (int k : {5, 7, 9}) {
        Graph sn = flower_snark(k);
        Graph lg = line_graph_of(sn);
        evaluate_and_record(lg, "L_FlowerSnark_" + std::to_string(k), summary, rng, false, true);
        lg_cnt++;
    }

    // 3C. Twisted lifts of C5 blowup, K5, K_{2,2,2}, PG(2,3)
    int lift_cnt = 0;
    Graph c5b = build_c5_blowup();
    Graph k5(5);
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j) k5.add_edge(i, j);
    for (int r : {2, 3, 4, 5}) {
        for (int t = 0; t < 250; ++t) {
            Graph l1 = random_lift(c5b, r, rng);
            if (l1.is_connected()) {
                evaluate_and_record(l1, "lift_" + std::to_string(r) + "_C5b", summary, rng, false, false);
                lift_cnt++;
            }
            Graph l2 = random_lift(k5, r + 1, rng);
            if (l2.is_connected()) {
                evaluate_and_record(l2, "lift_" + std::to_string(r + 1) + "_K5", summary, rng, false, false);
                lift_cnt++;
            }
        }
    }

    // 3D. Odd-ring 5-cut / 6-cut amalgamations of modified C5 blowups (copies = 3, 5)
    int amalg_cnt = 0;
    for (int copies : {3, 5}) {
        for (int t = 0; t < 250; ++t) {
            Graph am = odd_ring_5cut_amalgamation(copies, rng);
            if (am.is_connected()) {
                evaluate_and_record(am, "oddring_" + std::to_string(copies) + "_C5b", summary, rng, false, false);
                amalg_cnt++;
            }
        }
    }

    // 3E. High-girth 4-regular graphs (PG(2,3) cage + girth >= 5 graphs via 2-switch C3/C4 elimination)
    Graph pg = build_pg23_cage();
    evaluate_and_record(pg, "PG23_cage_n26", summary, rng, true, true);
    int hg_cnt = 1;
    for (int n : {19, 20, 21, 22, 24, 26, 28, 30, 32}) {
        int target = (n == 19) ? 4 : 12;
        for (int t = 0; t < target; ++t) {
            Graph g;
            if (build_girth5_4reg(n, rng, g)) {
                bool con = check_all_constraints(g).all_ok();
                evaluate_and_record(g, "girth5_n" + std::to_string(n), summary, rng, con, (t < 3));
                hg_cnt++;
            }
        }
    }

    std::cout << "  -> Structured complete: circulants=" << circ_cnt
              << ", line_graphs=" << lg_cnt << ", lifts=" << lift_cnt
              << ", amalgamations=" << amalg_cnt << ", high_girth=" << hg_cnt << "\n" << std::flush;
}

// ============================================================================
// Engine 1 & 4: Multi-Island Parallel Simulated Annealing & Adversarial
// Lower-Bound Optimizer (both Constrained Manifold & Unconstrained Manifold)
// ============================================================================

struct SATask {
    int n;
    int n3;
    bool constrained;
    bool optimize_alpha;  // Engine 4 mode: explicitly minimize alpha_ind(G) to maximize m/alpha_ind
    int restarts;
    int steps_per_restart;
};

static void run_sa_task(const SATask& task, uint64_t seed, SearchSummary& summary) {
    std::mt19937_64 rng(seed);
    std::string tag = (task.constrained ? "SA_CON_" : "SA_UNC_") +
                      std::string(task.optimize_alpha ? "ALPHA_" : "DIFF_") +
                      "n" + std::to_string(task.n) + "_n3_" + std::to_string(task.n3);

    for (int r = 0; r < task.restarts; ++r) {
        Graph g;
        if (task.constrained) {
            if (!random_constrained_graph(task.n, task.n3, rng, g, 120)) continue;
        } else {
            g = random_graph_degseq(task.n, task.n3, rng);
        }
        std::vector<std::vector<uint8_t>> mat(g.n, std::vector<uint8_t>(g.n, 0));
        for (auto [u, v] : g.edges) mat[u][v] = mat[v][u] = 1;

        auto score_graph = [&](const Graph& gg) -> double {
            ConflictGraph cg = ConflictGraph::build(gg);
            int ds = dsatur_color(cg);
            int ce = cg.num_edges();
            int min_cd = cg.m;
            for (int i = 0; i < cg.m; ++i) min_cd = std::min(min_cd, (int)cg.nbrs[i].size());
            if (task.optimize_alpha && cg.m <= 54) {
                bool ex = false;
                int alp = max_induced_matching_size(cg, ex, 8000);
                double ratio = (alp > 0) ? (double)cg.m / (double)alp : 0.0;
                return ratio * 2500.0 + ds * 800.0 + ce * 0.5 + min_cd * 15.0;
            }
            // Multi-term adversarial objective: DSATUR + clique + conflict density + min conflict deg
            int om = (ds >= 15) ? (int)exact_max_clique(cg).size() : 0;
            return ds * 1200.0 + om * 1500.0 + ce * 1.0 + min_cd * 25.0;
        };

        double cur_sc = score_graph(g);
        evaluate_and_record(g, tag, summary, rng, task.constrained, false);

        Graph best_g = g;
        double best_sc = cur_sc;

        for (int step = 0; step < task.steps_per_restart; ++step) {
            double temp = 1200.0 * std::pow(0.015, (double)step / (double)task.steps_per_restart);
            Graph bak = g;
            auto bmat = mat;

            bool moved = ((rng() % 5) == 0) ? try_3switch(g, mat, rng, task.constrained)
                                            : try_2switch(g, mat, rng, task.constrained);
            if (!moved) continue;

            double nsc = score_graph(g);
            evaluate_and_record(g, tag, summary, rng, task.constrained, false);

            if (nsc > best_sc) {
                best_sc = nsc;
                best_g = g;
            }
            double delta = nsc - cur_sc;
            if (delta >= 0.0 || std::exp(delta / temp) > ((double)(rng() % 1000000) / 1000000.0)) {
                cur_sc = nsc;
            } else {
                g = std::move(bak);
                mat = std::move(bmat);
            }
        }
        // Deep check the best graph of each restart
        evaluate_and_record(best_g, tag + "_ELITE", summary, rng, task.constrained, true);
    }
}

// ============================================================================
// Engine 2: Genetic Algorithm with Edge-Matching Crossover & Repair
// ============================================================================

static Graph crossover_4reg(const Graph& p1, const Graph& p2, std::mt19937_64& rng) {
    int n = p1.n;
    std::vector<std::vector<uint8_t>> mat(n, std::vector<uint8_t>(n, 0));
    std::vector<int> deg(n, 0);
    Graph child(n);

    // 1. Inherit all common edges from p1 and p2
    std::vector<std::pair<int, int>> diff_edges;
    for (auto [u, v] : p1.edges) {
        if (p2.has_edge(u, v)) {
            mat[u][v] = mat[v][u] = 1;
            deg[u]++; deg[v]++;
            child.add_edge(u, v);
        } else {
            diff_edges.emplace_back(u, v);
        }
    }
    for (auto [u, v] : p2.edges) {
        if (!p1.has_edge(u, v)) diff_edges.emplace_back(u, v);
    }
    std::shuffle(diff_edges.begin(), diff_edges.end(), rng);
    for (auto [u, v] : diff_edges) {
        if (deg[u] < 4 && deg[v] < 4 && !mat[u][v]) {
            mat[u][v] = mat[v][u] = 1;
            deg[u]++; deg[v]++;
            child.add_edge(u, v);
        }
    }

    // 2. Pair remaining open stubs greedily / randomly to complete a simple 4-regular graph
    std::vector<int> stubs;
    for (int u = 0; u < n; ++u)
        for (int k = deg[u]; k < 4; ++k) stubs.push_back(u);

    for (int att = 0; att < 60 && !stubs.empty(); ++att) {
        std::shuffle(stubs.begin(), stubs.end(), rng);
        bool ok = true;
        std::vector<std::pair<int, int>> added;
        auto tmp_mat = mat;
        for (size_t i = 0; i < stubs.size(); i += 2) {
            int u = stubs[i], v = stubs[i + 1];
            if (u == v || tmp_mat[u][v]) { ok = false; break; }
            tmp_mat[u][v] = tmp_mat[v][u] = 1;
            added.emplace_back(u, v);
        }
        if (ok) {
            for (auto [u, v] : added) child.add_edge(u, v);
            for (int u = 0; u < n; ++u) std::sort(child.adj[u].begin(), child.adj[u].end());
            if (child.is_connected()) return child;
        }
    }
    return random_graph_degseq(n, 0, rng);
}

static void run_ga_for_n(int n, int pop_size, int generations, uint64_t seed, SearchSummary& summary) {
    std::mt19937_64 rng(seed);
    std::string tag = "GA_n" + std::to_string(n);

    struct Indiv {
        Graph g;
        double fitness = 0.0;
        int ds = 0;
    };

    auto eval_fit = [&](const Graph& g, int& out_ds) -> double {
        ConflictGraph cg = ConflictGraph::build(g);
        out_ds = dsatur_color(cg);
        int ce = cg.num_edges();
        int om = (out_ds >= 15) ? (int)exact_max_clique(cg).size() : 0;
        return out_ds * 1200.0 + om * 1500.0 + ce * 1.0;
    };

    std::vector<Indiv> pop(pop_size);
    for (int i = 0; i < pop_size; ++i) {
        pop[i].g = random_graph_degseq(n, 0, rng);
        pop[i].fitness = eval_fit(pop[i].g, pop[i].ds);
        evaluate_and_record(pop[i].g, tag, summary, rng, false, false);
    }

    for (int gen = 0; gen < generations; ++gen) {
        std::sort(pop.begin(), pop.end(), [](const Indiv& a, const Indiv& b) {
            return a.fitness > b.fitness;
        });
        std::vector<Indiv> next_pop;
        next_pop.reserve(pop_size);
        // Elitism: keep top 20%
        int elite = std::max(2, pop_size / 5);
        for (int i = 0; i < elite; ++i) next_pop.push_back(pop[i]);

        while ((int)next_pop.size() < pop_size) {
            // Tournament selection
            int p1 = std::min((int)(rng() % pop_size), (int)(rng() % pop_size));
            int p2 = std::min((int)(rng() % pop_size), (int)(rng() % pop_size));
            Graph child = crossover_4reg(pop[p1].g, pop[p2].g, rng);
            // Apply 1..3 random 2-switches / 3-switches
            std::vector<std::vector<uint8_t>> mat(n, std::vector<uint8_t>(n, 0));
            for (auto [u, v] : child.edges) mat[u][v] = mat[v][u] = 1;
            int muts = 1 + (int)(rng() % 3);
            for (int k = 0; k < muts; ++k) {
                if ((rng() % 4) == 0) try_3switch(child, mat, rng, false);
                else try_2switch(child, mat, rng, false);
            }
            Indiv ind;
            ind.g = std::move(child);
            ind.fitness = eval_fit(ind.g, ind.ds);
            evaluate_and_record(ind.g, tag, summary, rng, false, false);
            next_pop.push_back(std::move(ind));
        }
        pop = std::move(next_pop);
    }

    std::sort(pop.begin(), pop.end(), [](const Indiv& a, const Indiv& b) {
        return a.fitness > b.fitness;
    });
    evaluate_and_record(pop[0].g, tag + "_BEST", summary, rng, false, true);
}

int main(int argc, char** argv) {
    int threads = (int)std::thread::hardware_concurrency();
    if (threads <= 0) threads = 8;
    std::string out_candidates = "counterexample-search/results/directed_hard_candidates.txt";
    std::string out_report = "counterexample-search/results/directed_summary.txt";
    double scale = 1.0;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--threads" && i + 1 < argc) threads = std::stoi(argv[++i]);
        else if (a == "--out-candidates" && i + 1 < argc) out_candidates = argv[++i];
        else if (a == "--out-report" && i + 1 < argc) out_report = argv[++i];
        else if (a == "--scale" && i + 1 < argc) scale = std::stod(argv[++i]);
    }

    auto t0 = std::chrono::steady_clock::now();
    std::cout << "=== Phase 3: Multi-Engine Directed Counterexample Discovery ===\n";
    std::cout << "Threads: " << threads << " | Scale: " << scale << "\n" << std::flush;

    SearchSummary summary;

    // 1. Structured Families (Engine 3)
    run_structured_families(summary);

    // 2. Build parallel workload combining Engine 1 (Constrained & Unconstrained SA),
    //    Engine 4 (Adversarial alpha_ind Minimizer), and Engine 2 (Genetic Algorithm).
    std::vector<SATask> sa_tasks;
    int base_steps = std::max(100, (int)(550 * scale));
    int base_restarts = std::max(2, (int)(6 * scale));

    // Constrained 4-regular SA (n = 17..32) — directly searching the formally verified feasible manifold!
    for (int n : {17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 32}) {
        sa_tasks.push_back({n, 0, true, false, base_restarts, base_steps});
    }
    // Constrained degree-3 SA (n = 19..28, n3 = 2, 4) — exploring eligible non-regular minimal candidates!
    for (int n : {19, 20, 21, 22, 24, 26}) {
        sa_tasks.push_back({n, 2, true, false, std::max(2, base_restarts / 2), base_steps});
    }
    for (int n : {20, 22, 24}) {
        sa_tasks.push_back({n, 4, true, false, std::max(2, base_restarts / 2), base_steps});
    }
    // Unconstrained 4-regular SA (n = 12..40) — broad adversarial exploration
    for (int n : {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 30, 35, 40}) {
        sa_tasks.push_back({n, 0, false, false, base_restarts, base_steps});
    }
    // Engine 4: Adversarial alpha_ind minimizer (maximizing proven ratio bound m / alpha_ind)
    for (int n : {15, 17, 18, 19, 20, 21, 22, 23, 24, 25}) {
        sa_tasks.push_back({n, 0, true, true, std::max(2, base_restarts / 2), std::max(80, base_steps / 2)});
        sa_tasks.push_back({n, 0, false, true, std::max(2, base_restarts / 2), std::max(80, base_steps / 2)});
    }

    std::vector<int> ga_orders = {17, 18, 19, 20, 21, 22, 24, 25, 26, 28, 30, 32};

    std::atomic<size_t> next_sa{0}, next_ga{0};
    std::vector<std::thread> workers;
    int num_w = std::max(1, threads);
    std::cout << "[Engines 1, 2, 4] Launching " << sa_tasks.size() << " SA/Alpha tasks and "
              << ga_orders.size() << " GA runs across " << num_w << " threads...\n" << std::flush;

    for (int t = 0; t < num_w; ++t) {
        workers.emplace_back([&, t]() {
            while (true) {
                size_t idx = next_sa.fetch_add(1);
                if (idx < sa_tasks.size()) {
                    run_sa_task(sa_tasks[idx], 0xDEADBEEF1234ULL + idx * 7919ULL + t, summary);
                } else {
                    size_t gidx = next_ga.fetch_add(1);
                    if (gidx >= ga_orders.size()) break;
                    run_ga_for_n(ga_orders[gidx], std::max(16, (int)(32 * scale)),
                                 std::max(15, (int)(35 * scale)),
                                 0xCAFEBABE5678ULL + gidx * 104729ULL + t, summary);
                }
            }
        });
    }
    for (auto& th : workers) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    // Sort top candidates (both overall and constrained manifold)
    auto cmp_rec = [](const CandidateRecord& a, const CandidateRecord& b) {
        if (a.tabu20_conf != b.tabu20_conf) return a.tabu20_conf > b.tabu20_conf;
        if (a.proven_lb != b.proven_lb) return a.proven_lb > b.proven_lb;
        if (a.dsatur != b.dsatur) return a.dsatur > b.dsatur;
        return a.conflict_edges > b.conflict_edges;
    };
    std::sort(summary.top_candidates.begin(), summary.top_candidates.end(), cmp_rec);
    std::sort(summary.top_constrained.begin(), summary.top_constrained.end(), cmp_rec);

    // Save top unique candidates (both overall and constrained manifold) for Phase 4 exact SAT certification
    {
        std::ofstream cofs(out_candidates);
        std::set<std::string> emitted;
        int saved = 0;
        for (const auto& rec : summary.top_candidates) {
            std::string ser = rec.graph.serialize();
            if (!emitted.insert(ser).second) continue;
            if (rec.tabu20_conf > 0 || saved < 30) {
                cofs << ser << "\n";
                saved++;
            }
        }
        int saved_con = 0;
        for (const auto& rec : summary.top_constrained) {
            std::string ser = rec.graph.serialize();
            if (!emitted.insert(ser).second) continue;
            if (rec.tabu20_conf > 0 || saved_con < 25) {
                cofs << ser << "\n";
                saved++;
                saved_con++;
            }
        }
        std::cout << "\nSaved " << saved << " top/hard candidates (" << saved_con
                  << " additional constrained-manifold elites) to " << out_candidates
                  << " for Phase 4 exact SAT certification.\n";
    }

    // Write summary report
    std::ostringstream rep;
    rep << "=== Phase 3 Directed Counterexample Search Summary ===\n"
        << "Elapsed:                 " << std::fixed << std::setprecision(2) << elapsed << " s\n"
        << "Total graphs eval:       " << summary.total_evaluated.load() << "\n"
        << "Constrained manifold:    " << summary.constrained_evaluated.load() << "\n"
        << "DSATUR >= 19:            " << summary.dsatur_ge19.load() << "\n"
        << "DSATUR > 20:             " << summary.dsatur_gt20.load() << "\n"
        << "TabuCol(19) > 0 conf:    " << summary.tabu19_failed.load() << "\n"
        << "TabuCol(20) > 0 conf:    " << summary.tabu20_failed.load() << "\n"
        << "Max DSATUR (overall):    " << summary.best_dsatur << "\n"
        << "Max proven LB (overall): " << summary.best_proven_lb << "\n"
        << "Max DSATUR (constrained):" << summary.best_con_dsatur << "\n"
        << "Max proven LB (con.):    " << summary.best_con_proven_lb << "\n\n"
        << "Top 15 Overall Hardest / Highest-Lower-Bound Candidates:\n";

    std::set<std::string> shown;
    int cnt = 0;
    for (const auto& r : summary.top_candidates) {
        std::string key = r.graph.serialize();
        if (!shown.insert(key).second) continue;
        rep << "  #" << std::setw(2) << ++cnt
            << " [" << std::setw(28) << r.source << "] "
            << "n=" << std::setw(2) << r.n
            << " m=" << std::setw(3) << r.m
            << " n3=" << r.n3
            << " girth=" << r.girth
            << " |E(L^2)|=" << std::setw(4) << r.conflict_edges
            << " | PROVEN[omega=" << std::setw(2) << r.omega_L2
            << " alpha=" << std::setw(2) << r.alpha_ind << (r.alpha_exact ? "(ex)" : "(lb)")
            << " lb=" << std::setw(2) << r.proven_lb << "]"
            << " | HEUR[dsat=" << std::setw(2) << r.dsatur
            << " t19=" << r.tabu19_conf
            << " t20=" << r.tabu20_conf << "]"
            << " con_ok=" << (r.satisfies_all_constraints ? "YES" : "NO") << "\n";
        if (cnt >= 15) break;
    }

    rep << "\nTop 15 Constrained-Manifold (All Formally Verified Constraints Satisfied) Candidates:\n";
    shown.clear();
    cnt = 0;
    for (const auto& r : summary.top_constrained) {
        std::string key = r.graph.serialize();
        if (!shown.insert(key).second) continue;
        rep << "  #" << std::setw(2) << ++cnt
            << " [" << std::setw(28) << r.source << "] "
            << "n=" << std::setw(2) << r.n
            << " m=" << std::setw(3) << r.m
            << " n3=" << r.n3
            << " girth=" << r.girth
            << " |E(L^2)|=" << std::setw(4) << r.conflict_edges
            << " | PROVEN[omega=" << std::setw(2) << r.omega_L2
            << " alpha=" << std::setw(2) << r.alpha_ind << (r.alpha_exact ? "(ex)" : "(lb)")
            << " lb=" << std::setw(2) << r.proven_lb << "]"
            << " | HEUR[dsat=" << std::setw(2) << r.dsatur
            << " t19=" << r.tabu19_conf
            << " t20=" << r.tabu20_conf << "]\n";
        if (cnt >= 15) break;
    }

    std::cout << "\n" << rep.str() << std::flush;
    if (!out_report.empty()) {
        std::ofstream rofs(out_report);
        rofs << rep.str();
    }
    return 0;
}
