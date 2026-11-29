#include "../include/canonical.hpp"
#include "../include/coloring.hpp"
#include "../include/constraints.hpp"
#include "../include/graph.hpp"

#include <cassert>
#include <chrono>
#include <iostream>
#include <random>
#include <unordered_set>
#include <vector>

using namespace erdos149;

// Brute-force reference essential 5-edge-connectivity check over all 2^n subsets (for n <= 16).
static bool brute_essentially_5_ec(const SmallGraph& g) {
    if (!g.is_connected()) return false;
    int n = g.n;
    for (int mask = 1; mask < (1 << n) - 1; ++mask) {
        int sz = __builtin_popcount(mask);
        if (sz < 2 || sz > n - 2) continue;
        // Only check masks containing vertex 0 to halve work
        if (!(mask & 1)) continue;
        int cut = 0;
        for (int u = 0; u < n; ++u) {
            if ((mask >> u) & 1) {
                cut += __builtin_popcount(g.adj[u] & ~mask);
            }
        }
        if (cut <= 4) return false;
    }
    return true;
}

// Brute-force reference diamond (K4-) check over all 4-tuples.
static bool brute_has_diamond(const SmallGraph& g) {
    for (int a = 0; a < g.n; ++a)
        for (int b = a + 1; b < g.n; ++b)
            for (int c = b + 1; c < g.n; ++c)
                for (int d = c + 1; d < g.n; ++d) {
                    int e = g.has_edge(a, b) + g.has_edge(a, c) + g.has_edge(a, d) +
                            g.has_edge(b, c) + g.has_edge(b, d) + g.has_edge(c, d);
                    if (e >= 5) return true;
                }
    return false;
}

// Helper: permute a SmallGraph by permutation p (new vertex p[u] corresponds to old vertex u).
static SmallGraph permute_graph(const SmallGraph& g, const std::vector<int>& p) {
    SmallGraph h(g.n);
    for (int u = 0; u < g.n; ++u) {
        for (int v = u + 1; v < g.n; ++v) {
            if (g.has_edge(u, v)) h.add_edge(p[u], p[v]);
        }
    }
    return h;
}

// Build C5 blowup (C5 boxtimes K2_bar): 10 vertices, 20 edges, 4-regular, chi'_s = 20.
static SmallGraph build_c5_blowup() {
    SmallGraph g(10);
    for (int i = 0; i < 5; ++i) {
        int j = (i + 1) % 5;
        for (int a = 0; a < 2; ++a) {
            for (int b = 0; b < 2; ++b) {
                g.add_edge(2 * i + a, 2 * j + b);
            }
        }
    }
    return g;
}

// Unconstrained connected 4-regular generator with twin-class symmetry breaking + canonical dedup
// to verify exact OEIS A006820 counts: n=5:1, 6:1, 7:2, 8:6, 9:16, 10:59, 11:265.
static size_t count_unconstrained_4reg_unique(int n) {
    SmallGraph g(n);
    std::unordered_set<CanonKey, CanonKey::Hash> seen;

    auto bt = [&](auto&& self, int u) -> void {
        while (u < n && g.deg[u] == 4) u++;
        if (u == n) {
            if (g.is_connected()) {
                seen.insert(Canonicalizer::canonical_key(g));
            }
            return;
        }
        int need = 4 - g.deg[u];
        int avail[32], acnt = 0;
        for (int v = u + 1; v < n; ++v) {
            if (g.deg[v] < 4) avail[acnt++] = v;
        }
        if (acnt < need) return;
        if (u == 0) {
            for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
            self(self, 1);
            for (int v = 1; v <= 4; ++v) g.remove_edge(0, v);
            return;
        }
        // Snapshot adjacency of vertices > u BEFORE adding edges from u for twin-class symmetry breaking
        uint32_t snap[32];
        for (int i = 0; i < acnt; ++i) snap[i] = g.adj[avail[i]];

        uint32_t chosen_mask = 0;
        auto choose = [&](auto&& cself, int idx, int rem) -> void {
            if (rem == 0) {
                int rem_verts = 0;
                for (int w = u + 1; w < n; ++w) if (g.deg[w] < 4) rem_verts++;
                for (int w = u + 1; w < n; ++w)
                    if (g.deg[w] < 4 && (4 - g.deg[w] > rem_verts - 1)) return;
                self(self, u + 1);
                return;
            }
            if (acnt - idx < rem) return;
            int v = avail[idx];

            // Twin-class prefix rule: check if an earlier index j < idx had identical snap[j] == snap[idx]
            // and was NOT chosen.
            bool skip = false;
            for (int j = idx - 1; j >= 0; --j) {
                if (snap[j] == snap[idx]) {
                    if (!((chosen_mask >> j) & 1u)) skip = true;
                    break;
                }
            }

            if (!skip) {
                g.add_edge(u, v);
                chosen_mask |= (1u << idx);
                cself(cself, idx + 1, rem - 1);
                chosen_mask &= ~(1u << idx);
                g.remove_edge(u, v);
            }
            cself(cself, idx + 1, rem);
        };
        choose(choose, 0, need);
    };
    bt(bt, 0);
    return seen.size();
}

int main() {
    std::mt19937_64 rng(20261128ULL);
    std::cout << "=== Running Core Unit & Mathematical Soundness Test Suite ===\n";

    // Test 1: Canonicalizer invariance under random permutations
    {
        std::vector<SmallGraph> samples;
        samples.push_back(build_c5_blowup());
        // K5
        {
            SmallGraph k5(5);
            for (int i = 0; i < 5; ++i)
                for (int j = i + 1; j < 5; ++j) k5.add_edge(i, j);
            samples.push_back(k5);
        }
        // 4-regular circulants C_n(1, 2), C_n(1, 3), C_n(1, 4) for n = 10..15
        for (int n = 10; n <= 15; ++n) {
            for (int b = 2; b <= n / 2 - 1; ++b) {
                SmallGraph c(n);
                for (int i = 0; i < n; ++i) {
                    c.add_edge(i, (i + 1) % n);
                    c.add_edge(i, (i + b) % n);
                }
                samples.push_back(c);
            }
        }
        for (const auto& sg : samples) {
            CanonKey ref = Canonicalizer::canonical_key(sg);
            std::vector<int> perm(sg.n);
            std::iota(perm.begin(), perm.end(), 0);
            for (int t = 0; t < 50; ++t) {
                std::shuffle(perm.begin(), perm.end(), rng);
                SmallGraph pg = permute_graph(sg, perm);
                CanonKey pk = Canonicalizer::canonical_key(pg);
                assert(pk == ref);
            }
        }
        std::cout << "[PASS] Test 1: Canonicalizer permutation invariance across "
                  << samples.size() << " graphs x 50 random permutations.\n";
    }

    // Test 2: Exact OEIS A006820 counts of connected 4-regular simple graphs (n = 5..11)
    {
        const std::pair<int, size_t> oeis[] = {
            {5, 1}, {6, 1}, {7, 2}, {8, 6}, {9, 16}, {10, 59}, {11, 265}
        };
        for (auto [n, expected] : oeis) {
            size_t got = count_unconstrained_4reg_unique(n);
            std::cout << "  OEIS A006820 n=" << n << ": got=" << got
                      << " expected=" << expected << "\n";
            assert(got == expected);
        }
        std::cout << "[PASS] Test 2: Exact OEIS A006820 match for n=5..11 (twin-class symmetry breaking + Canonicalizer).\n";
    }

    // Test 3: Cross-validate constraints (incremental vs brute-force, essential 5-EC vs 2^n brute force,
    // diamond + K23 equivalence with induced K23/K24/K33)
    {
        int checked = 0;
        for (int n = 8; n <= 14; ++n) {
            for (int trial = 0; trial < 80; ++trial) {
                // Random simple graph with degrees 3 and 4
                SmallGraph g(n);
                std::vector<std::pair<int, int>> pairs;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) pairs.emplace_back(u, v);
                std::shuffle(pairs.begin(), pairs.end(), rng);

                bool incremental_ok = true;
                for (auto [u, v] : pairs) {
                    if (g.deg[u] >= 4 || g.deg[v] >= 4) continue;
                    bool pred = can_add_edge_diamond_k23(g, u, v);
                    g.add_edge(u, v);
                    bool actual = is_diamond_free(g) && is_k23_free(g);
                    if (incremental_ok) {
                        assert(pred == actual);
                    }
                    if (!actual) incremental_ok = false;
                }

                // Cross-check diamond vs brute force
                assert(is_diamond_free(g) == !brute_has_diamond(g));

                // Cross-check equivalence: if diamond-free, then k23_free <=> !has_induced_k23
                if (is_diamond_free(g)) {
                    assert(is_k23_free(g) == !has_induced_k23(g));
                    if (is_k23_free(g)) {
                        assert(!has_induced_k24(g));
                        assert(!has_induced_k33(g));
                    }
                }

                // Cross-check exact essential 5-EC against 2^n brute force when delta >= 3
                if (g.n <= 14) {
                    bool min3 = true;
                    for (int i = 0; i < n; ++i) if (g.deg[i] < 3) min3 = false;
                    if (min3) {
                        bool fast_ec = is_essentially_5_edge_connected(g);
                        bool ref_ec = brute_essentially_5_ec(g);
                        assert(fast_ec == ref_ec);
                    }
                }

                // Cross-check deg3 exact check between SmallGraph and Graph
                Graph gg = Graph::from_small(g);
                assert(check_deg3_extension_exact(g) == check_deg3_extension_exact(gg));
                checked++;
            }
        }
        std::cout << "[PASS] Test 3: Cross-validated incremental diamond/K23, induced subgraphs, "
                  << "deg-3 extension, and exact essential 5-EC vs 2^n brute-force across "
                  << checked << " random graphs.\n";
    }

    // Test 4: Verify C5 blowup exact invariants: omega(L^2) = 20, alpha_ind = 1, 20-colorable, NOT 19-colorable
    {
        SmallGraph c5b = build_c5_blowup();
        Graph g = Graph::from_small(c5b);
        ConflictGraph cg = ConflictGraph::build(g);
        LowerBoundInfo lb = compute_lower_bounds(cg);
        assert(lb.omega_L2 == 20);
        assert(lb.alpha_exact && lb.alpha_ind == 1);
        assert(lb.proven_lower_bound == 20);
        auto r20 = check_small_k_colorable(c5b, 20);
        assert(r20.colored_le_k);
        assert(verify_strong_coloring(g, r20.coloring, 20));
        auto r19 = check_small_k_colorable(c5b, 19);
        assert(!r19.colored_le_k && r19.proved_gt_k);
        // C5 blowup has K_{2,4} (and K_{2,3}) so it is eliminated by our constraints (and has m=20)!
        ConstraintReport cr = check_all_constraints(c5b);
        assert(!cr.k23_free);
        std::cout << "[PASS] Test 4: C5 blowup invariants verified (omega=20, alpha_ind=1, 20-col SAT, 19-col UNSAT).\n";
    }

    // Test 5: Regression test for undirected unit-capacity max-flow double-cancellation (cap in {0,1,2})
    {
        SmallGraph g(8);
        const std::pair<int, int> es[] = {
            {0, 1}, {1, 2}, {2, 7}, {0, 3}, {3, 2}, {1, 4},
            {4, 7}, {0, 5}, {5, 2}, {1, 6}, {6, 7}
        };
        for (auto [u, v] : es) g.add_edge(u, v);
        int sf = small_edge_connectivity_capped(g, 1u << 0, 1u << 7, 5);
        assert(sf == 3);
        Graph gg = Graph::from_small(g);
        std::vector<uint8_t> dst(8, 0);
        dst[7] = 1;
        int gf = graph_edge_connectivity_capped(gg, {0}, dst, 5);
        assert(gf == 3);
        std::cout << "[PASS] Test 5: Undirected max-flow double-cancellation regression test passed (flow=3).\n";
    }

    // Test 6: Cross-validate incremental C7-C10 short-cycle pruning vs exact standalone checks
    // (Bowtie, House, Dumbbell, C3+C4 vertex-sharing) across random graphs + targeted forbidden graphs.
    {
        int checked = 0;
        for (int n = 6; n <= 14; ++n) {
            for (int trial = 0; trial < 80; ++trial) {
                SmallGraph g(n);
                std::vector<std::pair<int, int>> pairs;
                for (int u = 0; u < n; ++u)
                    for (int v = u + 1; v < n; ++v) pairs.emplace_back(u, v);
                std::shuffle(pairs.begin(), pairs.end(), rng);

                uint32_t tri_mask = 0;
                for (auto [u, v] : pairs) {
                    if (g.deg[u] >= 4 || g.deg[v] >= 4) continue;
                    bool pred = can_add_edge_diamond_k23(g, u, v) &&
                                can_add_edge_short_cycles(g, u, v, tri_mask);
                    g.add_edge(u, v);
                    bool actual = is_diamond_free(g) && is_k23_free(g) && check_short_cycles_exact(g);
                    assert(pred == actual);
                    if (actual) {
                        uint32_t cm = g.adj[u] & g.adj[v];
                        if (cm) tri_mask |= (1u << u) | (1u << v) | cm;
                    } else {
                        g.remove_edge(u, v);
                    }
                }
                // Cross-check SmallGraph vs Graph exact check
                Graph gg = Graph::from_small(g);
                assert(check_short_cycles_exact(g) == check_short_cycles_exact(gg));
                checked++;
            }
        }
        // Explicit negative tests for Bowtie, House, Dumbbell, and C3+C4 vertex-sharing
        {
            SmallGraph bowtie(5);
            bowtie.add_edge(0,1); bowtie.add_edge(0,2); bowtie.add_edge(1,2);
            bowtie.add_edge(0,3); bowtie.add_edge(0,4); bowtie.add_edge(3,4);
            assert(!check_short_cycles_exact(bowtie));

            SmallGraph house(5);
            house.add_edge(0,1); house.add_edge(0,2); house.add_edge(1,2);
            house.add_edge(1,3); house.add_edge(2,4); house.add_edge(3,4);
            assert(!check_short_cycles_exact(house));

            SmallGraph dumbbell(6);
            dumbbell.add_edge(0,1); dumbbell.add_edge(0,2); dumbbell.add_edge(1,2);
            dumbbell.add_edge(3,4); dumbbell.add_edge(3,5); dumbbell.add_edge(4,5);
            dumbbell.add_edge(0,3);
            assert(!check_short_cycles_exact(dumbbell));

            SmallGraph c3c4(6);
            c3c4.add_edge(0,1); c3c4.add_edge(0,2); c3c4.add_edge(1,2);
            c3c4.add_edge(0,3); c3c4.add_edge(0,4); c3c4.add_edge(3,5); c3c4.add_edge(4,5);
            assert(!check_short_cycles_exact(c3c4));
        }
        std::cout << "[PASS] Test 6: Cross-validated incremental & exact C7-C10 short-cycle checks across "
                  << checked << " random graphs + 4 explicit forbidden configurations.\n";
    }

    std::cout << "=== ALL CORE TESTS PASSED ===\n";
    return 0;
}
