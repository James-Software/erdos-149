#include "../include/canonical.hpp"
#include "../include/coloring.hpp"
#include "../include/constraints.hpp"
#include "../include/graph.hpp"

#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <unordered_set>
#include <vector>

using namespace erdos149;

// ============================================================================
// 1. Original Unconstrained Algorithm (exact algorithm of search/exhaustive_n11.cpp)
// ============================================================================
struct OriginalBenchResult {
    uint64_t raw_connected = 0;
    double sec = 0.0;
    bool timed_out = false;
};

static OriginalBenchResult run_original_unconstrained(int n, double timeout_sec = 25.0) {
    auto t0 = std::chrono::steady_clock::now();
    OriginalBenchResult res;
    SmallGraph g(n);
    bool stop = false;
    uint64_t nodes = 0;

    auto bt = [&](auto&& self, int u) -> void {
        if (stop) return;
        if ((++nodes & 65535ULL) == 0) {
            double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el >= timeout_sec) { stop = true; res.timed_out = true; return; }
        }
        while (u < n && g.deg[u] == 4) u++;
        if (u == n) {
            if (g.is_connected()) {
                res.raw_connected++;
                auto cr = check_small_k_colorable(g, 20);
                (void)cr;
            }
            return;
        }
        int need = 4 - g.deg[u];
        int avail[MAX_SMALL_N], acnt = 0;
        for (int v = u + 1; v < n; ++v) if (g.deg[v] < 4) avail[acnt++] = v;
        if (acnt < need) return;
        if (u == 0) {
            for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
            self(self, 1);
            for (int v = 1; v <= 4; ++v) g.remove_edge(0, v);
            return;
        }
        auto choose = [&](auto&& cself, int idx, int rem) -> void {
            if (stop) return;
            if (rem == 0) {
                int rv = 0;
                for (int w = u + 1; w < n; ++w) if (g.deg[w] < 4) rv++;
                for (int w = u + 1; w < n; ++w) if (g.deg[w] < 4 && 4 - g.deg[w] > rv - 1) return;
                self(self, u + 1);
                return;
            }
            if (acnt - idx < rem) return;
            int v = avail[idx];
            bool skip = false;
            if (u == 1) {
                if (v >= 3 && v <= 4 && !g.has_edge(1, v - 1)) skip = true;
                if (v >= 6 && !g.has_edge(1, v - 1)) skip = true;
            }
            if (!skip) {
                g.add_edge(u, v);
                cself(cself, idx + 1, rem - 1);
                g.remove_edge(u, v);
            }
            cself(cself, idx + 1, rem);
        };
        choose(choose, 0, need);
    };
    bt(bt, 0);
    res.sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

// ============================================================================
// 2. Constrained Isomorphism-Free Search (single-threaded apples-to-apples)
// ============================================================================
struct ConstrainedBenchResult {
    uint64_t raw_leaves = 0;
    uint64_t unique_eligible = 0;
    double sec = 0.0;
};

static void constrained_bt(SmallGraph& g, int u, uint32_t in_tri, bool no_tri, bool max1_tri,
                           ConstrainedBenchResult& res,
                           std::unordered_set<CanonKey, CanonKey::Hash>& seen) {
    int n = g.n;
    while (u < n && g.deg[u] == 4) u++;
    if (u == n) {
        res.raw_leaves++;
        if (!g.is_connected()) return;
        if (!is_essentially_5_edge_connected(g)) return;
        CanonKey ck = Canonicalizer::canonical_key(g);
        if (!seen.insert(ck).second) return;
        res.unique_eligible++;
        auto cr = check_small_k_colorable(g, 20);
        (void)cr;
        return;
    }
    int need = 4 - g.deg[u];
    int avail[MAX_SMALL_N], acnt = 0;
    for (int v = u + 1; v < n; ++v) if (g.deg[v] < 4) avail[acnt++] = v;
    if (acnt < need) return;
    uint32_t snap[MAX_SMALL_N];
    for (int i = 0; i < acnt; ++i) snap[i] = g.adj[avail[i]];
    uint32_t chosen = 0;

    auto choose = [&](auto&& self, int idx, int rem, uint32_t cur_tri) -> void {
        if (rem == 0) {
            int rv = 0, sr = 0;
            for (int w = u + 1; w < n; ++w) {
                int d = 4 - g.deg[w];
                if (d > 0) { rv++; sr += d; }
            }
            if (sr & 1) return;
            for (int w = u + 1; w < n; ++w) if (4 - g.deg[w] > 0 && 4 - g.deg[w] > rv - 1) return;
            constrained_bt(g, u + 1, cur_tri, no_tri, max1_tri, res, seen);
            return;
        }
        if (acnt - idx < rem) return;
        int v = avail[idx];
        bool skip = false;
        for (int j = idx - 1; j >= 0; --j) {
            if (snap[j] == snap[idx]) {
                if (!((chosen >> j) & 1u)) skip = true;
                break;
            }
        }
        if (!skip) {
            uint32_t common = g.adj[u] & g.adj[v];
            bool ok = true;
            if (no_tri && common) ok = false;
            if (ok && max1_tri && common) {
                if (__builtin_popcount(common) > 1 || (((1u << u) | (1u << v) | common) & cur_tri))
                    ok = false;
            }
            if (ok && can_add_edge_diamond_k23(g, u, v)) {
                uint32_t nt = cur_tri;
                if (max1_tri && common) nt |= (1u << u) | (1u << v) | common;
                g.add_edge(u, v);
                chosen |= (1u << idx);
                self(self, idx + 1, rem - 1, nt);
                chosen &= ~(1u << idx);
                g.remove_edge(u, v);
            }
        }
        self(self, idx + 1, rem, cur_tri);
    };
    choose(choose, 0, need, in_tri);
}

static ConstrainedBenchResult run_constrained_single_thread(int n) {
    auto t0 = std::chrono::steady_clock::now();
    ConstrainedBenchResult res;
    std::unordered_set<CanonKey, CanonKey::Hash> seen;

    if (n >= 10) {
        SmallGraph g(n);
        for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
        g.add_edge(1, 5); g.add_edge(1, 6); g.add_edge(1, 7);
        g.add_edge(2, 5); g.add_edge(2, 8); g.add_edge(2, 9);
        constrained_bt(g, 3, 0, true, false, res, seen);
    }
    if (n >= 11) {
        SmallGraph g(n);
        for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
        g.add_edge(1, 5); g.add_edge(1, 6); g.add_edge(1, 7);
        g.add_edge(2, 8); g.add_edge(2, 9); g.add_edge(2, 10);
        constrained_bt(g, 3, 0, true, false, res, seen);
    }
    if (n >= 9) {
        SmallGraph g(n);
        for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
        g.add_edge(1, 2);
        g.add_edge(1, 5); g.add_edge(1, 6);
        g.add_edge(2, 7); g.add_edge(2, 8);
        constrained_bt(g, 3, (1u << 0) | (1u << 1) | (1u << 2), false, true, res, seen);
    }
    if (n >= 9) {
        SmallGraph g(n);
        for (int v = 1; v <= 4; ++v) g.add_edge(0, v);
        g.add_edge(1, 2); g.add_edge(3, 4);
        g.add_edge(1, 5); g.add_edge(1, 6);
        g.add_edge(2, 7); g.add_edge(2, 8);
        constrained_bt(g, 3, 0, false, false, res, seen);
    }
    res.sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    return res;
}

int main() {
    // Known OEIS A006820 counts for connected 4-regular simple graphs
    const uint64_t oeis[17] = {
        0, 0, 0, 0, 0,
        1, 1, 2, 6, 16, 59, 265, 1544, 10778, 88168, 805491, 8037418
    };

    std::cout << "=== Phase 5 Head-to-Head Benchmark: Constrained vs Original Unconstrained (1 Thread) ===\n\n";
    std::cout << "| n | OEIS A006820 | Original Raw Conn | Orig Time (s) | Constrained Raw | Eligible Unique | Iso Reduction | Con Time (s) | Speedup (1T) |\n";
    std::cout << "|--:|-------------:|------------------:|--------------:|----------------:|----------------:|--------------:|-------------:|-------------:|\n";

    for (int n = 5; n <= 14; ++n) {
        OriginalBenchResult ob;
        if (n <= 12) {
            ob = run_original_unconstrained(n, 20.0);
        } else {
            ob.timed_out = true;
            ob.sec = 20.0;
        }
        ConstrainedBenchResult cb = run_constrained_single_thread(n);

        double red = 100.0 * (1.0 - (double)cb.unique_eligible / (double)oeis[n]);
        std::cout << "| " << std::setw(2) << n
                  << " | " << std::setw(12) << oeis[n]
                  << " | ";
        if (n <= 12 && !ob.timed_out) {
            std::cout << std::setw(17) << ob.raw_connected
                      << " | " << std::setw(13) << std::fixed << std::setprecision(4) << ob.sec;
        } else if (n == 12) {
            std::cout << std::setw(16) << ob.raw_connected << "+"
                      << " | " << std::setw(12) << ">20.0000";
        } else {
            std::cout << std::setw(17) << "infeasible"
                      << " | " << std::setw(13) << "infeasible";
        }
        std::cout << " | " << std::setw(15) << cb.raw_leaves
                  << " | " << std::setw(15) << cb.unique_eligible
                  << " | " << std::setw(12) << std::fixed << std::setprecision(2) << red << "%"
                  << " | " << std::setw(12) << std::fixed << std::setprecision(4) << cb.sec
                  << " | ";
        if (n <= 12 && cb.sec > 1e-6) {
            double sp = ob.sec / cb.sec;
            std::cout << (ob.timed_out ? ">" : "") << std::fixed << std::setprecision(1) << sp << "x";
        } else {
            std::cout << "N/A";
        }
        std::cout << " |\n" << std::flush;
    }
    return 0;
}
