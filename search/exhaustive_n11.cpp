#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <queue>
#include <random>
#include <string>
#include <utility>
#include <vector>

using namespace std;

static constexpr int MAXM = 128;
static constexpr int K = 20;

struct BitSet128 {
    uint64_t w[2] = {0, 0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool any() const { return (w[0] | w[1]) != 0; }
    inline int count() const { return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]); }
    inline int find_first() const {
        if (w[0]) return __builtin_ctzll(w[0]);
        if (w[1]) return 64 + __builtin_ctzll(w[1]);
        return MAXM;
    }
    inline int find_next(int i) const {
        int next = i + 1;
        if (next >= MAXM) return MAXM;
        int k = next >> 6;
        uint64_t cur = w[k] & (~0ULL << (next & 63));
        if (cur) return (k << 6) + __builtin_ctzll(cur);
        if (k == 0 && w[1]) return 64 + __builtin_ctzll(w[1]);
        return MAXM;
    }
    inline BitSet128 operator&(const BitSet128& o) const { return {{w[0] & o.w[0], w[1] & o.w[1]}}; }
    inline BitSet128& operator&=(const BitSet128& o) { w[0] &= o.w[0]; w[1] &= o.w[1]; return *this; }
};

struct FastVerifier {
    int n;
    int deg[16];
    uint16_t adj_mask[16];
    long long conn = 0, non20 = 0, dsatur_gt20 = 0;
    int max_md = 0;
    int max_exact_chi = 0;
    long long exact_chi20_count = 0;
    mt19937_64 rng{99991ULL};
    bool compute_exact_chi_if_ge19 = false;

    // Fast inline DSATUR directly on edge list (m <= 24 for n <= 12)
    inline int check_graph(const uint16_t* am) {
        pair<int, int> edges[32];
        int m = 0;
        for (int i = 0; i < n; ++i) {
            uint16_t nb = am[i] >> (i + 1);
            int j = i + 1;
            while (nb) {
                int tz = __builtin_ctz(nb);
                j += tz;
                edges[m++] = {i, j};
                nb >>= (tz + 1);
                j++;
            }
        }
        // Build 32-bit conflict adjacency (since m <= 24 for n <= 12!)
        uint32_t cadj[32];
        int cdeg[32];
        for (int i = 0; i < m; ++i) cadj[i] = 0;
        for (int i = 0; i < m; ++i) {
            int u1 = edges[i].first, v1 = edges[i].second;
            uint16_t touch1 = am[u1] | am[v1] | (1u << u1) | (1u << v1);
            for (int j = i + 1; j < m; ++j) {
                int u2 = edges[j].first, v2 = edges[j].second;
                if (touch1 & ((1u << u2) | (1u << v2))) {
                    cadj[i] |= (1u << j);
                    cadj[j] |= (1u << i);
                }
            }
        }
        for (int i = 0; i < m; ++i) cdeg[i] = __builtin_popcount(cadj[i]);

        // DSATUR greedy
        int col[32];
        uint32_t used[32];
        int sat[32];
        for (int i = 0; i < m; ++i) { col[i] = -1; used[i] = 0; sat[i] = 0; }
        int max_c = 0;
        for (int step = 0; step < m; ++step) {
            int best = -1, bs = -1, bd = -1;
            for (int i = 0; i < m; ++i) {
                if (col[i] != -1) continue;
                if (sat[i] > bs || (sat[i] == bs && cdeg[i] > bd)) {
                    best = i; bs = sat[i]; bd = cdeg[i];
                }
            }
            int c = __builtin_ctz(~used[best]);
            col[best] = c;
            if (c + 1 > max_c) max_c = c + 1;
            uint32_t nb = cadj[best];
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                if (col[v] == -1 && !(used[v] & (1u << c))) {
                    used[v] |= (1u << c);
                    sat[v]++;
                }
            }
        }
        if (max_c > max_md) max_md = max_c;

        // Verify DSATUR coloring directly if <= 20
        if (max_c <= K) {
            for (int i = 0; i < m; ++i) {
                uint32_t nb = cadj[i];
                while (nb) {
                    int j = __builtin_ctz(nb);
                    nb &= nb - 1;
                    if (col[i] == col[j]) { cerr << "BUG!\n"; exit(1); }
                }
            }
            return max_c;
        }

        // Exact solver if DSATUR > 20!
        dsatur_gt20++;
        uint32_t avail[32];
        for (int i = 0; i < m; ++i) { col[i] = -1; avail[i] = (1u << K) - 1; }
        auto dfs = [&](auto&& self, int rem, int used_c) -> bool {
            if (rem == 0) return true;
            int best = -1, bc = 99, bd = -1;
            for (int i = 0; i < m; ++i) {
                if (col[i] != -1) continue;
                int cnt = __builtin_popcount(avail[i]);
                if (cnt == 0) return false;
                if (cnt < bc || (cnt == bc && cdeg[i] > bd)) {
                    bc = cnt; best = i; bd = cdeg[i];
                    if (cnt == 1) break;
                }
            }
            uint32_t mask = avail[best];
            int lim = min(K, used_c + 1);
            for (int c = 0; c < lim; ++c) {
                if (!(mask & (1u << c))) continue;
                col[best] = c;
                uint32_t saved[32];
                int sc = 0;
                bool ok = true;
                uint32_t nb = cadj[best];
                while (nb) {
                    int v = __builtin_ctz(nb);
                    nb &= nb - 1;
                    if (col[v] == -1 && (avail[v] & (1u << c))) {
                        avail[v] &= ~(1u << c);
                        saved[sc++] = v;
                        if (avail[v] == 0) { ok = false; break; }
                    }
                }
                if (ok && self(self, rem - 1, max(used_c, c + 1))) return true;
                for (int k = 0; k < sc; ++k) avail[saved[k]] |= (1u << c);
                col[best] = -1;
            }
            return false;
        };
        if (dfs(dfs, m, 0)) {
            return K;
        }
        non20++;
        cout << "!!! COUNTEREXAMPLE AT n=" << n << " !!! Edges:";
        for (int i = 0; i < m; ++i) cout << " (" << edges[i].first << "," << edges[i].second << ")";
        cout << "\n" << flush;
        return 21;
    }

    void backtrack(int u) {
        while (u < n && deg[u] == 4) u++;
        if (u == n) {
            uint16_t vis = 1; int q[16], qh = 0, qt = 0; q[qt++] = 0;
            while (qh < qt) {
                int x = q[qh++];
                uint16_t nb = adj_mask[x] & ~vis;
                while (nb) { int y = __builtin_ctz(nb); nb &= nb - 1; vis |= (1u << y); q[qt++] = y; }
            }
            if (qt != n) return;
            conn++;
            check_graph(adj_mask);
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
        auto t0 = chrono::steady_clock::now();
        n = n_;
        memset(deg, 0, sizeof(deg));
        memset(adj_mask, 0, sizeof(adj_mask));
        conn = non20 = dsatur_gt20 = max_md = 0;
        backtrack(0);
        auto t1 = chrono::steady_clock::now();
        cout << "[EXACT 0-loss n=" << setw(2) << n << "] conn_verified=" << setw(9) << conn
             << ", max_dsatur=" << setw(2) << max_md
             << ", dsatur>20=" << dsatur_gt20
             << ", non20=" << non20
             << " (" << fixed << setprecision(2) << chrono::duration<double>(t1 - t0).count() << "s)\n" << flush;
    }
};

int main() {
    FastVerifier fv;
    for (int n = 5; n <= 11; ++n) fv.run(n);
    return 0;
}
