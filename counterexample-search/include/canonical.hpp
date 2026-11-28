#pragma once

#include "graph.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>

namespace erdos149 {

// Exact lower-triangular canonical certificate for SmallGraph (n <= 32).
// Two SmallGraphs g1, g2 of the same order n satisfy canonical_key(g1) == canonical_key(g2)
// IF AND ONLY IF g1 and g2 are isomorphic.
struct CanonKey {
    int n = 0;
    std::array<uint32_t, MAX_SMALL_N> row = {};  // row[i] has bit j < i set iff edge(lab[i], lab[j])

    bool operator==(const CanonKey& o) const {
        if (n != o.n) return false;
        return std::memcmp(row.data(), o.row.data(), n * sizeof(uint32_t)) == 0;
    }

    bool operator<(const CanonKey& o) const {
        if (n != o.n) return n < o.n;
        for (int i = 0; i < n; ++i) {
            if (row[i] != o.row[i]) return row[i] < o.row[i];
        }
        return false;
    }

    // 128-bit collision-free-style fast hash for hash tables (verified with exact ==)
    struct Hash {
        size_t operator()(const CanonKey& k) const {
            uint64_t h = 14695981039346656037ULL ^ (uint64_t)k.n;
            for (int i = 0; i < k.n; ++i) {
                h ^= (uint64_t)k.row[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
                h *= 1099511628211ULL;
            }
            return (size_t)h;
        }
    };
};

// McKay-style individualization-refinement canonical labeling engine for SmallGraph.
class Canonicalizer {
   public:
    static CanonKey canonical_key(const SmallGraph& g, std::array<int, MAX_SMALL_N>* out_lab = nullptr) {
        Canonicalizer cz(g);
        cz.run();
        if (out_lab) *out_lab = cz.best_lab;
        return cz.best_key;
    }

   private:
    const SmallGraph& g;
    int n;
    bool have_best = false;
    CanonKey best_key;
    std::array<int, MAX_SMALL_N> best_lab = {};
    std::vector<std::array<int, MAX_SMALL_N>> auts;  // discovered automorphisms (mapping v -> g(v))
    int branch_v[MAX_SMALL_N] = {};

    explicit Canonicalizer(const SmallGraph& g_) : g(g_), n(g_.n) {
        best_key.n = n;
        auts.reserve(64);
    }

    struct Partition {
        int lab[MAX_SMALL_N];
        int ptn[MAX_SMALL_N];  // ptn[i] == 0 means cell ends at i; >0 means continues
    };

    // Equitable refinement (1-WL / color refinement) preserving cell ordering canonically.
    // Returns index of first non-singleton cell, or n if discrete.
    int refine(Partition& p, uint32_t active_starts_mask) const {
        // Worklist of cell start indices stored in a bitmask (n <= 32).
        uint32_t work = active_starts_mask;
        int deg_val[MAX_SMALL_N];
        int bucket_cnt[MAX_SMALL_N + 1];
        int bucket_pos[MAX_SMALL_N + 1];
        int tmp[MAX_SMALL_N];

        while (work) {
            int ws = __builtin_ctz(work);
            work &= work - 1;

            // Build bitmask of cell starting at ws
            uint32_t wmask = 0;
            int wi = ws;
            while (true) {
                wmask |= (1u << p.lab[wi]);
                if (p.ptn[wi] == 0) break;
                wi++;
            }

            // Refine every non-trivial cell against wmask
            int i = 0;
            while (i < n) {
                int j = i;
                while (p.ptn[j] > 0) j++;
                int len = j - i + 1;
                if (len > 1) {
                    int min_d = n + 1, max_d = -1;
                    for (int k = i; k <= j; ++k) {
                        int d = __builtin_popcount(g.adj[p.lab[k]] & wmask);
                        deg_val[k] = d;
                        if (d < min_d) min_d = d;
                        if (d > max_d) max_d = d;
                    }
                    if (min_d < max_d) {
                        for (int d = min_d; d <= max_d; ++d) bucket_cnt[d] = 0;
                        for (int k = i; k <= j; ++k) bucket_cnt[deg_val[k]]++;
                        int pos = i;
                        for (int d = min_d; d <= max_d; ++d) {
                            bucket_pos[d] = pos;
                            pos += bucket_cnt[d];
                        }
                        for (int k = i; k <= j; ++k) {
                            tmp[bucket_pos[deg_val[k]]++] = p.lab[k];
                        }
                        for (int k = i; k <= j; ++k) p.lab[k] = tmp[k];

                        // Mark subcell boundaries & push to worklist (Hopcroft rule if cell not in work)
                        bool was_in_work = (work >> i) & 1u;
                        int largest_start = -1, largest_sz = -1;
                        int cur = i;
                        for (int d = min_d; d <= max_d; ++d) {
                            int sz = bucket_cnt[d];
                            if (sz == 0) continue;
                            for (int k = cur; k < cur + sz - 1; ++k) p.ptn[k] = 1;
                            p.ptn[cur + sz - 1] = 0;
                            if (sz > largest_sz) {
                                largest_sz = sz;
                                largest_start = cur;
                            }
                            cur += sz;
                        }
                        cur = i;
                        for (int d = min_d; d <= max_d; ++d) {
                            int sz = bucket_cnt[d];
                            if (sz == 0) continue;
                            if (was_in_work || cur != largest_start) {
                                work |= (1u << cur);
                            }
                            cur += sz;
                        }
                    }
                }
                i = j + 1;
            }
        }

        // Return start of first non-singleton cell, or n if discrete
        for (int i = 0; i < n; ++i) {
            if (p.ptn[i] > 0) return i;
        }
        return n;
    }

    // Compare finalized singleton prefix [0..prefix_len-1] against best_key.
    // Returns: -1 if strictly better, 0 if equal so far, +1 if strictly worse.
    int compare_prefix(const Partition& p, int prefix_len) const {
        if (!have_best) return -1;
        for (int i = 0; i < prefix_len; ++i) {
            uint32_t r = 0;
            uint32_t au = g.adj[p.lab[i]];
            for (int j = 0; j < i; ++j) {
                if ((au >> p.lab[j]) & 1u) r |= (1u << j);
            }
            if (r != best_key.row[i]) return (r < best_key.row[i]) ? -1 : 1;
        }
        return 0;
    }

    void search(Partition p, uint32_t active_mask, int depth) {
        int first_non_sing = refine(p, active_mask);

        if (have_best) {
            int cmp = compare_prefix(p, first_non_sing);
            if (cmp > 0) return;  // Strictly worse on finalized prefix -> prune!
        }

        if (first_non_sing == n) {
            // Discrete leaf!
            CanonKey k;
            k.n = n;
            for (int i = 0; i < n; ++i) {
                uint32_t r = 0;
                uint32_t au = g.adj[p.lab[i]];
                for (int j = 0; j < i; ++j) {
                    if ((au >> p.lab[j]) & 1u) r |= (1u << j);
                }
                k.row[i] = r;
            }
            if (!have_best || k < best_key) {
                have_best = true;
                best_key = k;
                for (int i = 0; i < n; ++i) best_lab[i] = p.lab[i];
                auts.clear();
            } else if (k == best_key && auts.size() < 64) {
                // Record automorphism mapping best_lab[i] -> p.lab[i]
                std::array<int, MAX_SMALL_N> aut = {};
                for (int i = 0; i < n; ++i) aut[best_lab[i]] = p.lab[i];
                auts.push_back(aut);
            }
            return;
        }

        // Choose canonical target cell: smallest non-trivial cell (tie-break: first index)
        int target_start = -1, target_end = -1, best_len = n + 1;
        int i = first_non_sing;
        while (i < n) {
            int j = i;
            while (p.ptn[j] > 0) j++;
            int len = j - i + 1;
            if (len > 1 && len < best_len) {
                best_len = len;
                target_start = i;
                target_end = j;
                if (len == 2) break;
            }
            i = j + 1;
        }

        // Copy vertices in target cell
        int cands[MAX_SMALL_N];
        int ccnt = 0;
        for (int k = target_start; k <= target_end; ++k) cands[ccnt++] = p.lab[k];

        uint32_t tried_mask = 0;
        for (int ci = 0; ci < ccnt; ++ci) {
            int v = cands[ci];

            // Orbit pruning: if some discovered automorphism fixes branch_v[0..depth-1]
            // and maps an already-tried vertex u in this cell to v (or v to u), skip v!
            bool equivalent = false;
            for (const auto& aut : auts) {
                bool fixes_anc = true;
                for (int d = 0; d < depth; ++d) {
                    if (aut[branch_v[d]] != branch_v[d]) {
                        fixes_anc = false;
                        break;
                    }
                }
                if (!fixes_anc) continue;
                // Check if aut maps any already-tried vertex to v, or maps v to an already-tried vertex
                if ((tried_mask >> aut[v]) & 1u) {
                    equivalent = true;
                    break;
                }
                uint32_t tm = tried_mask;
                while (tm) {
                    int u = __builtin_ctz(tm);
                    tm &= tm - 1;
                    if (aut[u] == v) {
                        equivalent = true;
                        break;
                    }
                }
                if (equivalent) break;
            }
            if (equivalent) continue;

            // Individualize v at position target_start (splitting [target_start..target_end] into {v} | rest)
            Partition child = p;
            int pos = target_start;
            while (child.lab[pos] != v) pos++;
            std::swap(child.lab[target_start], child.lab[pos]);
            child.ptn[target_start] = 0;
            // Ensure rest of cell stays intact
            for (int k = target_start + 1; k < target_end; ++k) child.ptn[k] = 1;
            child.ptn[target_end] = 0;

            branch_v[depth] = v;
            search(child, 1u << target_start, depth + 1);
            tried_mask |= (1u << v);
        }
    }

    void run() {
        Partition init;
        for (int i = 0; i < n; ++i) {
            init.lab[i] = i;
            init.ptn[i] = (i + 1 < n) ? 1 : 0;
        }
        // Initial refinement from the single cell {0..n-1} splits by degree and 1-WL colors.
        search(init, 1u << 0, 0);
    }
};

}  // namespace erdos149
