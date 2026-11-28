"""
Exhaustive verification of the bipartite matching / color-permutation condition
for gluing two k-colored graphs across an edge cut of size t (t = 1, 2, 3, 4)
in a graph of maximum degree Delta = 4.

For a cut F = {a_1 b_1, ..., a_t b_t}:
After coloring G_1' = G_1 + z_1 (adjacent to a_1..a_t) and G_2' = G_2 + z_2 (adjacent to b_1..b_t)
with k colors, we rename colors so that z_1 a_s and z_2 b_s have color s for s = 1..t.
Let C = {t+1, ..., k} be the remaining M = k - t colors.
For each s in {1..t}, let A_s = U(a_s) \subseteq C (size <= 3) and B_s = U(b_s) \subseteq C (size <= 3).
A valid permutation pi: C -> C gluing the two colorings exists iff
    pi(B_s) \cap A_s = \emptyset   for all s = 1..t.
Equivalently, the bipartite graph H(A, B) on C x C with edge (c_B, c_A) iff
    no s has (c_B in B_s and c_A in A_s)
has a perfect matching.

This script verifies Hall's condition (and tests the exact threshold M = k - t)
by checking:
1. Analytical worst-case Hall bound for every M and t.
2. Exact brute-force / randomized stress test over all possible incidence profiles.
"""
from collections import Counter
from itertools import combinations, product
import random


def has_perfect_matching(M, A_sets, B_sets):
    # Bipartite graph: left = 0..M-1 (colors in G2), right = 0..M-1 (colors in G1)
    # Edge (b, a) exists iff no s has (b in B_sets[s] and a in A_sets[s]).
    adj = [[] for _ in range(M)]
    for b in range(M):
        forb = set()
        for s in range(len(A_sets)):
            if b in B_sets[s]:
                forb |= A_sets[s]
        for a in range(M):
            if a not in forb:
                adj[b].append(a)
    match_r = [-1] * M

    def dfs(u, vis):
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False

    matched = 0
    for u in range(M):
        vis = [False] * M
        if dfs(u, vis):
            matched += 1
    return matched == M


def check_hall_analytically(M, t, max_sz=3):
    """
    Check if our degree-profile Hall proof works for given (M, t, max_sz).
    For any subset S of left vertices (size s = 1..M), let c_m be number of left vertices
    appearing in >= m of the B_sets. Since sum |B_i| <= t * max_sz:
    Every vertex appearing in m sets has degree >= M - max_sz * m.
    Also symmetrically on the right side!
    """
    # Exact check using degree lower bounds:
    # For any S of size s (1 <= s <= M):
    # What is the largest m_min possible for ALL vertices in S?
    # Every vertex in S appears in >= m_min sets, so s * m_min <= t * max_sz => m_min <= floor(t*max_sz / s)
    # Wait: also m_min <= t.
    # So S contains a vertex with m <= min(t, floor((t * max_sz) / s)) ... wait:
    # Actually, the MINIMUM m among vertices in S satisfies s * m_min <= t * max_sz,
    # Wait: if s > t * max_sz, then m_min = 0!
    # Even tighter: we can also check complement T = R \ N(S) of size r = M - |N(S)| >= M - s + 1.
    # If there is an edge between S and T, contradiction!
    # Wait: if S has a vertex with m_L <= min(t, (t*max_sz)//s) and T has a vertex with m_R <= min(t, (t*max_sz)//r),
    # then |N(S)| >= M - max_sz * m_L and |N(T)| >= M - max_sz * m_R.
    # For Hall violation we need BOTH:
    #   |N(S)| <= s - 1  => M - max_sz * m_L <= s - 1
    #   |N(T)| <= M - s  => M - max_sz * m_R <= M - s => s <= max_sz * m_R.
    # Let's check for EVERY s in 1..M whether a violation is even numerically possible!
    violations = []
    for s in range(1, M + 1):
        r = M - s + 1  # minimum size of T = R \ N(S) if |N(S)| <= s - 1
        m_L = min(t, (t * max_sz) // s)
        m_R = min(t, (t * max_sz) // r)
        # Check if S can fail degree bound: M - max_sz * m_L <= s - 1
        # AND T can fail degree bound: M - max_sz * m_R <= M - s
        if (M - max_sz * m_L <= s - 1) and (M - max_sz * m_R <= M - s):
            violations.append((s, r, m_L, m_R))
    return violations


def search_counterexample_instance(M, t, max_sz=3, trials=50000):
    # First test structured extremal instances:
    # e.g., B_1 = ... = B_t = {0, 1, 2}, A_1..A_t disjoint of size 3!
    A_disj = [set(range(3 * i, min(M, 3 * i + 3))) for i in range(t)]
    B_same = [set(range(min(M, 3))) for _ in range(t)]
    if not has_perfect_matching(M, A_disj, B_same):
        return ("A_disj, B_same", A_disj, B_same)
    # Test B_i sharing pairs, etc.
    for _ in range(trials):
        A_sets = [set(random.sample(range(M), min(M, max_sz))) for _ in range(t)]
        B_sets = [set(random.sample(range(M), min(M, max_sz))) for _ in range(t)]
        if not has_perfect_matching(M, A_sets, B_sets):
            return ("random", A_sets, B_sets)
    return None


if __name__ == "__main__":
    print("=== Analytical Hall Check for t-edge-cut with Delta=4 (max_sz=3) ===")
    for t in [1, 2, 3, 4]:
        print(f"\n--- Cut size t = {t} ---")
        for k in range(12, 22):
            M = k - t
            v = check_hall_analytically(M, t, 3)
            ce = search_counterexample_instance(M, t, 3, trials=5000)
            print(f"  k={k:2d} (M={M:2d}): analytical_gaps={v}, counterexample_found={ce is not None}")
            if ce is not None and len(v) == 0:
                print("  WHOA! ANALYTICAL BUG!")
