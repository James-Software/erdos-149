"""
Test reducibility of K_{2,4} (Case 2) and K_{3,3} and K_3 at k = 20 colors!
In K_{2,4} Case 2:
We deleted {u_1,u_2,u_3,u_4,v_1,v_2} from G (which is K_4^- -free, so K_{2,4} is induced).
We have C_1 = C_2 = C_3 = C_4 = {15,16,17,18,19,20}, so x_1,y_1,...,x_4,y_4 are 8 distinct vertices.
Each edge e in X = {x_1 u_1, y_1 u_1, ..., x_4 u_4, y_4 u_4} has list A(e) subset [14] of size >= 5 + 3*d_X(e),
where d_X(e) is the number of edges in G between the outer endpoint w(e) and {x_j, y_j : j != i} (plus possibly y_i?
Wait: if x_i y_i in E(G), then |C_i| <= 5, contradicting |C_i| = 6! So x_i y_i NOT in E(G)!).
Also two edges e1, e2 in X conflict iff:
  - they belong to the same u_i (i.e. x_i u_i and y_i u_i), OR
  - their outer endpoints w(e1), w(e2) are adjacent in G.
Note also max degree of w(e) in G[{x_1..y_4}] is <= 3 (since w(e) is adjacent to u_i).
And if w(e1) w(e2) in E(G), then u_i w(e1) and u_j w(e2) conflict, AND d_X(e1) >= 1, d_X(e2) >= 1!
We want to know: Can X ALWAYS be properly list-colored using AT MOST 6 DISTINCT COLORS?!
(If X uses <= 6 colors, every edge in Y = {u_i v_j} retains >= 14 - 6 = 8 colors, so all 8 edges of Y color greedily!)
"""
import random
from itertools import combinations


def can_6_color_X(edges_between_groups, lists, max_colors_used=6):
    # 8 vertices: 0=(x1), 1=(y1), 2=(x2), 3=(y2), 4=(x3), 5=(y3), 6=(x4), 7=(y4)
    adj = [set() for _ in range(8)]
    for i in range(4):
        adj[2 * i].add(2 * i + 1)
        adj[2 * i + 1].add(2 * i)
    for u, v in edges_between_groups:
        adj[u].add(v)
        adj[v].add(u)

    # Backtracking: assign c[0..7] from lists[i] properly using at most max_colors_used distinct colors
    order = sorted(range(8), key=lambda i: (len(lists[i]), -len(adj[i])))
    col = [-1] * 8

    def dfs(idx, used_set):
        if len(used_set) > max_colors_used:
            return False
        if idx == 8:
            return True
        u = order[idx]
        forb = {col[v] for v in adj[u] if col[v] != -1}
        # Try already-used colors first!
        cands = [c for c in lists[u] if c not in forb]
        cands.sort(key=lambda c: 0 if c in used_set else 1)
        for c in cands:
            col[u] = c
            added = c not in used_set
            if added:
                used_set.add(c)
            if dfs(idx + 1, used_set):
                return True
            if added:
                used_set.remove(c)
            col[u] = -1
        return False

    return dfs(0, set())


def test_k24_adversarial():
    random.seed(7)
    # Test 1: Empty graph between groups (every pair from different u_i is nonadjacent!).
    # Can lists of size 5 in [14] avoid having a 6-coloring (i.e. avoid 2 disjoint matching pairs or a triple)?
    print("Testing K_{2,4} Case 2 with NO edges between outer vertices (all lists size 5 in [14])...")
    # Suppose we try to construct an adversarial list assignment!
    # For a 6-coloring to fail when all lists have size 5 in [14]:
    # Remember: each pair (2i, 2i+1) conflicts, so max independent set has size 4 (one from each group).
    # We need to pack 8 vertices into <= 6 colors, where each color class is an independent set (at most 1 per group).
    # So we just need EITHER:
    #   - a color appearing in >= 3 groups (uses 1 color for 3 edges, remaining 5 edges need <= 5 colors -> <= 6 total! Wait: need SDR on remaining 5, trivial since each has >= 4 colors left and 5 edges? Wait: if remaining 5 all have same 4 colors, then those 5 have an independent set of size >= 3 sharing colors, so <= 2 colors for them!!), OR
    #   - two distinct colors each appearing in >= 2 groups on vertex-disjoint pairs!
    # Wait: what is the MAXIMUM number of incidences of 8 sets of size 5 in [14]?
    # Sum of sizes = 40. With 14 colors: average multiplicity = 40/14 = 2.857!
    # Wait: could a color appear in BOTH x_i and y_i (same group)? YES! That doesn't allow sharing!
    # Even if every color appears in BOTH x_i and y_i of the same group, count DISTINCT groups per color!
    # For each group i, |A(x_i) U A(y_i)| >= 5 (at least 5 colors appear in group i!).
    # Sum over i=1..4 of |A(x_i) U A(y_i)| >= 20!
    # With 14 colors, sum >= 20 means at least 20 - 14 = 6 "extra" group-color incidences!
    # Wait: if each color appears in at most 2 groups, then AT LEAST 6 colors appear in 2 groups!
    # Wait: what if A(x_1)=A(y_1)={1,2,3,4,5}, A(x_2)=A(y_2)={1,2,3,4,5}, A(x_3)=A(y_3)={6,7,8,9,10}, A(x_4)=A(y_4)={11,12,13,14,1}?
    # Then color 1 is in groups 1, 2, 4 (3 groups -> 1 color covers 3 edges, leaving 5 edges with lists >= 4; and {2,3,4,5} covers group 1 & 2!).
    # Wait: what if A(x_1)=A(y_1)={1,2,3,4,5}, A(x_2)=A(y_2)={1,2,3,4,5}, A(x_3)=A(y_3)={6,7,8,9,10}, A(x_4)=A(y_4)={6,7,8,9,10}?
    # Then 1 covers (x1, x2), 2 covers (y1, y2), 6 covers (x3, x4), 7 covers (y3, y4) -> ONLY 4 COLORS!!
    # Let's test if ANY list assignment with |L_i| >= 5 in [14] fails 6-coloring when there are NO edges between groups!
    fails = 0
    for t in range(5000):
        # Try random AND structured lists
        if t < 1000:
            # Make x_i and y_i identical (worst case for distinct groups!)
            g_lists = [random.sample(range(14), 5) for _ in range(4)]
            lists = [g_lists[i // 2] for i in range(8)]
        else:
            lists = [random.sample(range(14), 5) for _ in range(8)]
        if not can_6_color_X([], lists, 6):
            fails += 1
            print("FAIL (empty):", lists)
            break
    print(f"  Empty inter-group graph: {fails} failures in 5000 trials")

    # Test 2: Graphs WITH edges between groups (max deg <= 3 per vertex, no edges inside a group, list size = 5 + 3*deg)
    print("Testing K_{2,4} Case 2 WITH edges between outer vertices (list size = min(14, 5 + 3*deg))...")
    fails_e = 0
    for t in range(5000):
        deg = [0] * 8
        eb = []
        # Add random inter-group edges up to deg 3
        pairs = [(u, v) for u in range(8) for v in range(u + 1, 8) if u // 2 != v // 2]
        random.shuffle(pairs)
        target_m = random.randint(1, 12)
        for u, v in pairs:
            if len(eb) >= target_m:
                break
            if deg[u] < 3 and deg[v] < 3:
                eb.append((u, v))
                deg[u] += 1
                deg[v] += 1
        # Adversarially pick lists of size min(14, 5 + 3*deg[u])
        lists = [random.sample(range(14), min(14, 5 + 3 * deg[u])) for u in range(8)]
        if not can_6_color_X(eb, lists, 6):
            fails_e += 1
            print("FAIL (with edges):", eb, lists)
            break
    print(f"  Random inter-group graphs: {fails_e} failures in 5000 trials")

    # Test 3: Extreme worst-case inter-group graphs:
    # Try K_{3,3} on 6 vertices + 2 isolated, or 3-regular graph on 8 vertices (all deg=3 -> list size = 14!!)!
    # WAIT: if deg[u] >= 3, then 5 + 3*3 = 14, so list is ALL OF [14]!!
    # What if deg[u] = 2 -> list size = 11!
    # What if deg[u] = 1 -> list size = 8!
    # What if ONLY 2 vertices have deg 3 and rest have deg 0?
    # What if 4 vertices form a K_4 (impossible if triangle-free, wait: even WITH triangles, K_4 has deg 3 -> lists = [14]!!)?
    # Let's check ALL possible 3-regular / dense / sparse inter-group graphs with adversarial worst-case list overlaps!
    print("Testing adversarial list assignments (identical lists within groups, minimal union)...")
    for trial in range(2000):
        deg = [0] * 8
        eb = []
        pairs = [(u, v) for u in range(8) for v in range(u + 1, 8) if u // 2 != v // 2]
        random.shuffle(pairs)
        target_m = random.randint(0, 12)
        for u, v in pairs:
            if len(eb) >= target_m:
                break
            if deg[u] < 3 and deg[v] < 3:
                eb.append((u, v))
                deg[u] += 1
                deg[v] += 1
        # Worst-case: give all deg-0 vertices small overlapping lists, e.g. [0..4] or [5..9] or [10..13,0]
        lists = []
        for u in range(8):
            sz = min(14, 5 + 3 * deg[u])
            if trial % 2 == 0:
                # Try to force disjoint lists across non-adjacent vertices!
                start = (u * 5) % 14
                lists.append([(start + k) % 14 for k in range(sz)])
            else:
                lists.append(list(range(sz)))
        if not can_6_color_X(eb, lists, 6):
            print("ADVERSARIAL FAIL:", eb, deg, lists)
            break
    else:
        print("  Adversarial tests: 0 failures in 2000 trials!")


if __name__ == "__main__":
    test_k24_adversarial()
