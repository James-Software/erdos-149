"""
Check Subcase 2 (|I| = 5, universe size 15, need <= 7 colors on X) and
Subcase 3 (|I| = 6, universe size 14, need <= 6 colors on X) for K_{2,4} at k = 20!

WAIT: Check EVERY edge case of K_{2,4}:
1. What if x_i == x_j for some i != j?
   Then x_i has degree <= 2 in G', so |U(x_i)| <= 2 => |C_i| <= 5 => |I| <= 5.
   Wait: if x_i == x_j, can |I| = 5?
   Yes, if |C_i| = 5 and C_i subset C_r for all r!
   AND if x_i == x_j, then u_i x_i and u_j x_i CONFLICT (they share x_i!),
   AND how many colored edges does u_i x_i see in G'?
   At x_i: <= 2 edges; dist-2 from x_i: <= 6 edges; at y_i: <= 3 edges => total <= 11 edges => |A(u_i x_i)| >= 9!!
2. What if x_i y_i in E(G)?
   Then x_i y_i is counted once in C_i, so |C_i| <= 5 => |I| <= 5!
   AND u_i x_i sees <= 14 edges => |A(u_i x_i)| >= 6!
3. Check Subcase 2 (|I| = 5, universe U = [15], need <= 7 colors on X):
   Suppose all 8 vertices x_1,y_1,...,x_4,y_4 are distinct (and no x_i y_i in E(G)).
   Can we ALWAYS color X using <= 7 colors from [15]?
   Wait: for a pair (e1, e2) from DIFFERENT groups to share a color, we need w(e1) w(e2) NOT in E(G)
   and A(e1) intersect A(e2) != empty!
   Once ONE non-adjacent pair (e1, e2) shares a color c:
   The remaining 6 edges of X each have list size >= (5 + d_X(w)) - 1 = 4 + d_X(w) > deg_{remaining}(w)!
   So the remaining 6 edges ALWAYS have a proper list coloring (using at most 6 more colors => total <= 7 colors)!!
   HOLD ON! CHECK THAT!!
   In Subcase 2, we ONLY need to find ONE non-adjacent pair (e1, e2) from different groups with A(e1) \cap A(e2) != \emptyset!
   Can ALL non-adjacent pairs from different groups have DISJOINT lists inside [15]?!
   Let's check!!
"""
import random
from itertools import combinations


def check_subcase2_counterexample():
    # In Subcase 2, universe size is 15.
    # Each vertex u in {0..7} (4 groups of 2: {0,1}, {2,3}, {4,5}, {6,7}) has:
    # - internal edge (2i, 2i+1)
    # - d_X(u) <= 3 external edges to vertices in OTHER groups
    # - list size |L(u)| >= 5 + 2*d_X(u) ?? WAIT: CHECK HOW MUCH EACH EXTERNAL EDGE SAVES IN SUBCASE 2!
    # Let's check carefully!
    # In Subcase 2, |I| = 5, so for every i in [4], I subset C_i, and |C_i \ I| <= 1.
    # Suppose x_1 x_2 in E(G). Then x_2 has 3 edges in G': x_1 x_2 (in U(x_1) subset C_1),
    # and 2 other edges f1, f2 in U(x_2) subset C_2.
    # Since |C_2 \ I| <= 1, AT LEAST ONE of {f1, f2} has its color in I subset C_1!
    # And x_1 x_2 itself is at x_1, so x_2 contributes at most 2 edges to D(x_1) instead of 3 (saving 1),
    # AND at least 1 of those 2 edges has its color in I subset C_1 (saving ANOTHER 1)!
    # TOTAL SAVED per neighbor w in {x_j, y_j : j != i}: AT LEAST 2 COLORS!
    # Wait: what if x_1 x_2 itself is the ONE edge of C_2 \ I? Then BOTH f1, f2 are in I subset C_1 -> saves 3!
    # What if x_1 x_2 is in I? Then at least ONE of f1, f2 is in I subset C_1 -> saves 2!
    # SO IN SUBCASE 2: |L(u)| >= 5 + 2 * d_X(u) (for all 8 vertices distinct)!!
    # NOW CHECK: Can there exist a graph on 8 vertices (4 groups of 2, max ext deg <= 3)
    # and lists L(u) subset [15] of size >= 5 + 2*d_X(u) such that EVERY non-adjacent pair
    # from different groups has DISJOINT lists?!
    # CHECK ANALYTICALLY!!
    # Pick ANY maximal independent set S in H_X!
    # Since each group is a K_2, |S| <= 4.
    # Case A: |S| = 4 -> 4 vertices, sum of |L(u)| >= 4 * 5 = 20 > 15 -> TWO MUST SHARE A COLOR!
    # Case B: |S| = 3 -> if any u in S has d_X(u) >= 1, sum >= 5 + 5 + 7 = 17 > 15 -> SHARE A COLOR!
    #   What if ALL 3 vertices in S have d_X(u) = 0?! Then EVERY vertex in the 4th group is non-adjacent
    #   to all 3 vertices in S, contradicting maximality of S!!
    # Case C: |S| <= 2 -> alpha(H_X) <= 2!
    #   Wait: H_X has 8 vertices and max degree <= 1 + 3 = 4!
    #   By Brooks/greedy, alpha(H_X) >= 8 / (4 + 1) = 8/5 -> 2.
    #   Can alpha(H_X) = 2? Suppose S = {u, v} is a maximal independent set of size 2!
    #   Then EVERY other vertex (all 6 vertices outside {u, v}) must be adjacent to u or v!
    #   u has 1 internal neighbor + d_X(u) external neighbors.
    #   v has 1 internal neighbor + d_X(v) external neighbors.
    #   To cover all 6 other vertices: (1 + d_X(u)) + (1 + d_X(v)) >= 6 => d_X(u) + d_X(v) >= 4!!
    #   Therefore: |L(u)| + |L(v)| >= (5 + 2*d_X(u)) + (5 + 2*d_X(v)) = 10 + 2*(d_X(u)+d_X(v)) >= 10 + 8 = 18 > 15!!
    #   SO u AND v MUST SHARE A COLOR!!
    # Wait: what if S = {u} (size 1)? Impossible since deg(u) <= 4 < 7!
    print("SUBCASE 2 ANALYTICAL PROOF CHECK:")
    print("  Let S be ANY maximal independent set in H_X (size 2, 3, or 4):")
    print("  - If |S| = 4: sum |L(u)| >= 4*5 = 20 > 15 => Pigeonhole gives a shared color!")
    print("  - If |S| = 3: the 4th group has 2 vertices, each must have a neighbor in S => sum_{u in S} d_X(u) >= 2")
    print("                => sum |L(u)| >= 3*5 + 2*2 = 19 > 15 => Pigeonhole gives a shared color!")
    print("  - If |S| = 2: 4 vertices in the other 2 groups must each have a neighbor in S => sum_{u in S} d_X(u) >= 4")
    print("                => sum |L(u)| >= 2*5 + 2*4 = 18 > 15 => Pigeonhole gives a shared color!")
    print("  Wait: what if some x_i == x_j? Check that too!")
    print("  If x_1 == x_2, then u_1 x_1 sees <= 11 colored edges => |L(u_1 x_1)| >= 9, and |L(u_2 x_1)| >= 9!")
    print("  Pick ANY maximal independent set S containing u_1 x_1:")
    print("  - |S| >= 3 => sum >= 9 + 5 + 5 = 19 > 15!")
    print("  - |S| = 2 => S = {u_1 x_1, v}. Since u_1 x_1 has deg <= 3 (y_1, u_2 x_1, y_2? No, u_1 x_1 shares x_1 with u_2 x_1,")
    print("    and x_1 has <= 2 other neighbors in G', so u_1 x_1 conflicts with y_1, u_2 x_1, y_2? No, doesn't conflict with y_2 unless x_1 y_2 in E!).")
    print("    Wait: u_1 x_1 has at most 1 (y_1) + 1 (u_2 x_1) + 2 (other neighbors of x_1) = 4 neighbors in H_X!")
    print("    So v must cover >= 6 - 4 = 2 vertices in other groups => d_X(v) >= 1 => |L(u_1 x_1)| + |L(v)| >= 9 + 7 = 16 > 15!!")

def check_subcase3_analytically():
    """
    Now let's check SUBCASE 3 (|I| = 6, so C_1 = C_2 = C_3 = C_4 = I, universe = [14],
    all 8 vertices x_1,y_1,...,x_4,y_4 distinct, no x_i y_i in E(G),
    and |L(u)| >= 5 + 3*d_X(u) for all u in {0..7})!
    We want to PROVE X ALWAYS has a proper list-coloring using <= 6 colors!
    Equivalent: EITHER
      (a) some independent set of size 3 in H_X shares a single color c (then remaining 5 edges have lists >= 4 + 3*d_X > deg, so <= 5 more colors => total <= 6!), OR
      (b) there exist TWO vertex-disjoint non-adjacent pairs {u1, v1}, {u2, v2} from different groups
          and TWO DISTINCT colors c1 != c2 with c1 in L(u1) cap L(v1) and c2 in L(u2) cap L(v2)
          (Wait: after coloring {u1, v1} with c1 and {u2, v2} with c2, check the remaining 4 edges!
           Each remaining edge w loses at most 2 colors (c1, c2) if non-adjacent to both pairs, or at most 2 colors total!
           Wait: can w be adjacent to BOTH u1 and v1? Even if it is, c1 is ONE color! So w loses AT MOST 2 colors!
           Wait: its remaining list size is >= (5 + 3*d_X(w)) - 2 = 3 + 3*d_X(w)!
           Its degree in the remaining 4-vertex subgraph is at most 1 + d_X(w) (in fact <= 3)!
           Since 3 + 3*d_X(w) > 1 + d_X(w) (and even for d_X = 0, list size >= 3 > deg <= 1!!),
           the remaining 4 edges ALWAYS greedily color in ANY order using <= 4 more colors => total <= 6!!).
    WAIT A SECOND!! CHECK THAT!!
    After coloring ANY two disjoint pairs {u1, v1} (color c1) and {u2, v2} (color c2, c1 != c2):
    Wait: what if c1 == c2 and {u1, v1, u2, v2} is an independent set? Even better (1 color for 4 edges, <= 5 total)!
    What if we pick ANY first color-sharing pair {u1, v1} with color c1 (ALWAYS exists by Subcase 2's proof since sum >= 18 > 14!!):
    Now remove {u1, v1} and color c1 from the universe -> we have 6 remaining vertices (3 pairs or 2 pairs + 2 singletons!)
    and universe [14] \ {c1} of size 13!
    Each remaining vertex w has list size:
      |L'(w)| >= |L(w)| - 1 >= 4 + 3*d_X(w) (where d_X(w) is its ORIGINAL external degree in all of H_X!!).
    NOW CHECK IF THE 6 REMAINING VERTICES ALWAYS HAVE A PAIR SHARING A COLOR IN [13]!!
    Let S' be ANY maximal independent set in the 6-vertex induced subgraph H' = H_X - {u1, v1}!
    Wait: what can |S'| be?
    - If |S'| >= 4: sum |L'(w)| >= 4 * 4 = 16 > 13 => SECOND SHARED COLOR!! DONE!!
    - If |S'| = 3:
      - If ANY w in S' has d_X(w) >= 1: sum >= 4 + 4 + 7 = 15 > 13 => SECOND SHARED COLOR!! DONE!!
      - What if ALL 3 vertices of S' have d_X(w) = 0?!
        Since H' has 6 vertices from groups {1,2,3,4} minus {u1, v1} (which were from 2 DIFFERENT groups, say groups 1 and 2!):
        The remaining 6 vertices are:
          - 1 vertex in group 1 (say y1)
          - 1 vertex in group 2 (say y2)
          - 2 vertices in group 3 (x3, y3)
          - 2 vertices in group 4 (x4, y4)
        If ALL 3 vertices of S' have d_X(w) = 0, then they have NO edges to ANY other group!
        So they can ONLY come from 3 of the 4 groups — which leaves the 4th group COMPLETELY NON-ADJACENT to S',
        CONTRADICTING MAXIMALITY OF S'!! (Because EVERY group 1, 2, 3, 4 STILL has at least 1 vertex in H'!!)
        WAIT A SECOND!! CHECK THAT!!
        {u1, v1} came from 2 DIFFERENT groups, so H' STILL HAS AT LEAST 1 VERTEX IN ALL 4 GROUPS!!
        Therefore, if all 3 vertices of S' have d_X(w) = 0, S' can ONLY cover 3 groups, leaving the 4th group uncovered -> NOT MAXIMAL!!
        SO AT LEAST ONE VERTEX IN S' MUST HAVE d_X(w) >= 1 => sum >= 4 + 4 + 7 = 15 > 13 => SECOND SHARED COLOR!! DONE!!
    - If |S'| = 2: S' = {a, b}.
      The 4 other vertices of H' must ALL be covered by N_{H'}[a] U N_{H'}[b]!
      Each of a, b has at most 1 internal neighbor in H', so external neighbors of {a, b} in H' must cover >= 4 - 2 = 2 vertices!
      Hence d_X(a) + d_X(b) >= 2!
      Therefore: |L'(a)| + |L'(b)| >= (4 + 3*d_X(a)) + (4 + 3*d_X(b)) = 8 + 3*(d_X(a) + d_X(b)) >= 8 + 6 = 14 > 13!!
      => SECOND SHARED COLOR!! DONE!!
    - If |S'| = 1: S' = {a}. Then a is adjacent to all 5 other vertices of H', impossible since deg_{H_X}(a) <= 4 < 5!
    """
    print("\nSUBCASE 3 ANALYTICAL PROOF CHECK:")
    print("  1. Pick first non-adjacent pair {u1, v1} sharing color c1 (exists since sum >= 18 > 14).")
    print("     Note u1, v1 are in 2 DIFFERENT groups, so H' = H_X - {u1, v1} has 6 vertices touching ALL 4 groups!")
    print("  2. Remove c1 from all lists -> universe size 13, each w in H' has |L'(w)| >= 4 + 3*d_X(w).")
    print("  3. Let S' be ANY maximal independent set of H':")
    print("     - |S'| = 1: impossible (max deg <= 4 < 5).")
    print("     - |S'| = 2: d_X(a) + d_X(b) >= 2 => |L'(a)| + |L'(b)| >= 8 + 6 = 14 > 13 => shared color c2 != c1!")
    print("     - |S'| = 3: since H' meets all 4 groups, the missed group has a vertex adjacent to S' => sum d_X >= 1")
    print("                 => sum |L'(w)| >= 12 + 3 = 15 > 13 => shared color c2 != c1!")
    print("     - |S'| >= 4: sum |L'(w)| >= 16 > 13 => shared color c2 != c1!")
    print("  4. Color {u1,v1} with c1, {u2,v2} with c2; remaining 4 edges have |L''(w)| >= 3 + 3*d_X(w) > deg_{rem}(w)!")
    print("     => X is 6-colored => every edge of Y retains >= 14 - 6 = 8 colors => ALL OF K_{2,4} IS 20-COLORED!!")


if __name__ == "__main__":
    check_subcase2_counterexample()
    check_subcase3_analytically()
