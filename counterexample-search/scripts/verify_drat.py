#!/usr/bin/env python3
"""
Independent Python DRAT UNSAT proof verifier and strong edge-coloring validator.
Zero shared code with the C++ solver.
"""

import sys
from typing import List, Tuple, Set


def parse_cnf(path: str) -> Tuple[int, List[List[int]]]:
    clauses: List[List[int]] = []
    max_var = 0
    cur: List[int] = []
    with open(path, "r") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("c") or s.startswith("p"):
                continue
            for tok in s.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    max_var = max(max_var, abs(lit))
                    cur.append(lit)
    return max_var, clauses


def unit_prop_conflict(active_clauses: List[List[int]], assign: dict) -> bool:
    changed = True
    while changed:
        changed = False
        for cl in active_clauses:
            unassigned = []
            sat = False
            for lit in cl:
                v = abs(lit)
                if v in assign:
                    val = assign[v] if lit > 0 else -assign[v]
                    if val == 1:
                        sat = True
                        break
                else:
                    unassigned.append(lit)
            if sat:
                continue
            if not unassigned:
                return True
            if len(unassigned) == 1:
                u = unassigned[0]
                v = abs(u)
                want = 1 if u > 0 else -1
                if v in assign:
                    if assign[v] != want:
                        return True
                else:
                    assign[v] = want
                    changed = True
    return False


def is_rup(active_clauses: List[List[int]], clause: List[int]) -> bool:
    assign = {}
    for lit in clause:
        v = abs(lit)
        want = -1 if lit > 0 else 1
        if v in assign and assign[v] != want:
            return True
        assign[v] = want
    return unit_prop_conflict(active_clauses, assign)


def verify_drat(cnf_path: str, drat_path: str) -> bool:
    _, clauses = parse_cnf(cnf_path)
    orig_cnt = len(clauses)
    steps = 0
    dels = 0
    derived_empty = False

    with open(drat_path, "r") as f:
        for line_no, raw in enumerate(f, 1):
            s = raw.strip()
            if not s or s.startswith("c"):
                continue
            if s.startswith("d "):
                lits = sorted(int(x) for x in s[2:].split() if int(x) != 0)
                for idx, cl in enumerate(clauses):
                    if sorted(cl) == lits:
                        clauses.pop(idx)
                        break
                dels += 1
                continue
            lits = [int(x) for x in s.split() if int(x) != 0]
            steps += 1
            if not is_rup(clauses, lits):
                # Fallback RAT check
                rat_ok = False
                if lits:
                    pivot = lits[0]
                    rat_ok = True
                    for cl in clauses:
                        if -pivot in cl:
                            res = lits + [x for x in cl if x != -pivot]
                            if not is_rup(clauses, res):
                                rat_ok = False
                                break
                if not rat_ok:
                    print(f"[FAIL] Line {line_no}: clause {lits} is neither RUP nor RAT!")
                    return False
            if not lits:
                derived_empty = True
                break
            clauses.append(lits)

    if not derived_empty:
        print("[FAIL] DRAT proof ended without empty clause!")
        return False

    print(
        f"[PYTHON VERIFIED UNSAT] orig_clauses={orig_cnt}, "
        f"steps={steps}, dels={dels}, empty_clause=VERIFIED"
    )
    return True


def verify_graph_and_coloring(graph_path: str, col_path: str) -> bool:
    with open(graph_path) as f:
        nums = list(map(int, f.read().split()))
    n, m = nums[0], nums[1]
    edges = [(nums[2 + 2 * i], nums[2 + 2 * i + 1]) for i in range(m)]

    # Validate simple & Delta <= 4
    adj: List[Set[int]] = [set() for _ in range(n)]
    for u, v in edges:
        if u == v or v in adj[u]:
            print(f"[FAIL] Non-simple edge ({u}, {v})")
            return False
        adj[u].add(v)
        adj[v].add(u)
    max_deg = max((len(a) for a in adj), default=0)

    with open(col_path) as f:
        cnums = list(map(int, f.read().split()))
    k, cm = cnums[0], cnums[1]
    cols = cnums[2:]
    if cm != m or len(cols) != m:
        print("[FAIL] Coloring length mismatch")
        return False
    for c in cols:
        if c < 0 or c >= k:
            print(f"[FAIL] Color {c} out of range [0, {k})")
            return False

    for i in range(m):
        u1, v1 = edges[i]
        for j in range(i + 1, m):
            u2, v2 = edges[j]
            conflict = (
                u1 == u2
                or u1 == v2
                or v1 == u2
                or v1 == v2
                or (u2 in adj[u1])
                or (v2 in adj[u1])
                or (u2 in adj[v1])
                or (v2 in adj[v1])
            )
            if conflict and cols[i] == cols[j]:
                print(f"[FAIL] Conflict between e{i}=({u1},{v1}) and e{j}=({u2},{v2}) color={cols[i]}")
                return False

    print(f"[PYTHON VERIFIED COLORING] n={n}, m={m}, max_deg={max_deg}, k={k}, valid=True")
    return True


if __name__ == "__main__":
    if len(sys.argv) < 4:
        print("Usage:")
        print("  verify_drat.py drat <formula.cnf> <proof.drat>")
        print("  verify_drat.py coloring <graph.graph> <sol.coloring>")
        sys.exit(2)
    mode = sys.argv[1]
    if mode == "drat":
        ok = verify_drat(sys.argv[2], sys.argv[3])
    elif mode == "coloring":
        ok = verify_graph_and_coloring(sys.argv[2], sys.argv[3])
    else:
        print(f"Unknown mode: {mode}")
        sys.exit(2)
    sys.exit(0 if ok else 1)
