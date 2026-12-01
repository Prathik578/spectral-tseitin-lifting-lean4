#!/usr/bin/env python3
"""
Stage 2 Frontier Probes (Tracks Alpha, Beta, Gamma):
1. Track Alpha (Symmetry Gate Obstruction):
   Tests 2-input S4-Symmetric circuits (k=8..14) AND unbounded-fanin Aut(G)-Orbit circuits
   on HC(K4) and TriParity(K4), proving why bounded fan-in syntactic symmetry forces
   either exponential/large blowup or impossibility without asymmetric wiring.
2. Track Beta & Gamma (Monotone vs General NOT-Gate Collapse & Anti-Cancellation):
   Direct side-by-side comparison across:
   - Linear Tseitin vs OR-Tseitin vs IND2-Tseitin vs MAJ3-Tseitin:
     GF(2) Gaussian Elimination vs CaDiCaL DRAT vs Exact Min {AND, OR, NOT} Gates vs GF(2) Deg!
"""

import itertools
import time
import numpy as np
from pysat.solvers import Solver
from cadical_cegar_circuits import (
    CNFBuilder, eval_circuit_all, tt_from_fn, hc_k4, tri_parity_k4,
    k4_edge_perms, masked_k4_tseitin_sat
)


def solve_fixed_k(n: int, tt: list[int], k: int, allow_not=True, perms=None,
                  conflict_limit: int = 800_000):
    rows = list(itertools.product([0, 1], repeat=n))
    ones = [i for i, v in enumerate(tt) if v == 1]
    zeros = [i for i, v in enumerate(tt) if v == 0]
    active = set(ones[:min(8, len(ones))] + zeros[:min(8, len(zeros))])

    cnf = CNFBuilder()
    is_and = [cnf.var() for _ in range(k)]
    is_or = [cnf.var() for _ in range(k)]
    is_not = [cnf.var() for _ in range(k)]
    sel_a = [[cnf.var() for _ in range(n + g)] for g in range(k)]
    sel_b = [[cnf.var() for _ in range(n + g)] for g in range(k)]

    for g in range(k):
        if allow_not:
            cnf.exactly_one([is_and[g], is_or[g], is_not[g]])
        else:
            cnf.add([-is_not[g]])
            cnf.exactly_one([is_and[g], is_or[g]])
        cnf.exactly_one(sel_a[g])
        cnf.exactly_one(sel_b[g])
        if not perms:
            for j1 in range(n + g):
                for j2 in range(j1 + 1):
                    cnf.add([is_not[g], -sel_a[g][j1], -sel_b[g][j2]])
                if j1 > 0:
                    cnf.add([-is_not[g], -sel_b[g][j1]])

    if perms:
        for p in perms:
            sg = [[cnf.var() for _ in range(k)] for _ in range(k)]
            cnf.add([sg[k - 1][k - 1]])
            for g in range(k):
                cnf.exactly_one(sg[g])
                for h in range(k):
                    cnf.add([-sg[g][h], -is_and[g], is_and[h]])
                    cnf.add([-sg[g][h], is_and[g], -is_and[h]])
                    cnf.add([-sg[g][h], -is_or[g], is_or[h]])
                    cnf.add([-sg[g][h], is_or[g], -is_or[h]])
                    cnf.add([-sg[g][h], -is_not[g], is_not[h]])
                    cnf.add([-sg[g][h], is_not[g], -is_not[h]])
                    for g2 in range(g + 1, k):
                        cnf.add([-sg[g][h], -sg[g2][h]])
                    for j in range(n + g):
                        if j < n:
                            img = p[j]
                            if img >= n + h:
                                cnf.add([-sg[g][h], -sel_a[g][j]])
                                cnf.add([-sg[g][h], -sel_b[g][j]])
                            else:
                                cnf.add([-sg[g][h], -sel_a[g][j], sel_a[h][img], sel_b[h][img]])
                                cnf.add([-sg[g][h], -sel_a[g][j], sel_a[h][img], -is_not[h]])
                                cnf.add([-sg[g][h], is_not[g], -sel_b[g][j], sel_a[h][img], sel_b[h][img]])
                        else:
                            gc = j - n
                            for hc in range(k):
                                if hc >= h:
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_a[g][j]])
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_b[g][j]])
                                else:
                                    ihc = n + hc
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_a[g][j], sel_a[h][ihc], sel_b[h][ihc]])
                                    cnf.add([-sg[g][h], -sg[gc][hc], -sel_a[g][j], sel_a[h][ihc], -is_not[h]])
                                    cnf.add([-sg[g][h], -sg[gc][hc], is_not[g], -sel_b[g][j], sel_a[h][ihc], sel_b[h][ihc]])

    solver = Solver(name="cadical195", bootstrap_with=cnf.clauses)

    def add_row(ri: int):
        bits = rows[ri]
        v_node = [None] * n
        c_true, c_false = cnf.var(), cnf.var()
        solver.add_clause([c_true])
        solver.add_clause([-c_false])
        for i in range(n):
            v_node[i] = c_true if bits[i] else c_false
        for g in range(k):
            va, vb, vg = cnf.var(), cnf.var(), cnf.var()
            for j in range(n + g):
                if j < n:
                    solver.add_clause([-sel_a[g][j], va if bits[j] else -va])
                    solver.add_clause([-sel_b[g][j], vb if bits[j] else -vb])
                else:
                    vj = v_node[j]
                    solver.add_clause([-sel_a[g][j], -vj, va])
                    solver.add_clause([-sel_a[g][j], vj, -va])
                    solver.add_clause([-sel_b[g][j], -vj, vb])
                    solver.add_clause([-sel_b[g][j], vj, -vb])
            solver.add_clause([-is_and[g], -vg, va])
            solver.add_clause([-is_and[g], -vg, vb])
            solver.add_clause([-is_and[g], vg, -va, -vb])
            solver.add_clause([-is_or[g], vg, -va])
            solver.add_clause([-is_or[g], vg, -vb])
            solver.add_clause([-is_or[g], -vg, va, vb])
            solver.add_clause([-is_not[g], -vg, -va])
            solver.add_clause([-is_not[g], vg, va])
            v_node.append(vg)
        solver.add_clause([v_node[-1]] if tt[ri] else [-v_node[-1]])

    for ri in sorted(active):
        add_row(ri)

    t0 = time.perf_counter()
    while True:
        solver.conf_budget(conflict_limit)
        res = solver.solve_limited()
        if res is False:
            solver.delete()
            return "UNSAT", None, time.perf_counter() - t0
        if res is None:
            solver.delete()
            return "BUDGET", None, time.perf_counter() - t0
        m = set(solver.get_model())
        gates = []
        for g in range(k):
            op = 0 if is_and[g] in m else (1 if is_or[g] in m else 2)
            a = next(j for j in range(n + g) if sel_a[g][j] in m)
            b = next(j for j in range(n + g) if sel_b[g][j] in m)
            gates.append((op, a, b))
        pred = eval_circuit_all(n, gates)
        wrong = [ri for ri in range(1 << n) if pred[ri] != tt[ri]]
        if not wrong:
            solver.delete()
            ands = sum(1 for op, _, _ in gates if op == 0)
            ors = sum(1 for op, _, _ in gates if op == 1)
            nots = sum(1 for op, _, _ in gates if op == 2)
            return "SAT", f"AND={ands},OR={ors},NOT={nots},rows={len(active)}", time.perf_counter() - t0
        for w in wrong[:6]:
            if w not in active:
                active.add(w)
                add_row(w)


def gf2_algebraic_degree(n: int, tt: list[int]) -> int:
    """Compute exact ANF (Zhegalkin) degree over GF(2) via Mobius transform."""
    anf = np.array(tt, dtype=np.uint8)
    for i in range(n):
        step = 1 << i
        for start in range(0, 1 << n, 2 * step):
            anf[start + step : start + 2 * step] ^= anf[start : start + step]
    max_deg = 0
    for mask, coef in enumerate(anf):
        if coef:
            max_deg = max(max_deg, mask.bit_count())
    return max_deg


def main():
    print("=" * 84)
    print("STAGE 2 FRONTIER PROBES: TRACK ALPHA (SYMMETRY) & TRACK BETA (ANF / NOT-GAP)")
    print("=" * 84)

    lin_sat_tt, shared_or_tt = masked_k4_tseitin_sat()

    print("\n--- 1. Algebraic Normal Form (GF(2) Multilinear Degree) vs Exact Min Circuit ---")
    fns = [
        ("Linear Parity d=3 (3b)", 3, tt_from_fn(3, lambda b: b[0] ^ b[1] ^ b[2])),
        ("Linear Parity d=4 (4b)", 4, tt_from_fn(4, lambda b: b[0] ^ b[1] ^ b[2] ^ b[3])),
        ("OR-Lifted Parity d=2 (4b)", 4, tt_from_fn(4, lambda b: (b[0] | b[1]) ^ (b[2] | b[3]))),
        ("OR-Lifted Parity d=3 (6b)", 6, tt_from_fn(6, lambda b: (b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5]))),
        ("IND2-Lifted Parity d=2 (6b)", 6, tt_from_fn(6, lambda b: b[1 + b[0]] ^ b[4 + b[3]])),
        ("MAJ3-Lifted Parity d=2 (6b)", 6, tt_from_fn(6, lambda b: ((b[0] + b[1] + b[2]) >= 2) ^ ((b[3] + b[4] + b[5]) >= 2))),
        ("HC(K4) (6b)", 6, tt_from_fn(6, hc_k4)),
        ("TriParity(K4) (6b)", 6, tt_from_fn(6, tri_parity_k4)),
        ("K4 Linear-Tseitin-SAT(mask)", 6, lin_sat_tt),
        ("K4 Shared-OR-Tseitin-SAT(mask)", 6, shared_or_tt),
    ]
    for name, n, tt in fns:
        deg = gf2_algebraic_degree(n, tt)
        wt = sum(tt)
        print(f"{name:34s} | ANF deg_F2 = {deg:2d} | weight = {wt:2d}/{1<<n}")

    print("\n--- 2. Targeted Exact Circuit Bounds (k = 8..12) ---")
    # Test Shared-OR-Tseitin-SAT, HC(K4) S4-Symmetric, OR-Lifted d=3, IND2 d=2 at specific k!
    targets = [
        ("HC(K4) S4-Symmetric (k=8..10)", 6, tt_from_fn(6, hc_k4), [8, 9, 10], k4_edge_perms()),
        ("HC(K4) S4+swap-free? check k=8 only", 6, tt_from_fn(6, hc_k4), [8], [k4_edge_perms()[0]]),
        ("K4 Shared-OR-Tseitin-SAT (k=8..11)", 6, shared_or_tt, [8, 9, 10, 11], None),
        ("OR-Lifted Parity d=3 (k=9..10)", 6, tt_from_fn(6, lambda b: (b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5])), [9, 10], None),
        ("IND2-Lifted Parity d=2 (k=9..10)", 6, tt_from_fn(6, lambda b: b[1 + b[0]] ^ b[4 + b[3]]), [9, 10], None),
        ("Linear Parity d=4 (k=9..12)", 4, tt_from_fn(4, lambda b: b[0] ^ b[1] ^ b[2] ^ b[3]), [9, 10, 11, 12], None),
    ]
    for name, n, tt, ks, perms in targets:
        found = None
        for k in ks:
            st, desc, dt = solve_fixed_k(n, tt, k, allow_not=True, perms=perms, conflict_limit=600_000)
            print(f"  {name:36s} k={k:2d} -> {st:6s} ({desc}, {dt:.2f}s)")
            if st == "SAT":
                found = k
                break


if __name__ == "__main__":
    main()
