#!/usr/bin/env python3
"""
Fast CEGAR Exact Minimum General Boolean Circuit ({AND, OR, NOT}) Synthesizer.

Uses Counterexample-Guided Inductive Synthesis (CEGAR) over active truth-table rows
in Z3 to eliminate timeouts on 6-to-8-variable Boolean functions, testing:
  1. Exact NOT-gate minimum sizes for OR-Lifted Parity (d=3, 6b), IND2 Parity (d=2, 6b),
     and Triangle-Orbit Parity TriParity(K4) (6b).
  2. Track Alpha: Exact minimum size under FULL Aut(K4) = S4 gate-permutation symmetry
     vs. unrestricted {AND, OR, NOT} circuits on HC(K4) and TriParity(K4)!
  3. Track Gamma: Shared-Variable Masked Tseitin-SAT on K4 vs Linear Tseitin-SAT!
"""

import itertools
import time
from z3 import Bool, Or, And, Not, Implies, Solver, sat, unsat


def eval_circuit_all(n: int, k: int, gates: list[tuple[str, int, int]]) -> list[int]:
    """Evaluate a synthesized k-gate circuit on all 2^n inputs using bitmasks."""
    full_mask = (1 << (1 << n)) - 1
    nodes = []
    # Build input bitmasks over 2^n rows (row index ri has bit n-1-i)
    for i in range(n):
        m = 0
        for ri, bits in enumerate(itertools.product([0, 1], repeat=n)):
            if bits[i]:
                m |= (1 << ri)
        nodes.append(m)
    for op, a, b in gates:
        if op == "AND":
            nodes.append(nodes[a] & nodes[b])
        elif op == "OR":
            nodes.append(nodes[a] | nodes[b])
        else:
            nodes.append(full_mask ^ nodes[a])
    out = nodes[-1]
    return [(out >> ri) & 1 for ri in range(1 << n)]


def cegar_min_circuit(n_inputs: int, truth_table: list[int],
                      allow_not: bool = True,
                      max_gates: int = 16,
                      per_k_timeout_ms: int = 15000,
                      perms: list[tuple[int, ...]] | None = None):
    """Exact minimum {AND, OR, NOT} circuit via CEGAR (optional Aut-symmetry perms)."""
    rows = list(itertools.product([0, 1], repeat=n_inputs))
    if not perms:
        if all(v == 0 for v in truth_table) or all(v == 1 for v in truth_table):
            return 0, "const", 0.0
        for i in range(n_inputs):
            if all(r[i] == truth_table[idx] for idx, r in enumerate(rows)):
                return 0, f"x{i}", 0.0

    # Seed CEGAR with balanced initial rows spanning weights & outputs
    ones = [idx for idx, v in enumerate(truth_table) if v == 1]
    zeros = [idx for idx, v in enumerate(truth_table) if v == 0]
    seed_rows = set(ones[:min(4, len(ones))] + zeros[:min(4, len(zeros))])

    t0 = time.perf_counter()
    for k in range(1, max_gates + 1):
        active_rows = set(seed_rows)
        s = Solver()
        s.set("timeout", per_k_timeout_ms)

        is_and = [Bool(f"and_{g}") for g in range(k)]
        is_or = [Bool(f"or_{g}") for g in range(k)]
        is_not = [Bool(f"not_{g}") for g in range(k)]
        sel_a = [[Bool(f"a_{g}_{j}") for j in range(n_inputs + g)] for g in range(k)]
        sel_b = [[Bool(f"b_{g}_{j}") for j in range(n_inputs + g)] for g in range(k)]

        for g in range(k):
            if allow_not:
                s.add(Or(is_and[g], is_or[g], is_not[g]))
                s.add(Not(And(is_and[g], is_or[g])))
                s.add(Not(And(is_and[g], is_not[g])))
                s.add(Not(And(is_or[g], is_not[g])))
            else:
                s.add(Not(is_not[g]))
                s.add(Or(is_and[g], is_or[g]))
                s.add(Not(And(is_and[g], is_or[g])))

            s.add(Or(*sel_a[g]))
            s.add(Or(*sel_b[g]))
            for j1 in range(n_inputs + g):
                for j2 in range(j1 + 1, n_inputs + g):
                    s.add(Not(And(sel_a[g][j1], sel_a[g][j2])))
                    s.add(Not(And(sel_b[g][j1], sel_b[g][j2])))
            if not perms:
                # Symmetry breaking: enforce a < b for binary gates
                for j1 in range(n_inputs + g):
                    for j2 in range(j1 + 1):
                        s.add(Implies(Not(is_not[g]), Not(And(sel_a[g][j1], sel_b[g][j2]))))

        # Optional group-equivariance constraints: for each generator perm p, require gate automorphism
        if perms:
            for pi, p in enumerate(perms):
                sg = [[Bool(f"sg_{pi}_{g}_{h}") for h in range(k)] for g in range(k)]
                s.add(sg[k - 1][k - 1])  # Root fixed
                for g in range(k):
                    s.add(Or(*sg[g]))
                    for h1 in range(k):
                        for h2 in range(h1 + 1, k):
                            s.add(Not(And(sg[g][h1], sg[g][h2])))
                        s.add(Implies(sg[g][h1], is_and[g] == is_and[h1]))
                        s.add(Implies(sg[g][h1], is_or[g] == is_or[h1]))
                        s.add(Implies(sg[g][h1], is_not[g] == is_not[h1]))
                # Every node j's image must be a child of h
                for g in range(k):
                    for h in range(k):
                        cond = sg[g][h]
                        for j in range(n_inputs + g):
                            if j < n_inputs:
                                img = p[j]
                                if img >= n_inputs + h:
                                    s.add(Implies(cond, Not(sel_a[g][j])))
                                    s.add(Implies(cond, Not(sel_b[g][j])))
                                else:
                                    s.add(Implies(And(cond, sel_a[g][j]),
                                                  Or(sel_a[h][img], And(Not(is_not[h]), sel_b[h][img]))))
                                    s.add(Implies(And(cond, Not(is_not[g]), sel_b[g][j]),
                                                  Or(sel_a[h][img], sel_b[h][img])))
                            else:
                                gc = j - n_inputs
                                for hc in range(k):
                                    if hc >= h:
                                        s.add(Implies(And(cond, sg[gc][hc]), Not(sel_a[g][j])))
                                        s.add(Implies(And(cond, sg[gc][hc]), Not(sel_b[g][j])))
                                    else:
                                        ihc = n_inputs + hc
                                        s.add(Implies(And(cond, sg[gc][hc], sel_a[g][j]),
                                                      Or(sel_a[h][ihc], And(Not(is_not[h]), sel_b[h][ihc]))))
                                        s.add(Implies(And(cond, sg[gc][hc], Not(is_not[g]), sel_b[g][j]),
                                                      Or(sel_a[h][ihc], sel_b[h][ihc])))

        def add_row(ri: int):
            vals = [bool(b) for b in rows[ri]]
            for g in range(k):
                vg = Bool(f"v_{ri}_{g}")
                va = Or(*[And(sel_a[g][j], vals[j]) for j in range(n_inputs + g)])
                vb = Or(*[And(sel_b[g][j], vals[j]) for j in range(n_inputs + g)])
                s.add(Implies(is_and[g], vg == And(va, vb)))
                s.add(Implies(is_or[g], vg == Or(va, vb)))
                s.add(Implies(is_not[g], vg == Not(va)))
                vals.append(vg)
            s.add(vals[-1] == bool(truth_table[ri]))

        for ri in sorted(active_rows):
            add_row(ri)

        # CEGAR loop
        iters = 0
        while True:
            iters += 1
            res = s.check()
            if res == unsat:
                seed_rows = set(active_rows)
                break
            if res != sat:
                return f">{k-1}(TO)", f"iters={iters}", time.perf_counter() - t0
            m = s.model()
            gates = []
            for g in range(k):
                op = "AND" if m.evaluate(is_and[g]) else ("OR" if m.evaluate(is_or[g]) else "NOT")
                a = next(j for j in range(n_inputs + g) if m.evaluate(sel_a[g][j]))
                b = next(j for j in range(n_inputs + g) if m.evaluate(sel_b[g][j]))
                gates.append((op, a, b))
            pred = eval_circuit_all(n_inputs, k, gates)
            wrong = [ri for ri in range(len(rows)) if pred[ri] != truth_table[ri]]
            if not wrong:
                nots = sum(1 for op, _, _ in gates if op == "NOT")
                ands = sum(1 for op, _, _ in gates if op == "AND")
                ors = sum(1 for op, _, _ in gates if op == "OR")
                return k, f"AND={ands},OR={ors},NOT={nots},rows={len(active_rows)}", time.perf_counter() - t0
            # Add up to 4 counterexamples to accelerate convergence
            for w in wrong[:4]:
                if w not in active_rows:
                    active_rows.add(w)
                    add_row(w)

    return f">{max_gates}", "cap", time.perf_counter() - t0


def tt_from_fn(n: int, fn):
    return [int(bool(fn(bits))) for bits in itertools.product([0, 1], repeat=n)]


def hc_k4(bits):
    e01, e02, e03, e12, e13, e23 = bits
    return int((e01 and e12 and e23 and e03) or (e01 and e13 and e23 and e02) or (e02 and e12 and e13 and e03))


def tri_parity_k4(bits):
    t1 = bits[0] & bits[1] & bits[3]
    t2 = bits[0] & bits[2] & bits[4]
    t3 = bits[1] & bits[2] & bits[5]
    t4 = bits[3] & bits[4] & bits[5]
    return (t1 ^ t2 ^ t3 ^ t4)


def k4_edge_perms():
    """Return generating permutations of S4 acting on the 6 edges of K4."""
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    idx = {e: i for i, e in enumerate(edges)}
    def edge_perm(vp):
        return tuple(idx[tuple(sorted((vp[u], vp[v])))] for u, v in edges)
    # Two generators of S4: cycle (0 1 2 3) and transposition (0 1)
    return [edge_perm([1, 2, 3, 0]), edge_perm([1, 0, 2, 3])]


def masked_k4_tseitin_sat(n_mask_and_odd: bool = False):
    """
    Existential Masked Tseitin SAT on K4 with 6 edge-presence mask bits m0..m5
    and 1 odd-vertex selector? Even sharper: given 6 edge-enable bits e0..e5 for a subgraph
    of K4, can a K4 Tseitin parity with vertex charges (1, 1, 0, 0) on {0,1} be SAT?
    Hint: SAT iff 0 and 1 lie in the SAME connected component of G[e]!
    Now test SHARED-OR-LIFTED edge constraints on the same mask, where edge variables
    are OR(a_e, a_{(e+1)%6}) — forcing correlated gadget coupling across edges!
    """
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    charges = [1, 1, 0, 0]

    def lin_sat(mask):
        # SAT iff every connected component has even total charge (here 0 and 1 connected)
        parent = [0, 1, 2, 3]
        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        for i, (u, v) in enumerate(edges):
            if mask[i]:
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
        return int(find(0) == find(1))

    def shared_or_sat(mask):
        # Existential: exists a in {0,1}^6 such that active masked edges e use (a_e OR a_{(e+1)%6})
        # WAIT: if mask[i]=0, edge variable is forced 0; if mask[i]=1, variable = a_i | a_{(i+1)%6}.
        for a in itertools.product([0, 1], repeat=6):
            x = [((a[i] | a[(i + 1) % 6]) if mask[i] else 0) for i in range(6)]
            ok = True
            for v in range(4):
                s = 0
                for i, (u, w) in enumerate(edges):
                    if u == v or w == v:
                        s ^= x[i]
                if s != charges[v]:
                    ok = False
                    break
            if ok:
                return 1
        return 0

    return tt_from_fn(6, lin_sat), tt_from_fn(6, shared_or_sat)


def main():
    print("=" * 80)
    print("CEGAR EXACT MINIMUM BOOLEAN CIRCUIT ({AND, OR, NOT}) BENCHMARK")
    print("=" * 80)

    lin_sat_tt, shared_or_tt = masked_k4_tseitin_sat()
    cases = [
        ("OR-Lifted Parity d=3 (6b)", 6, tt_from_fn(6, lambda b: ((b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5])) == 1), 14, None),
        ("IND2-Lifted Parity d=2 (6b)", 6, tt_from_fn(6, lambda b: (b[1 + b[0]] ^ b[4 + b[3]]) == 1), 14, None),
        ("HC(K4) Unrestricted (6b)", 6, tt_from_fn(6, hc_k4), 10, None),
        ("HC(K4) S4-Symmetric (6b)", 6, tt_from_fn(6, hc_k4), 15, k4_edge_perms()),
        ("TriParity(K4) Unrestricted (6b)", 6, tt_from_fn(6, tri_parity_k4), 16, None),
        ("TriParity(K4) S4-Symmetric (6b)", 6, tt_from_fn(6, tri_parity_k4), 16, k4_edge_perms()),
        ("K4 Linear-Tseitin-SAT(mask)", 6, lin_sat_tt, 14, None),
        ("K4 Shared-OR-Tseitin-SAT(mask)", 6, shared_or_tt, 16, None),
    ]

    for name, n, tt, cap, perms in cases:
        sz, desc, dt = cegar_min_circuit(n, tt, allow_not=True, max_gates=cap,
                                         per_k_timeout_ms=15000, perms=perms)
        print(f"{name:34s} | Min Gates: {str(sz):>8s} ({desc}, {dt:.2f}s)")


if __name__ == "__main__":
    main()
