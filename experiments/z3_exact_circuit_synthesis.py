#!/usr/bin/env python3
"""
Exact Minimum General Boolean Circuit ({AND, OR, NOT}) Synthesis via Z3.

Tracks Alpha, Beta & Gamma (Stage 2 Frontier Experiments):
Measures exact minimum gate counts for general circuits (with NOT gates) vs.
monotone / NOT-free / symmetric-orbit circuits across:
  1. Linear vs OR-lifted vs IND2-lifted parity checks (testing NOT-gate collapse)
  2. Hamiltonian Cycle HC(K4) and Triangle-Parity TriParity(K4) (booleanized VP!=VNP)
  3. Aut(G)-Symmetric vs Unrestricted general circuits on symmetric graph predicates
"""

import itertools
import time
from z3 import Bool, Or, And, Not, Implies, Solver, sat, unsat


def synthesize_min_circuit(n_inputs: int, truth_table: list[int],
                           allow_not: bool = True,
                           max_gates: int = 12,
                           timeout_ms: int = 8000):
    """Find exact minimum number of 2-input {AND, OR} (+ optional 1-input NOT) gates."""
    rows = list(itertools.product([0, 1], repeat=n_inputs))
    assert len(rows) == len(truth_table)

    # Check 0 gates (input wire or constant)
    if all(v == 0 for v in truth_table) or all(v == 1 for v in truth_table):
        return 0, "const", 0.0
    for i in range(n_inputs):
        if all(r[i] == truth_table[idx] for idx, r in enumerate(rows)):
            return 0, f"x{i}", 0.0

    t0 = time.perf_counter()
    # Gate types: 0=AND(a,b), 1=OR(a,b), 2=NOT(a)
    max_op = 2 if allow_not else 1

    for k in range(1, max_gates + 1):
        s = Solver()
        s.set("timeout", timeout_ms)
        total_nodes = n_inputs + k

        # Gate structure variables
        op = [s.Int if False else None for _ in range(k)]  # typed below via Bools
        is_and = [Bool(f"is_and_{g}") for g in range(k)]
        is_or = [Bool(f"is_or_{g}") for g in range(k)]
        is_not = [Bool(f"is_not_{g}") for g in range(k)]

        # Input selection per gate g: one-hot over j < n_inputs + g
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

            # Exactly one selector bit for a (and for b)
            s.add(Or(*sel_a[g]))
            for j1 in range(n_inputs + g):
                for j2 in range(j1 + 1, n_inputs + g):
                    s.add(Not(And(sel_a[g][j1], sel_a[g][j2])))

            s.add(Or(*sel_b[g]))
            for j1 in range(n_inputs + g):
                for j2 in range(j1 + 1, n_inputs + g):
                    s.add(Not(And(sel_b[g][j1], sel_b[g][j2])))
            # Symmetry breaking on binary commutative gates: index(a) < index(b)
            for j1 in range(n_inputs + g):
                for j2 in range(j1 + 1):
                    s.add(Implies(Not(is_not[g]), Not(And(sel_a[g][j1], sel_b[g][j2]))))

        # Truth-table constraints for every row
        for ri, bits in enumerate(rows):
            vals = [bool(b) for b in bits]
            node_vals = list(vals)
            for g in range(k):
                vg = Bool(f"v_{ri}_{g}")
                va = Or(*[And(sel_a[g][j], node_vals[j]) for j in range(n_inputs + g)])
                vb = Or(*[And(sel_b[g][j], node_vals[j]) for j in range(n_inputs + g)])
                s.add(Implies(is_and[g], vg == And(va, vb)))
                s.add(Implies(is_or[g], vg == Or(va, vb)))
                s.add(Implies(is_not[g], vg == Not(va)))
                node_vals.append(vg)
            # Final output matches truth table (last gate)
            s.add(node_vals[-1] == bool(truth_table[ri]))

        res = s.check()
        if res == sat:
            elapsed = time.perf_counter() - t0
            m = s.model()
            nots = sum(1 for g in range(k) if m.evaluate(is_not[g]))
            ands = sum(1 for g in range(k) if m.evaluate(is_and[g]))
            ors = sum(1 for g in range(k) if m.evaluate(is_or[g]))
            return k, f"AND={ands},OR={ors},NOT={nots}", elapsed
        elif res != unsat:
            elapsed = time.perf_counter() - t0
            return f">{k-1}(TO)", "timeout", elapsed

    return f">{max_gates}", "cap", time.perf_counter() - t0


def synthesize_symmetric_parity_2_inputs():
    """Test Track Alpha: S_n-symmetric vs unrestricted 2-input parity."""
    pass


def tt_from_fn(n: int, fn):
    return [int(bool(fn(bits))) for bits in itertools.product([0, 1], repeat=n)]


def hc_k4(bits):
    # Edges of K4: (0,1)=0, (0,2)=1, (0,3)=2, (1,2)=3, (1,3)=4, (2,3)=5
    e01, e02, e03, e12, e13, e23 = bits
    c1 = e01 and e12 and e23 and e03  # 0-1-2-3-0
    c2 = e01 and e13 and e23 and e02  # 0-1-3-2-0
    c3 = e02 and e12 and e13 and e03  # 0-2-1-3-0
    return c1 or c2 or c3


def tri_parity_k4(bits):
    # Triangles of K4: {0,1,2}=(0,1,3), {0,1,3}=(0,2,4), {0,2,3}=(1,2,5), {1,2,3}=(3,4,5)
    t1 = bits[0] & bits[1] & bits[3]
    t2 = bits[0] & bits[2] & bits[4]
    t3 = bits[1] & bits[2] & bits[5]
    t4 = bits[3] & bits[4] & bits[5]
    return (t1 ^ t2 ^ t3 ^ t4) == 1


def main():
    print("=" * 78)
    print("Z3 EXACT MINIMUM GENERAL BOOLEAN CIRCUIT SYNTHESIS (Stage 2 Probes)")
    print("=" * 78)

    # 1. Lifting Gadget Parities (Track Gamma: Does NOT collapse lifted parity?)
    cases = [
        ("Linear Parity d=2 (n=2)", 2, tt_from_fn(2, lambda b: (b[0] ^ b[1]) == 1), 8),
        ("Linear Parity d=3 (n=3)", 3, tt_from_fn(3, lambda b: (b[0] ^ b[1] ^ b[2]) == 1), 10),
        ("OR-Lifted Parity d=2 (n=4)", 4, tt_from_fn(4, lambda b: ((b[0] | b[1]) ^ (b[2] | b[3])) == 1), 10),
        ("AND2-Lifted Parity d=2 (n=4)", 4, tt_from_fn(4, lambda b: ((b[0] & b[1]) ^ (b[2] & b[3])) == 1), 10),
        ("OR-Lifted Parity d=3 (n=6)", 6, tt_from_fn(6, lambda b: ((b[0] | b[1]) ^ (b[2] | b[3]) ^ (b[4] | b[5])) == 1), 13),
        ("IND2-Lifted Parity d=2 (n=6)", 6, tt_from_fn(6, lambda b: (b[1 + b[0]] ^ b[4 + b[3]]) == 1), 13),
        ("HC(K4) Hamiltonian Cycle (n=6)", 6, tt_from_fn(6, hc_k4), 10),
        ("TriParity(K4) Triangle Parity (n=6)", 6, tt_from_fn(6, tri_parity_k4), 13),
    ]

    for name, n, tt, cap in cases:
        g_size, g_desc, g_t = synthesize_min_circuit(n, tt, allow_not=True, max_gates=cap, timeout_ms=10000)
        # Also test monotone {AND, OR} if function is monotone
        rows = list(itertools.product([0, 1], repeat=n))
        is_mono = True
        for i1, r1 in enumerate(rows):
            if tt[i1] == 1:
                for i2, r2 in enumerate(rows):
                    if all(r1[k] <= r2[k] for k in range(n)) and tt[i2] == 0:
                        is_mono = False
                        break
            if not is_mono:
                break
        if is_mono:
            m_size, m_desc, m_t = synthesize_min_circuit(n, tt, allow_not=False, max_gates=cap, timeout_ms=10000)
            print(f"{name:34s} | Gen(NOT): {str(g_size):>8s} ({g_desc}, {g_t:.2f}s) | Mono: {str(m_size):>8s} ({m_desc})")
        else:
            print(f"{name:34s} | Gen(NOT): {str(g_size):>8s} ({g_desc}, {g_t:.2f}s) | Non-monotone")

    print("\n--- Equivariant / Symmetric-Wire Gate-Orbit Test on Linear & OR Parity (d=2) ---")
    # Test explicitly in Z3 whether enforcing Aut-equivariance (swapping block 0 <-> block 1 OR flipping within block)
    # forces MORE gates than unrestricted circuits for 4-bit AND/OR-parity!
    # We fix a pairing on gates or check symmetric circuit sizes when inputs permute.
    print("Note: If G acts by exchanging block 0=(x0,x1) and block 1=(x2,x3), parity commutes with swap.")
    # Build Z3 check requiring EVERY gate g to have a twin g' (or fixed point) under swap(0<->2, 1<->3)!
    for label, fn in [("OR-Lifted Parity d=2", lambda b: ((b[0] | b[1]) ^ (b[2] | b[3])) == 1),
                      ("IND2-Lifted Parity d=2 (6b)", lambda b: (b[1 + b[0]] ^ b[4 + b[3]]) == 1)]:
        n = 4 if "4b" in label or "OR" in label else 6
        half = n // 2
        tt = tt_from_fn(n, fn)
        rows = list(itertools.product([0, 1], repeat=n))
        # Under block-swap sigma(i) = (i + half) % n, a symmetric circuit keeps output fixed
        # We require gate list splits into invariant pairs or symmetric fixed gate at root
        t0 = time.perf_counter()
        found = None
        for k in range(1, 13):
            # Model symmetric circuit where every gate g has sigma(g) = g_twin in Fin k, sigma^2 = id,
            # preserving root sigma(k-1) = k-1
            s = Solver()
            s.set("timeout", 10000)
            is_and = [Bool(f"sa_{g}") for g in range(k)]
            is_or = [Bool(f"so_{g}") for g in range(k)]
            is_not = [Bool(f"sn_{g}") for g in range(k)]
            sel_a = [[Bool(f"aa_{g}_{j}") for j in range(n + g)] for g in range(k)]
            sel_b = [[Bool(f"bb_{g}_{j}") for j in range(n + g)] for g in range(k)]
            # sigma(node): inputs swap (0..half-1 <-> half..n-1), gates map within same layer or involution sym_g
            sym_g = [[Bool(f"sg_{g}_{h}") for h in range(k)] for g in range(k)]
            # Root is fixed point
            s.add(sym_g[k - 1][k - 1])
            for g in range(k):
                s.add(Or(*sym_g[g]))
                for h1 in range(k):
                    for h2 in range(h1 + 1, k):
                        s.add(Not(And(sym_g[g][h1], sym_g[g][h2])))
                    # Involution & type preservation
                    s.add(Implies(sym_g[g][h1], sym_g[h1][g]))
                    s.add(Implies(sym_g[g][h1], is_and[g] == is_and[h1]))
                    s.add(Implies(sym_g[g][h1], is_or[g] == is_or[h1]))
                    s.add(Implies(sym_g[g][h1], is_not[g] == is_not[h1]))
                s.add(Or(is_and[g], is_or[g], is_not[g]))
                s.add(Not(And(is_and[g], is_or[g])))
                s.add(Not(And(is_and[g], is_not[g])))
                s.add(Not(And(is_or[g], is_not[g])))
                s.add(Or(*sel_a[g]))
                s.add(Or(*sel_b[g]))
                for j1 in range(n + g):
                    for j2 in range(j1 + 1, n + g):
                        s.add(Not(And(sel_a[g][j1], sel_a[g][j2])))
                        s.add(Not(And(sel_b[g][j1], sel_b[g][j2])))
            # Node map sigma(j) preserves child pair {a, b} (allowing swap for binary AND/OR!)
            def node_image(j, h):
                if j < n:
                    img = (j + half) % n
                    return sel_a[h][img]
                else:
                    return False

            for g in range(k):
                for h in range(k):
                    cond = sym_g[g][h]
                    # For every input j < n + g, its image under sigma must appear in children of h
                    for j in range(n + g):
                        if j < n:
                            img = (j + half) % n
                            if img >= n + h:
                                s.add(Implies(cond, Not(sel_a[g][j])))
                                s.add(Implies(cond, Not(sel_b[g][j])))
                            else:
                                s.add(Implies(And(cond, sel_a[g][j]),
                                              Or(sel_a[h][img], And(Not(is_not[h]), sel_b[h][img]))))
                                s.add(Implies(And(cond, Not(is_not[g]), sel_b[g][j]),
                                              Or(sel_a[h][img], sel_b[h][img])))
                        else:
                            g_c = j - n
                            for h_c in range(k):
                                if h_c >= h:
                                    s.add(Implies(And(cond, sym_g[g_c][h_c]), Not(sel_a[g][j])))
                                    s.add(Implies(And(cond, sym_g[g_c][h_c]), Not(sel_b[g][j])))
                                else:
                                    idx_hc = n + h_c
                                    s.add(Implies(And(cond, sym_g[g_c][h_c], sel_a[g][j]),
                                                  Or(sel_a[h][idx_hc], And(Not(is_not[h]), sel_b[h][idx_hc]))))
                                    s.add(Implies(And(cond, sym_g[g_c][h_c], Not(is_not[g]), sel_b[g][j]),
                                                  Or(sel_a[h][idx_hc], sel_b[h][idx_hc])))

            for ri, bits in enumerate(rows):
                node_vals = [bool(b) for b in bits]
                for g in range(k):
                    vg = Bool(f"sv_{ri}_{g}")
                    va = Or(*[And(sel_a[g][j], node_vals[j]) for j in range(n + g)])
                    vb = Or(*[And(sel_b[g][j], node_vals[j]) for j in range(n + g)])
                    s.add(Implies(is_and[g], vg == And(va, vb)))
                    s.add(Implies(is_or[g], vg == Or(va, vb)))
                    s.add(Implies(is_not[g], vg == Not(va)))
                    node_vals.append(vg)
                s.add(node_vals[-1] == bool(tt[ri]))

            res = s.check()
            if res == sat:
                m = s.model()
                nots = sum(1 for g in range(k) if m.evaluate(is_not[g]))
                ands = sum(1 for g in range(k) if m.evaluate(is_and[g]))
                ors = sum(1 for g in range(k) if m.evaluate(is_or[g]))
                found = f"{k} (AND={ands},OR={ors},NOT={nots}, {time.perf_counter()-t0:.2f}s)"
                break
            elif res != unsat:
                found = f">{k-1}(TO)"
                break
        print(f"Symmetric-Wire Circuit [{label}]: {found}")


if __name__ == "__main__":
    main()
