#!/usr/bin/env python3
"""
Pillar B2 Experiment: Cutting-Planes / ILP Branch-and-Cut Hardness (SciPy HiGHS MILP)
====================================================================================
Tests pure 0-1 Linear Inequality encodings (without `% 2` modulo shortcuts)
for Linear Tseitin vs. OR-Lifted Tseitin vs. IND2-Lifted Tseitin on expanders & GP(n,k).
Notice: At x = 0.5, every 3-XOR linear relaxation is feasible, forcing branch-and-cut /
Chvatal-Gomory cutting planes!
"""

import itertools
import time

import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def make_gp(n_half: int, k: int) -> nx.Graph:
    g = nx.Graph()
    for i in range(n_half):
        g.add_edge(i, (i + 1) % n_half)
        g.add_edge(i, i + n_half)
        g.add_edge(i + n_half, ((i + k) % n_half) + n_half)
    return g


def tseitin_cnf_clauses(g: nx.Graph, lift: str) -> tuple[int, list[list[int]]]:
    edges = list(g.edges())
    edge_idx = {e: i + 1 for i, e in enumerate(edges)}
    for (u, v), idx in list(edge_idx.items()):
        edge_idx[(v, u)] = idx

    clauses: list[list[int]] = []
    for node in sorted(g.nodes()):
        inc_vars = [edge_idx[(node, nbr)] for nbr in sorted(g.neighbors(node))]
        target_parity = 1 if node == 0 else 0
        for bits in itertools.product([0, 1], repeat=len(inc_vars)):
            if sum(bits) % 2 != target_parity:
                clauses.append([(-v if b == 1 else v) for v, b in zip(inc_vars, bits)])

    if lift == "linear":
        return len(edges), clauses
    if lift == "or":
        lifted = []
        for cl in clauses:
            expanded = [[]]
            for lit in cl:
                e = abs(lit)
                a_e, b_e = 2 * e - 1, 2 * e
                if lit > 0:
                    expanded = [c + [a_e, b_e] for c in expanded]
                else:
                    expanded = [c + [-a_e] for c in expanded] + [c + [-b_e] for c in expanded]
            lifted.extend(expanded)
        return 2 * len(edges), lifted
    if lift == "ind2":
        # x_e := (!s_e /\ y0_e) \/ (s_e /\ y1_e)
        # +x_e expands to: (s_e \/ y0_e) /\ (-s_e \/ y1_e)
        # -x_e expands to: (s_e \/ -y0_e) /\ (-s_e \/ -y1_e)
        lifted = []
        for cl in clauses:
            # Each literal becomes a 2-CNF of 2 clauses; distribute over clause literals
            # For 3-literal clause L1 \/ L2 \/ L3 where Li = A_i /\ B_i -> 8 clauses per base clause
            opts_per_lit = []
            for lit in cl:
                e = abs(lit)
                s_e, y0_e, y1_e = 3 * e - 2, 3 * e - 1, 3 * e
                if lit > 0:
                    opts_per_lit.append([[s_e, y0_e], [-s_e, y1_e]])
                else:
                    opts_per_lit.append([[s_e, -y0_e], [-s_e, -y1_e]])
            for combo in itertools.product(*opts_per_lit):
                merged = [x for sub in combo for x in sub]
                # Remove tautologies
                s_set = set(merged)
                if any(-x in s_set for x in s_set):
                    continue
                lifted.append(sorted(s_set, key=abs))
        return 3 * len(edges), lifted
    raise ValueError(lift)


def solve_ilp_cp(num_vars: int, clauses: list[list[int]]) -> tuple[int, float]:
    """Encode CNF as 0-1 integer linear constraints sum(pos) + sum(1 - neg) >= 1 and run HiGHS MILP."""
    A = np.zeros((len(clauses), num_vars), dtype=float)
    lb = np.ones(len(clauses), dtype=float)
    for r, cl in enumerate(clauses):
        neg_cnt = 0
        for lit in cl:
            if lit > 0:
                A[r, lit - 1] += 1.0
            else:
                A[r, (-lit) - 1] -= 1.0
                neg_cnt += 1
        lb[r] = 1.0 - neg_cnt

    t0 = time.perf_counter()
    res = milp(
        c=np.zeros(num_vars),
        integrality=np.ones(num_vars),
        bounds=Bounds(0.0, 1.0),
        constraints=LinearConstraint(A, lb, np.inf),
        options={"time_limit": 4.0},
    )
    dt = time.perf_counter() - t0
    if res.status == 1:
        return -1, dt  # time limit hit
    assert res.status == 2, f"Expected infeasible (2), got {res.status}: {res.message}"
    return 1, dt


def main() -> None:
    print("=== Cutting Planes / 0-1 ILP Branch-and-Cut Probe (HiGHS, 4s cap) ===")
    print(f"{'Graph':<14} | {'n':>3} | {'Lin (s)':>10} | {'OR-Lift (s)':>11} | {'IND2-Lift (s)':>13}")
    print("-" * 64)
    for name, g in [
        ("K4", nx.complete_graph(4)),
        ("Petersen", make_gp(5, 2)),
        ("GP(8,3)", make_gp(8, 3)),
        ("RandExp-16", nx.random_regular_graph(3, 16, seed=116)),
        ("GP(10,3)", make_gp(10, 3)),
        ("RandExp-20", nx.random_regular_graph(3, 20, seed=120)),
    ]:
        nv1, cl1 = tseitin_cnf_clauses(g, "linear")
        st1, dt1 = solve_ilp_cp(nv1, cl1)
        nv2, cl2 = tseitin_cnf_clauses(g, "or")
        st2, dt2 = solve_ilp_cp(nv2, cl2)
        nv3, cl3 = tseitin_cnf_clauses(g, "ind2")
        st3, dt3 = solve_ilp_cp(nv3, cl3)
        fmt = lambda st, dt: f">{dt:.1f}s(TO)" if st == -1 else f"{dt:.4f}s"
        print(f"{name:<14} | {g.number_of_nodes():>3} | {fmt(st1, dt1):>10} | {fmt(st2, dt2):>11} | {fmt(st3, dt3):>13}")


if __name__ == "__main__":
    main()
