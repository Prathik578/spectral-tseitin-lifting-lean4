#!/usr/bin/env python3
"""
Pillar B Experiment: Polynomial Calculus (SymPy Groebner Basis over F_2 & Q)
and Cutting-Planes / Z3 / CaDiCaL Probe on Linear vs. OR-Lifted vs. IND-Lifted Tseitin
========================================================================================
Borrowing from:
  - Alekhnovich & Razborov (2003): PC Immunity & non-binomial lower bounds
  - Filmus et al. (2025): PC degree/space under gadget substitutions
  - Garg, Goos, Kamath & Sokolov (2020): Resolution-to-Monotone/CP Indexing Lifting
"""

import itertools
import subprocess
import tempfile
import time
from pathlib import Path

import networkx as nx
import sympy as sp
import z3


def tseitin_parity_eqs(g: nx.Graph) -> tuple[int, list[tuple[list[int], int]]]:
    """Return (num_edges, list of (incident_edge_ids_1based, target_parity))."""
    edges = list(g.edges())
    edge_idx = {e: i + 1 for i, e in enumerate(edges)}
    for (u, v), idx in list(edge_idx.items()):
        edge_idx[(v, u)] = idx
    eqs = []
    for node in sorted(g.nodes()):
        inc = [edge_idx[(node, nbr)] for nbr in sorted(g.neighbors(node))]
        parity = 1 if node == 0 else 0
        eqs.append((inc, parity))
    return len(edges), eqs


def gf2_groebner_degree(g: nx.Graph, lift: str) -> tuple[int, int, float]:
    """
    Compute reduced Groebner basis over GF(2) (modulo field axioms x^2 - x = 0)
    for small Tseitin graphs under `lift` in {'linear', 'or', 'ind2'}.
    Returns (num_vars, max_gb_total_degree, elapsed_sec).
    Note: SymPy groebner over GF(2) returns [1] for UNSAT; we track the max degree
    of intermediate S-polynomials / Buchberger-like degree needed via incremental degree bound,
    OR inspect the ideal generators' degree & monomial count in a degree-1 / degree-k test!
    Actually, let's compute the exact Hilbert/Groebner basis WITHOUT the constant-parity vertex 0
    (i.e. leave vertex 0 out, or inspect the max degree of the Groebner basis of all OTHER vertices!)
    WAIT: If we omit vertex 0, the remaining ideal I_{V\{0}} is SAT, and its Groebner basis
    contains the exact polynomial representation of vertex 0's forced parity!
    Even cleaner: test what minimum degree `d` of Nullstellensatz/PC derivation reaches `1`
    by checking linear independence of degree-<=d multiples!
    """
    m, eqs = tseitin_parity_eqs(g)
    if lift == "linear":
        nvars = m
        vars_ = sp.symbols(f"x1:{nvars + 1}")

        def edge_poly(e: int):
            return vars_[e - 1]
    elif lift == "or":
        nvars = 2 * m
        vars_ = sp.symbols(f"x1:{nvars + 1}")

        def edge_poly(e: int):
            a, b = vars_[2 * (e - 1)], vars_[2 * (e - 1) + 1]
            # Over F_2: a \/ b = a + b + a*b
            return a + b + a * b
    elif lift == "ind2":
        nvars = 3 * m
        vars_ = sp.symbols(f"x1:{nvars + 1}")

        def edge_poly(e: int):
            s, y0, y1 = vars_[3 * (e - 1)], vars_[3 * (e - 1) + 1], vars_[3 * (e - 1) + 2]
            # Over F_2: (1 + s)*y0 + s*y1 = y0 + s*y0 + s*y1
            return y0 + s * y0 + s * y1
    else:
        raise ValueError(lift)

    polys = [sum((edge_poly(e) for e in inc), sp.Integer(0)) - parity for inc, parity in eqs]
    field_axioms = [v ** 2 - v for v in vars_]

    # Also test the SAT ideal omitting vertex 0: its Groebner basis reveals the algebraic complexity
    # of the forced parity relation!
    t0 = time.perf_counter()
    gb = sp.groebner(polys[1:] + field_axioms, *vars_, modulus=2, order="grevlex")
    dt = time.perf_counter() - t0
    max_deg = max((sp.Poly(p, *vars_, modulus=2).total_degree() for p in gb.polys), default=0)
    # Verify full ideal with vertex 0 collapses to [1]
    gb_full = sp.groebner(polys + field_axioms, *vars_, modulus=2, order="grevlex")
    assert list(gb_full.polys) == [1], f"Expected UNSAT [1], got {gb_full.polys}"
    return nvars, max_deg, dt


def z3_pb_conflicts(g: nx.Graph, lift: str) -> tuple[int, float]:
    """Solve linear/OR/IND2 Tseitin with Z3 Pseudo-Boolean / integer solver (Cutting-Planes proxy)."""
    m, eqs = tseitin_parity_eqs(g)
    s = z3.Solver()
    if lift == "linear":
        xs = [z3.Bool(f"x_{i}") for i in range(1, m + 1)]
        e_val = lambda e: z3.If(xs[e - 1], 1, 0)
    elif lift == "or":
        xs = [z3.Bool(f"a_{i}") for i in range(1, m + 1)] + [z3.Bool(f"b_{i}") for i in range(1, m + 1)]
        e_val = lambda e: z3.If(z3.Or(xs[e - 1], xs[m + e - 1]), 1, 0)
    elif lift == "ind2":
        ss = [z3.Bool(f"s_{i}") for i in range(1, m + 1)]
        y0 = [z3.Bool(f"y0_{i}") for i in range(1, m + 1)]
        y1 = [z3.Bool(f"y1_{i}") for i in range(1, m + 1)]
        e_val = lambda e: z3.If(z3.If(ss[e - 1], y1[e - 1], y0[e - 1]), 1, 0)
    else:
        raise ValueError(lift)

    for inc, parity in eqs:
        total = z3.Sum([e_val(e) for e in inc])
        s.add(total % 2 == parity)

    t0 = time.perf_counter()
    res = s.check()
    dt = time.perf_counter() - t0
    assert res == z3.unsat
    stats = s.statistics()
    conflicts = 0
    for k in stats.keys():
        if "conflict" in k:
            conflicts += stats.get_key_value(k)
    return conflicts, dt


def make_gp(n_half: int, k: int) -> nx.Graph:
    g = nx.Graph()
    for i in range(n_half):
        g.add_edge(i, (i + 1) % n_half)
        g.add_edge(i, i + n_half)
        g.add_edge(i + n_half, ((i + k) % n_half) + n_half)
    return g


def main() -> None:
    print("=== 1. SymPy GF(2) Groebner Basis Degree on K4 (n=4, m=6) ===")
    k4 = nx.complete_graph(4)
    for lift in ["linear", "or", "ind2"]:
        nv, max_deg, dt = gf2_groebner_degree(k4, lift)
        print(f"  K4 | lift={lift:<6} | vars={nv:>2} | GF(2) GB max_deg={max_deg} | time={dt:.4f}s")

    print("\n=== 2. Z3 SMT/PB Conflicts: Linear vs. OR-Lift vs. IND2-Lift ===")
    print(f"{'Graph':<14} | {'n':>3} | {'Linear Conf':>11} | {'OR-Lift Conf':>12} | {'IND2-Lift Conf':>14}")
    print("-" * 66)
    for name, g in [
        ("K4", nx.complete_graph(4)),
        ("Petersen", make_gp(5, 2)),
        ("RandExp-10", nx.random_regular_graph(3, 10, seed=110)),
        ("GP(8,3)", make_gp(8, 3)),
        ("RandExp-16", nx.random_regular_graph(3, 16, seed=116)),
        ("GP(10,3)", make_gp(10, 3)),
        ("RandExp-20", nx.random_regular_graph(3, 20, seed=120)),
    ]:
        c_lin, _ = z3_pb_conflicts(g, "linear")
        c_or, _ = z3_pb_conflicts(g, "or")
        c_ind, _ = z3_pb_conflicts(g, "ind2")
        print(f"{name:<14} | {g.number_of_nodes():>3} | {c_lin:>11} | {c_or:>12} | {c_ind:>14}")


if __name__ == "__main__":
    main()
