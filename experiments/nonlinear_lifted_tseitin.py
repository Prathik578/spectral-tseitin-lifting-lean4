#!/usr/bin/env python3
"""
Day 2 Experiment B: Non-Linear OR-Lifted Tseitin UNSAT (Breaking F_2 Linearity)
================================================================================
Replaces each Tseitin edge variable x_e with a non-linear OR-gadget (a_e \/ b_e):
  - Still 100% UNSAT (proved by composition with `tseitin_unsat_of_odd_charge`)
  - Destroys F_2 linearity (cannot be solved by plain XOR Gaussian elimination)
  - Compares CaDiCaL DRAT scaling on Symmetric (GP / Möbius) vs. RandExp vs. Bottleneck graphs.
"""

import itertools
import subprocess
import tempfile
import time
from pathlib import Path

import networkx as nx
import numpy as np


def make_bottleneck_3regular(half_n: int, seed: int = 42) -> nx.Graph:
    g1 = nx.random_regular_graph(3, half_n, seed=seed)
    g2 = nx.random_regular_graph(3, half_n, seed=seed + 57)
    e1, e2 = next(iter(g1.edges())), next(iter(g2.edges()))
    g1.remove_edge(*e1)
    g2.remove_edge(*e2)
    g = nx.disjoint_union(g1, g2)
    g.add_edge(e1[0], e2[0] + half_n)
    g.add_edge(e1[1], e2[1] + half_n)
    return g


def make_gp(n_half: int, k: int) -> nx.Graph:
    g = nx.Graph()
    for i in range(n_half):
        g.add_edge(i, (i + 1) % n_half)
        g.add_edge(i, i + n_half)
        g.add_edge(i + n_half, ((i + k) % n_half) + n_half)
    return g


def make_mobius(n_half: int) -> nx.Graph:
    g = nx.Graph()
    n = 2 * n_half
    for i in range(n):
        g.add_edge(i, (i + 1) % n)
        g.add_edge(i, (i + n_half) % n)
    return g


def tseitin_cnf(g: nx.Graph, or_lift: bool = False) -> tuple[int, list[list[int]]]:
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

    num_vars = len(edges)
    if or_lift:
        # Substitute x_e <-> (a_e \/ b_e) using fresh variables, eliminating x_e via clauses:
        # Wait: keep x_e <-> (a_e \/ b_e) explicitly, OR expand directly!
        # Wait: if we keep x_e <-> (a_e \/ b_e), CaDiCaL BVE might eliminate a_e, b_e as pure!
        # UNLESS a_e, b_e appear in BOTH polarities via Tseitin-expanded clauses without x_e!
        # Expanding x_e = (a_e \/ b_e) directly into every clause (without x_e):
        #   - literal +x_e  becomes (a_e \/ b_e)  [1 clause, +1 literal]
        #   - literal -x_e  becomes (-a_e) /\ (-b_e) [splits clause into 2 clauses!]
        # Every variable a_e, b_e now appears in BOTH polarities with NO x_e auxiliary variable!
        lifted: list[list[int]] = []
        for cl in clauses:
            expanded = [[]]
            for lit in cl:
                e = abs(lit)
                a_e = 2 * e - 1
                b_e = 2 * e
                if lit > 0:
                    expanded = [c + [a_e, b_e] for c in expanded]
                else:
                    expanded = [c + [-a_e] for c in expanded] + [c + [-b_e] for c in expanded]
            lifted.extend(expanded)
        return 2 * len(edges), lifted

    return num_vars, clauses


def run_cadical_drat(num_vars: int, clauses: list[list[int]], timeout_s: int = 15) -> tuple[str, int, int, float]:
    with tempfile.TemporaryDirectory() as tmpdir:
        cnf_path = Path(tmpdir) / "inst.cnf"
        drat_path = Path(tmpdir) / "proof.drat"
        with cnf_path.open("w") as f:
            f.write(f"p cnf {num_vars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        t0 = time.perf_counter()
        try:
            proc = subprocess.run(
                ["cadical", "--no-binary", str(cnf_path), str(drat_path)],
                capture_output=True,
                text=True,
                timeout=timeout_s,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return "TIMEOUT", -1, -1, float(timeout_s)
        dt = time.perf_counter() - t0
        assert proc.returncode == 20, f"Expected UNSAT, got {proc.returncode}"
        drat_lines = sum(1 for _ in drat_path.open())
        conflicts = 0
        for line in proc.stdout.splitlines():
            if line.startswith("c conflicts:"):
                conflicts = int(line.split()[2])
        return "UNSAT", conflicts, drat_lines, dt


def main() -> None:
    graphs = [
        ("Petersen GP(5,2)", make_gp(5, 2)),
        ("RandExp-10", nx.random_regular_graph(3, 10, seed=110)),
        ("Möbius-16", make_mobius(8)),
        ("GP(8,3)", make_gp(8, 3)),
        ("RandExp-16", nx.random_regular_graph(3, 16, seed=116)),
        ("Bottleneck-16", make_bottleneck_3regular(8, seed=42)),
        ("GP(10,3)", make_gp(10, 3)),
        ("RandExp-20", nx.random_regular_graph(3, 20, seed=120)),
        ("Bottleneck-20", make_bottleneck_3regular(10, seed=42)),
    ]
    print(f"{'Graph':<16} | {'n':>3} | {'Linear DRAT':>11} | {'OR-Lift Conf':>12} | {'OR-Lift DRAT':>12} | {'Lift/Lin':>8}")
    print("-" * 78)
    for name, g in graphs:
        nv_lin, cl_lin = tseitin_cnf(g, or_lift=False)
        _, _, drat_lin, _ = run_cadical_drat(nv_lin, cl_lin)
        nv_or, cl_or = tseitin_cnf(g, or_lift=True)
        st, conf_or, drat_or, _ = run_cadical_drat(nv_or, cl_or)
        ratio = f"{drat_or / max(drat_lin, 1):.2f}x" if st == "UNSAT" else "TIMEOUT"
        print(f"{name:<16} | {g.number_of_nodes():>3} | {drat_lin:>11} | {conf_or:>12} | {drat_or:>12} | {ratio:>8}")


if __name__ == "__main__":
    main()
