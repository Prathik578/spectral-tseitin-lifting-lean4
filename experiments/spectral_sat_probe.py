#!/usr/bin/env python3
"""
Spectral Symmetry & DRAT Proof Complexity Probe
================================================
Compares Tseitin UNSAT formulas on:
  1. High-expansion 3-regular graphs (random 3-regular)
  2. Low-expansion 3-regular graphs (two halves joined by a 2-edge bridge)

Measures:
  - Spectral gap (3 - lambda_2) of the underlying graph G
  - Singular values of the signed CNF incidence matrix B(Phi)
  - CaDiCaL conflicts, decisions, and DRAT proof line count
"""

import itertools
import subprocess
import tempfile
from pathlib import Path

import networkx as nx
import numpy as np


def make_bottleneck_3regular(half_n: int) -> nx.Graph:
    """Create a connected 3-regular graph on 2*half_n vertices with a 2-edge cut."""
    assert half_n >= 4 and half_n % 2 == 0, "half_n must be even >= 4"
    g1 = nx.random_regular_graph(3, half_n, seed=42)
    g2 = nx.random_regular_graph(3, half_n, seed=99)
    e1 = next(iter(g1.edges()))
    e2 = next(iter(g2.edges()))
    g1.remove_edge(*e1)
    g2.remove_edge(*e2)
    g = nx.disjoint_union(g1, g2)
    u1, v1 = e1
    u2, v2 = e2[0] + half_n, e2[1] + half_n
    g.add_edge(u1, u2)
    g.add_edge(v1, v2)
    return g


def tseitin_cnf(g: nx.Graph) -> tuple[int, list[list[int]], np.ndarray]:
    """
    Build Tseitin UNSAT CNF on graph g:
      - Variable x_e in {1..|E|} for each edge e
      - Vertex 0 has charge 1 (odd parity); all other vertices have charge 0 (even parity)
    """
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
                clause = [(-v if b == 1 else v) for v, b in zip(inc_vars, bits)]
                clauses.append(clause)

    B = np.zeros((len(clauses), len(edges)), dtype=float)
    for r, cl in enumerate(clauses):
        for lit in cl:
            B[r, abs(lit) - 1] = 1.0 if lit > 0 else -1.0

    return len(edges), clauses, B


def run_cadical_drat(num_vars: int, clauses: list[list[int]]) -> dict[str, int]:
    """Write DIMACS CNF, run CaDiCaL with DRAT proof output, and parse stats."""
    with tempfile.TemporaryDirectory() as tmpdir:
        cnf_path = Path(tmpdir) / "inst.cnf"
        drat_path = Path(tmpdir) / "proof.drat"
        with cnf_path.open("w") as f:
            f.write(f"p cnf {num_vars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")

        proc = subprocess.run(
            ["cadical", "--no-binary", str(cnf_path), str(drat_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        drat_lines = sum(1 for _ in drat_path.open()) if drat_path.exists() else 0
        conflicts = 0
        decisions = 0
        for line in proc.stdout.splitlines():
            if line.startswith("c conflicts:"):
                conflicts = int(line.split()[2])
            elif line.startswith("c decisions:"):
                decisions = int(line.split()[2])
        return {
            "exit_code": proc.returncode,
            "conflicts": conflicts,
            "decisions": decisions,
            "drat_lines": drat_lines,
        }


def spectral_stats(g: nx.Graph, B: np.ndarray) -> tuple[float, float, float]:
    adj = nx.to_numpy_array(g, dtype=float)
    eigs = np.sort(np.linalg.eigvalsh(adj))[::-1]
    spectral_gap = float(eigs[0] - eigs[1])
    svals = np.linalg.svd(B, compute_uv=False)
    return spectral_gap, float(svals[0]), float(svals[-1])


def main() -> None:
    print(f"{'n':>4} | {'Type':<10} | {'Gap(d-l2)':>9} | {'s_max(B)':>8} | {'Conflicts':>9} | {'DRAT Lines':>10}")
    print("-" * 66)
    for half_n in [6, 8, 10, 12, 14]:
        n = 2 * half_n
        g_exp = nx.random_regular_graph(3, n, seed=100 + n)
        g_bot = make_bottleneck_3regular(half_n)

        for label, g in [("Expander", g_exp), ("Bottleneck", g_bot)]:
            nvars, clauses, B = tseitin_cnf(g)
            gap, smax, _ = spectral_stats(g, B)
            stats = run_cadical_drat(nvars, clauses)
            assert stats["exit_code"] == 20, f"Expected UNSAT (20), got {stats['exit_code']}"
            print(
                f"{n:>4} | {label:<10} | {gap:>9.4f} | {smax:>8.3f} | "
                f"{stats['conflicts']:>9} | {stats['drat_lines']:>10}"
            )


if __name__ == "__main__":
    main()
