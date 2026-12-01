#!/usr/bin/env python3
"""
Orbit-Symmetry, Spectral Gap, and CaDiCaL DRAT Proof Complexity Probe
======================================================================
Tests Tseitin UNSAT across three 3-regular graph regimes:
  1. High-Symmetry Cayley / Generalized Petersen / Prism Graphs (large |Aut|, few orbits)
  2. Random 3-Regular Expanders (|Aut| ≈ 1, high spectral gap)
  3. Bottleneck 3-Regular Graphs (low spectral gap, 2-edge cut)

Uses pynauty for exact |Aut(G)| and vertex/edge orbit counts, numpy for spectral gap (3 - lambda_2),
and CaDiCaL for DRAT proof generation.
"""

import itertools
import subprocess
import tempfile
from pathlib import Path

import networkx as nx
import numpy as np
import pynauty


def make_bottleneck_3regular(half_n: int, seed: int = 42) -> nx.Graph:
    assert half_n >= 4 and half_n % 2 == 0
    g1 = nx.random_regular_graph(3, half_n, seed=seed)
    g2 = nx.random_regular_graph(3, half_n, seed=seed + 57)
    e1 = next(iter(g1.edges()))
    e2 = next(iter(g2.edges()))
    g1.remove_edge(*e1)
    g2.remove_edge(*e2)
    g = nx.disjoint_union(g1, g2)
    g.add_edge(e1[0], e2[0] + half_n)
    g.add_edge(e1[1], e2[1] + half_n)
    return g


def make_generalized_petersen(n_half: int, k: int) -> nx.Graph:
    """GP(n_half, k) is 3-regular on 2*n_half vertices (for k < n_half/2)."""
    g = nx.Graph()
    for i in range(n_half):
        g.add_edge(i, (i + 1) % n_half)
        g.add_edge(i, i + n_half)
        g.add_edge(i + n_half, ((i + k) % n_half) + n_half)
    return g


def make_mobius_ladder(n_half: int) -> nx.Graph:
    """3-regular circulant-like Möbius ladder on 2*n_half vertices."""
    g = nx.Graph()
    n = 2 * n_half
    for i in range(n):
        g.add_edge(i, (i + 1) % n)
        g.add_edge(i, (i + n_half) % n)
    return g


def aut_stats(g: nx.Graph) -> tuple[int, int]:
    """Return (|Aut(G)|, num_vertex_orbits) via pynauty."""
    nodes = sorted(g.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    adj = {idx[u]: [idx[v] for v in g.neighbors(u)] for u in nodes}
    pg = pynauty.Graph(number_of_vertices=len(nodes), directed=False, adjacency_dict=adj)
    _, grpsize1, grpsize2, orbits, numorbits = pynauty.autgrp(pg)
    aut_size = int(round(grpsize1 * (10 ** grpsize2)))
    return aut_size, int(numorbits)


def tseitin_cnf(g: nx.Graph) -> tuple[int, list[list[int]]]:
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
    return len(edges), clauses


def run_cadical_drat(num_vars: int, clauses: list[list[int]]) -> tuple[int, int]:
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
        assert proc.returncode == 20, f"Expected UNSAT (20), got {proc.returncode}"
        drat_lines = sum(1 for _ in drat_path.open())
        conflicts = 0
        for line in proc.stdout.splitlines():
            if line.startswith("c conflicts:"):
                conflicts = int(line.split()[2])
        return conflicts, drat_lines


def spectral_gap(g: nx.Graph) -> float:
    eigs = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(g, dtype=float)))[::-1]
    return float(eigs[0] - eigs[1])


def main() -> None:
    benchmarks: list[tuple[str, nx.Graph]] = [
        ("Petersen GP(5,2)", make_generalized_petersen(5, 2)),
        ("RandExp-10", nx.random_regular_graph(3, 10, seed=110)),
        ("MöbiusLadder-16", make_mobius_ladder(8)),
        ("GP(8,3)", make_generalized_petersen(8, 3)),
        ("RandExp-16", nx.random_regular_graph(3, 16, seed=116)),
        ("Bottleneck-16", make_bottleneck_3regular(8, seed=42)),
        ("GP(10,3)", make_generalized_petersen(10, 3)),
        ("RandExp-20", nx.random_regular_graph(3, 20, seed=120)),
        ("Bottleneck-20", make_bottleneck_3regular(10, seed=42)),
        ("GP(12,5)", make_generalized_petersen(12, 5)),
        ("MöbiusLadder-24", make_mobius_ladder(12)),
        ("RandExp-24", nx.random_regular_graph(3, 24, seed=124)),
        ("Bottleneck-24", make_bottleneck_3regular(12, seed=42)),
        ("GP(14,5)", make_generalized_petersen(14, 5)),
        ("RandExp-28", nx.random_regular_graph(3, 28, seed=128)),
        ("Bottleneck-28", make_bottleneck_3regular(14, seed=42)),
    ]

    print(
        f"{'Graph':<18} | {'n':>3} | {'|Aut|':>8} | {'Orbits':>6} | "
        f"{'Gap(3-l2)':>9} | {'Conflicts':>9} | {'DRAT Lines':>10}"
    )
    print("-" * 79)
    for name, g in benchmarks:
        n = g.number_of_nodes()
        aut_sz, orbits = aut_stats(g)
        gap = spectral_gap(g)
        nvars, clauses = tseitin_cnf(g)
        conflicts, drat_lines = run_cadical_drat(nvars, clauses)
        print(
            f"{name:<18} | {n:>3} | {aut_sz:>8} | {orbits:>6} | "
            f"{gap:>9.4f} | {conflicts:>9} | {drat_lines:>10}"
        )


if __name__ == "__main__":
    main()
