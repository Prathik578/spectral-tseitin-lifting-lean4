#!/usr/bin/env python3
"""
Loop 2b Experiment: Non-Bipartite Symmetric / SRG / Kneser Graphs
==================================================================
Tests non-linear NP/coNP-hard UNSAT problems (where F_2 Gaussian elimination fails):
  1. Independent Set >= alpha(G) + 1 UNSAT on non-bipartite symmetric graphs
     (Clebsch SRG(16,5,0,2), Kneser KG(7,2), Non-bipartite GP(11,2), GP(13,2), GP(15,2))
     vs Random Regular Graphs of matching (n, d).
  2. 3-Coloring UNSAT on 4-chromatic triangle-free / symmetric graphs
     (Mycielski M4/Grötzsch, Chvátal, Clebsch, Kneser KG(7,2), Flower Snark J5/J7).
"""

import subprocess
import tempfile
from itertools import combinations
from pathlib import Path

import networkx as nx
import numpy as np
import pynauty
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195


def make_gp(n_half: int, k: int) -> nx.Graph:
    g = nx.Graph()
    for i in range(n_half):
        g.add_edge(i, (i + 1) % n_half)
        g.add_edge(i, i + n_half)
        g.add_edge(i + n_half, ((i + k) % n_half) + n_half)
    return g


def make_clebsch() -> nx.Graph:
    """Clebsch graph SRG(16, 5, 0, 2): folded 5-cube (vertices in F_2^4, edges diff Hamming weight 1 or 4)."""
    g = nx.Graph()
    for x in range(16):
        g.add_node(x)
    for x, y in combinations(range(16), 2):
        hw = (x ^ y).bit_count()
        if hw in (1, 4):
            g.add_edge(x, y)
    return g


def make_kneser(n: int, k: int) -> nx.Graph:
    """Kneser graph KG(n, k): vertices = k-subsets of [n], edges = disjoint subsets."""
    subs = list(combinations(range(n), k))
    g = nx.Graph()
    for i in range(len(subs)):
        g.add_node(i)
    for i, j in combinations(range(len(subs)), 2):
        if set(subs[i]).isdisjoint(subs[j]):
            g.add_edge(i, j)
    return g


def make_flower_snark(m: int) -> nx.Graph:
    """Flower snark J_m (odd m >= 5): 3-regular, 4-edge-chromatic, 4*m vertices."""
    g = nx.Graph()
    for i in range(m):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        g.add_edge(b, a)
        g.add_edge(b, c)
        g.add_edge(b, d)
    for i in range(m):
        nxt = (i + 1) % m
        g.add_edge(4 * i, 4 * nxt)
        if i < m - 1:
            g.add_edge(4 * i + 2, 4 * nxt + 2)
            g.add_edge(4 * i + 3, 4 * nxt + 3)
        else:
            # Twist on last wrap-around
            g.add_edge(4 * i + 2, 4 * nxt + 3)
            g.add_edge(4 * i + 3, 4 * nxt + 2)
    return g


def aut_stats(g: nx.Graph) -> tuple[int, int]:
    nodes = sorted(g.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    adj = {idx[u]: [idx[v] for v in g.neighbors(u)] for u in nodes}
    pg = pynauty.Graph(number_of_vertices=len(nodes), directed=False, adjacency_dict=adj)
    _, g1, g2, _, orbits = pynauty.autgrp(pg)
    return int(round(g1 * (10 ** g2))), int(orbits)


def spectral_gap(g: nx.Graph) -> float:
    eigs = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(g, dtype=float)))[::-1]
    return float(eigs[0] - eigs[1])


def run_cadical_drat(num_vars: int, clauses: list[list[int]]) -> tuple[int, int, int]:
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
        drat_lines = sum(1 for _ in drat_path.open()) if proc.returncode == 20 else 0
        conflicts = 0
        for line in proc.stdout.splitlines():
            if line.startswith("c conflicts:"):
                conflicts = int(line.split()[2])
        return proc.returncode, conflicts, drat_lines


def exact_alpha(g: nx.Graph) -> int:
    n = g.number_of_nodes()
    base = [[-(u + 1), -(v + 1)] for u, v in g.edges()]
    lits = list(range(1, n + 1))
    best = 0
    for k in range(1, n + 1):
        cnf = CardEnc.atleast(lits=lits, bound=k, top_id=n, encoding=EncType.totalizer)
        with Cadical195(bootstrap_with=base + cnf.clauses) as s:
            if s.solve():
                best = k
            else:
                break
    return best


def coloring_cnf(g: nx.Graph, num_colors: int) -> tuple[int, list[list[int]]]:
    nodes = sorted(g.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    clauses: list[list[int]] = []

    def var(u_i: int, c: int) -> int:
        return u_i * num_colors + c + 1

    for u in range(len(nodes)):
        clauses.append([var(u, c) for c in range(num_colors)])
        for c1, c2 in combinations(range(num_colors), 2):
            clauses.append([-var(u, c1), -var(u, c2)])
    for u, v in g.edges():
        ui, vi = idx[u], idx[v]
        for c in range(num_colors):
            clauses.append([-var(ui, c), -var(vi, c)])
    return len(nodes) * num_colors, clauses


def main() -> None:
    print("=== NON-BIPARTITE INDEPENDENT SET >= alpha(G)+1 UNSAT ===")
    print(f"{'Graph':<18} | {'n':>3} | {'d':>2} | {'|Aut|':>8} | {'Gap':>6} | {'alpha':>5} | {'Conflicts':>9} | {'DRAT':>8}")
    print("-" * 76)
    pairs = [
        ("Clebsch SRG(16,5)", make_clebsch()),
        ("RandReg(16,5)", nx.random_regular_graph(5, 16, seed=77)),
        ("Kneser KG(7,2)", make_kneser(7, 2)),
        ("RandReg(21,10)", nx.random_regular_graph(10, 21, seed=77)),
        ("GP(11,2) non-bip", make_gp(11, 2)),
        ("RandReg(22,3)", nx.random_regular_graph(3, 22, seed=77)),
        ("GP(13,2) non-bip", make_gp(13, 2)),
        ("RandReg(26,3)", nx.random_regular_graph(3, 26, seed=77)),
    ]
    for name, g in pairs:
        n = g.number_of_nodes()
        d = g.degree(0)
        aut_sz, _ = aut_stats(g)
        gap = spectral_gap(g)
        alpha = exact_alpha(g)
        base = [[-(u + 1), -(v + 1)] for u, v in g.edges()]
        card = CardEnc.atleast(lits=list(range(1, n + 1)), bound=alpha + 1, top_id=n, encoding=EncType.totalizer)
        rc, conflicts, drat = run_cadical_drat(max(n, card.nv), base + card.clauses)
        assert rc == 20
        print(f"{name:<18} | {n:>3} | {d:>2} | {aut_sz:>8} | {gap:>6.3f} | {alpha:>5} | {conflicts:>9} | {drat:>8}")

    print("\n=== 3-COLORING UNSAT ON SYMMETRIC 4-CHROMATIC GRAPHS ===")
    print(f"{'Graph':<18} | {'n':>3} | {'|Aut|':>8} | {'Gap':>6} | {'Result':<6} | {'Conflicts':>9} | {'DRAT':>8}")
    print("-" * 70)
    col_graphs = [
        ("Grötzsch M4", nx.mycielski_graph(4)),
        ("Chvátal (12,4)", nx.chvatal_graph()),
        ("Clebsch SRG(16,5)", make_clebsch()),
        ("Kneser KG(7,2)", make_kneser(7, 2)),
        ("Mycielski M5", nx.mycielski_graph(5)),
    ]
    for name, g in col_graphs:
        n = g.number_of_nodes()
        aut_sz, _ = aut_stats(g)
        gap = spectral_gap(g)
        nv, cl = coloring_cnf(g, 3)
        rc, conflicts, drat = run_cadical_drat(nv, cl)
        res = "UNSAT" if rc == 20 else "SAT"
        print(f"{name:<18} | {n:>3} | {aut_sz:>8} | {gap:>6.3f} | {res:<6} | {conflicts:>9} | {drat:>8}")


if __name__ == "__main__":
    main()
