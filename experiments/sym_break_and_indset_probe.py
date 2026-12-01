#!/usr/bin/env python3
"""
Loop 2 Experiment:
  Part A: Tseitin UNSAT with Stabilizer Symmetry-Breaking vs Raw CaDiCaL DRAT
  Part B: Non-Linear coNP-style Independent Set (|I| >= alpha(G) + 1) UNSAT
          across Symmetric (GP / Möbius), Random Expander, and Bottleneck graphs.
"""

import itertools
import subprocess
import tempfile
from pathlib import Path

import networkx as nx
import numpy as np
import pynauty
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195


def make_bottleneck_3regular(half_n: int, seed: int = 42) -> nx.Graph:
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
    g = nx.Graph()
    for i in range(n_half):
        g.add_edge(i, (i + 1) % n_half)
        g.add_edge(i, i + n_half)
        g.add_edge(i + n_half, ((i + k) % n_half) + n_half)
    return g


def make_mobius_ladder(n_half: int) -> nx.Graph:
    g = nx.Graph()
    n = 2 * n_half
    for i in range(n):
        g.add_edge(i, (i + 1) % n)
        g.add_edge(i, (i + n_half) % n)
    return g


def aut_and_stabilizer_0(g: nx.Graph) -> tuple[int, int, list[list[int]]]:
    """Return (|Aut(G)|, vertex_orbits, vertex_generators_fixing_0)."""
    nodes = sorted(g.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    adj = {idx[u]: [idx[v] for v in g.neighbors(u)] for u in nodes}
    # Coloring [0] vs rest gives Aut_0(G), the stabilizer of the odd-charge vertex 0
    pg_full = pynauty.Graph(number_of_vertices=len(nodes), directed=False, adjacency_dict=adj)
    _, g1, g2, _, numorbits = pynauty.autgrp(pg_full)
    aut_size = int(round(g1 * (10 ** g2)))

    pg_stab = pynauty.Graph(
        number_of_vertices=len(nodes),
        directed=False,
        adjacency_dict=adj,
        vertex_coloring=[{0}, set(range(1, len(nodes)))],
    )
    gens, _, _, _, _ = pynauty.autgrp(pg_stab)
    return aut_size, int(numorbits), gens


def spectral_gap(g: nx.Graph) -> float:
    eigs = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(g, dtype=float)))[::-1]
    return float(eigs[0] - eigs[1])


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


def add_lex_leader_perm(
    clauses: list[list[int]],
    perm_vars: list[tuple[int, int]],
    next_var: int,
) -> int:
    """
    Encode x <= perm(x) lexicographically over pairs (x_i, x_{perm(i)}).
    Standard Tseitin chain: e_0 = True; e_i -> (x_i <= y_i) and (e_{i+1} <-> (e_i and (x_i == y_i))).
    """
    prev_eq: int | None = None
    for x, y in perm_vars:
        if x == y:
            continue
        # If prev_eq holds (or first pair), enforce x <= y, i.e., (~x \/ y)
        if prev_eq is None:
            clauses.append([-x, y])
        else:
            clauses.append([-prev_eq, -x, y])
        # Define next_eq <-> (prev_eq /\ (x == y))
        nxt = next_var
        next_var += 1
        if prev_eq is None:
            # nxt <-> (x == y)
            clauses.append([-nxt, -x, y])
            clauses.append([-nxt, x, -y])
            clauses.append([nxt, x, y])
            clauses.append([nxt, -x, -y])
        else:
            clauses.append([-nxt, prev_eq])
            clauses.append([-nxt, -x, y])
            clauses.append([-nxt, x, -y])
            clauses.append([nxt, -prev_eq, x, y])
            clauses.append([nxt, -prev_eq, -x, -y])
        prev_eq = nxt
    return next_var


def tseitin_cnf(
    g: nx.Graph,
    stab_gens: list[list[int]] | None = None,
) -> tuple[int, list[list[int]]]:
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
    if stab_gens:
        for gen in stab_gens:
            # Induced permutation on edge variables
            perm_pairs: list[tuple[int, int]] = []
            for e_i, (u, v) in enumerate(edges, start=1):
                mapped = edge_idx[(gen[u], gen[v])]
                perm_pairs.append((e_i, mapped))
            num_vars = add_lex_leader_perm(clauses, perm_pairs, num_vars + 1) - 1

    return num_vars, clauses


def exact_alpha(g: nx.Graph) -> int:
    """Compute exact independence number alpha(G) via CaDiCaL."""
    n = g.number_of_nodes()
    base_clauses = [[-(u + 1), -(v + 1)] for u, v in g.edges()]
    lits = list(range(1, n + 1))
    best = 0
    for k in range(1, n + 1):
        cnf = CardEnc.atleast(lits=lits, bound=k, top_id=n, encoding=EncType.totalizer)
        with Cadical195(bootstrap_with=base_clauses + cnf.clauses) as s:
            if s.solve():
                best = k
            else:
                break
    return best


def indset_unsat_cnf(g: nx.Graph, k_unsat: int) -> tuple[int, list[list[int]]]:
    """Encode 'exists independent set of size >= k_unsat' (UNSAT when k_unsat = alpha(G)+1)."""
    n = g.number_of_nodes()
    clauses = [[-(u + 1), -(v + 1)] for u, v in g.edges()]
    lits = list(range(1, n + 1))
    card = CardEnc.atleast(lits=lits, bound=k_unsat, top_id=n, encoding=EncType.totalizer)
    clauses.extend(card.clauses)
    return max(n, card.nv), clauses


def main() -> None:
    graphs: list[tuple[str, nx.Graph]] = [
        ("Petersen GP(5,2)", make_generalized_petersen(5, 2)),
        ("GP(8,3)", make_generalized_petersen(8, 3)),
        ("MöbiusLadder-16", make_mobius_ladder(8)),
        ("RandExp-16", nx.random_regular_graph(3, 16, seed=116)),
        ("Bottleneck-16", make_bottleneck_3regular(8, seed=42)),
        ("GP(10,3)", make_generalized_petersen(10, 3)),
        ("RandExp-20", nx.random_regular_graph(3, 20, seed=120)),
        ("Bottleneck-20", make_bottleneck_3regular(10, seed=42)),
        ("GP(12,5)", make_generalized_petersen(12, 5)),
        ("MöbiusLadder-24", make_mobius_ladder(12)),
        ("RandExp-24", nx.random_regular_graph(3, 24, seed=124)),
        ("Bottleneck-24", make_bottleneck_3regular(12, seed=42)),
    ]

    print("=== PART A: Tseitin UNSAT (Raw vs. Stabilizer-0 Lex-Leader Symmetry Breaking) ===")
    print(f"{'Graph':<18} | {'|Aut_0|gens':>11} | {'Raw DRAT':>9} | {'SymBrk DRAT':>11} | {'Ratio':>7}")
    print("-" * 68)
    for name, g in graphs:
        _, _, gens = aut_and_stabilizer_0(g)
        nv_raw, cl_raw = tseitin_cnf(g, None)
        _, drat_raw = run_cadical_drat(nv_raw, cl_raw)
        nv_sym, cl_sym = tseitin_cnf(g, gens)
        _, drat_sym = run_cadical_drat(nv_sym, cl_sym)
        ratio = drat_raw / max(drat_sym, 1)
        print(f"{name:<18} | {len(gens):>11} | {drat_raw:>9} | {drat_sym:>11} | {ratio:>6.2f}x")

    print("\n=== PART B: Non-Linear NP-Hard Probe: Independent Set >= alpha(G)+1 UNSAT ===")
    print(f"{'Graph':<18} | {'n':>3} | {'Orbits':>6} | {'Gap':>6} | {'alpha':>5} | {'Conflicts':>9} | {'DRAT Lines':>10}")
    print("-" * 74)
    for name, g in graphs:
        n = g.number_of_nodes()
        _, orbits, _ = aut_and_stabilizer_0(g)
        gap = spectral_gap(g)
        alpha = exact_alpha(g)
        nv, cl = indset_unsat_cnf(g, alpha + 1)
        conflicts, drat_lines = run_cadical_drat(nv, cl)
        print(
            f"{name:<18} | {n:>3} | {orbits:>6} | {gap:>6.3f} | {alpha:>5} | "
            f"{conflicts:>9} | {drat_lines:>10}"
        )


if __name__ == "__main__":
    main()
