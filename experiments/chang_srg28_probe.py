#!/usr/bin/env python3
"""
Day 3 Bonus Probe: Triangular Graph T(8) vs. Chang Graphs — SRG(28, 12, 6, 4)
==============================================================================
Seidel switching T(8) = L(K_8) by any 3-regular 8-vertex subgraph H of K_8 (12 edges!)
produces a 12-regular SRG(28, 12, 6, 4) cospectral with T(8).
Switching by K_4 ⊔ K_4, Q_3 (3-cube), and Möbius-8 yields the Chang graphs!
"""

import subprocess
import tempfile
import time
from itertools import combinations
from pathlib import Path

import networkx as nx
import numpy as np
import pynauty


def seidel_switch(g: nx.Graph, subset: set[int]) -> nx.Graph:
    h = g.copy()
    nodes = list(g.nodes())
    for u in subset:
        for v in nodes:
            if v not in subset:
                if h.has_edge(u, v):
                    h.remove_edge(u, v)
                else:
                    h.add_edge(u, v)
    return h


def make_t8_and_changs() -> dict[str, nx.Graph]:
    k8 = nx.complete_graph(8)
    t8_raw = nx.line_graph(k8)
    edges_k8 = sorted(t8_raw.nodes())
    idx = {e: i for i, e in enumerate(edges_k8)}
    t8 = nx.convert_node_labels_to_integers(t8_raw)

    # Three distinct 3-regular 8-vertex subgraphs H of K_8 (each has 12 edges):
    # 1) K4 + K4
    h_k4k4 = nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4))
    # 2) Q3 (3-cube / 4-prism)
    h_q3 = nx.convert_node_labels_to_integers(nx.hypercube_graph(3))
    # 3) Möbius ladder on 8 vertices (Wagner graph)
    h_mob = nx.Graph()
    for i in range(8):
        h_mob.add_edge(i, (i + 1) % 8)
        h_mob.add_edge(i, (i + 4) % 8)

    def sw(h_sub: nx.Graph) -> nx.Graph:
        sub = {idx[tuple(sorted(e))] for e in h_sub.edges()}
        return seidel_switch(t8, sub)

    return {
        "T(8)": t8,
        "Chang(K4+K4)": sw(h_k4k4),
        "Chang(Q3)": sw(h_q3),
        "Chang(Mob8)": sw(h_mob),
    }


def is_srg(g: nx.Graph) -> tuple[bool, tuple[int, int, int, int] | None]:
    n = g.number_of_nodes()
    degs = {d for _, d in g.degree()}
    if len(degs) != 1:
        return False, None
    d = next(iter(degs))
    lams, mus = set(), set()
    for u, v in combinations(g.nodes(), 2):
        common = len(set(g.neighbors(u)) & set(g.neighbors(v)))
        (lams if g.has_edge(u, v) else mus).add(common)
    if len(lams) == 1 and len(mus) == 1:
        return True, (n, d, next(iter(lams)), next(iter(mus)))
    return False, None


def local_nbr_spec(g: nx.Graph) -> list[tuple[float, ...]]:
    sigs = []
    for v in sorted(g.nodes()):
        nbrs = sorted(g.neighbors(v))
        eigs = np.round(np.sort(np.linalg.eigvalsh(nx.to_numpy_array(g.subgraph(nbrs), dtype=float))), 6)
        sigs.append(tuple(float(x) for x in eigs))
    return sorted(sigs)


def gi_sat_cnf(g1: nx.Graph, g2: nx.Graph) -> tuple[int, list[list[int]]]:
    n = g1.number_of_nodes()
    var = {(u, v): u * n + v + 1 for u in range(n) for v in range(n)}
    clauses: list[list[int]] = []
    for u in range(n):
        clauses.append([var[(u, v)] for v in range(n)])
        for v1, v2 in combinations(range(n), 2):
            clauses.append([-var[(u, v1)], -var[(u, v2)]])
    for v in range(n):
        clauses.append([var[(u, v)] for u in range(n)])
        for u1, u2 in combinations(range(n), 2):
            clauses.append([-var[(u1, v)], -var[(u2, v)]])
    for u1, u2 in combinations(range(n), 2):
        adj1 = g1.has_edge(u1, u2)
        for v1 in range(n):
            for v2 in range(n):
                if v1 != v2 and adj1 != g2.has_edge(v1, v2):
                    clauses.append([-var[(u1, v1)], -var[(u2, v2)]])
    return n * n, clauses


def run_cadical(num_vars: int, clauses: list[list[int]], timeout_s: int = 15):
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
                capture_output=True, text=True, timeout=timeout_s, check=False,
            )
        except subprocess.TimeoutExpired:
            return "TIMEOUT", -1, -1, float(timeout_s)
        dt = time.perf_counter() - t0
        drat = sum(1 for _ in drat_path.open()) if proc.returncode == 20 else 0
        conf = 0
        for line in proc.stdout.splitlines():
            if line.startswith("c conflicts:"):
                conf = int(line.split()[2])
        return ("UNSAT" if proc.returncode == 20 else f"RC={proc.returncode}"), conf, drat, dt


def main() -> None:
    gs = make_t8_and_changs()

    def to_pn(g):
        return pynauty.Graph(g.number_of_nodes(), False, {u: list(g.neighbors(u)) for u in g.nodes()})

    for name, g in gs.items():
        ok, params = is_srg(g)
        _, g1, g2, _, orbits = pynauty.autgrp(to_pn(g))
        aut = int(round(g1 * (10 ** g2)))
        print(f"{name:<13} | SRG? {ok} {params} | |Aut|={aut:>6} | Orbits={orbits}")

    t8 = gs["T(8)"]
    e_t8 = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(t8, dtype=float)))
    nv_t8 = local_nbr_spec(t8)
    print("\nT(8) vs Chang Graphs:")
    for name, g in list(gs.items())[1:]:
        e_g = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(g, dtype=float)))
        spec_diff = np.max(np.abs(e_t8 - e_g))
        t0 = time.perf_counter()
        iso = pynauty.isomorphic(to_pn(t8), to_pn(g))
        ms = (time.perf_counter() - t0) * 1000.0
        nv_eq = nv_t8 == local_nbr_spec(g)
        print(f"  T(8) vs {name:<13}: GlobalSpecDiff={spec_diff:.2e} | N(v)SpecEq={nv_eq} | Iso={iso} ({ms:.3f} ms)")

    # Run CaDiCaL GI-SAT on T(8) vs Chang(Mob8)
    nv, cl = gi_sat_cnf(t8, gs["Chang(Mob8)"])
    st, conf, drat, sec = run_cadical(nv, cl, timeout_s=15)
    print(f"\nCaDiCaL GI-SAT T(8) vs Chang(Mob8) (vars={nv}, clauses={len(cl)}): {st}, conf={conf}, DRAT={drat} ({sec:.2f}s)")


if __name__ == "__main__":
    main()
