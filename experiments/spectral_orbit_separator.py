#!/usr/bin/env python3
"""
Loop 3b Experiment: Spectral & Triangle-Orbit Separators vs. GI-SAT
===================================================================
Tests where local triangle-neighborhood spectrum spec(G[N(v)]) and
global spectrum spec(A(G)) succeed vs. fail (CFI cospectral pairs),
and compares runtime against pynauty canonical labeling and CaDiCaL DRAT.
"""

import time
from itertools import combinations, product

import networkx as nx
import numpy as np
import pynauty


def make_shrikhande() -> nx.Graph:
    g = nx.Graph()
    gens = [(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)]
    nodes = [(i, j) for i in range(4) for j in range(4)]
    idx = {v: k for k, v in enumerate(nodes)}
    for i, j in nodes:
        u = idx[(i, j)]
        for di, dj in gens:
            g.add_edge(u, idx[((i + di) % 4, (j + dj) % 4)])
    return g


def make_rook4x4() -> nx.Graph:
    return nx.convert_node_labels_to_integers(nx.cartesian_product(nx.complete_graph(4), nx.complete_graph(4)))


def make_cfi_pair(base: nx.Graph) -> tuple[nx.Graph, nx.Graph]:
    nodes = sorted(base.nodes())
    edges = [tuple(sorted(e)) for e in base.edges()]
    inc = {v: sorted([e for e in edges if v in e]) for v in nodes}

    def build(twist: bool) -> nx.Graph:
        g = nx.Graph()
        edge_v: dict[tuple[tuple[int, int], int, int], int] = {}
        vid = 0
        for e in edges:
            u0, u1, w0, w1 = vid, vid + 1, vid + 2, vid + 3
            vid += 4
            g.add_edge(u0, w0)
            g.add_edge(u1, w1)
            edge_v[(e, e[0], 0)] = u0
            edge_v[(e, e[0], 1)] = u1
            edge_v[(e, e[1], 0)] = w0
            edge_v[(e, e[1], 1)] = w1
        for v in nodes:
            parity = 1 if (twist and v == nodes[0]) else 0
            for a0, a1, a2 in product([0, 1], repeat=3):
                if (a0 + a1 + a2) % 2 == parity:
                    gv = vid
                    vid += 1
                    for e, bit in zip(inc[v], (a0, a1, a2)):
                        g.add_edge(gv, edge_v[(e, v, bit)])
        return g

    return build(False), build(True)


def local_nbr_spec_multiset(g: nx.Graph) -> list[tuple[float, ...]]:
    sigs = []
    for v in sorted(g.nodes()):
        nbrs = sorted(g.neighbors(v))
        sub = g.subgraph(nbrs)
        eigs = np.round(np.sort(np.linalg.eigvalsh(nx.to_numpy_array(sub, dtype=float))), 6)
        sigs.append(tuple(float(x) for x in eigs))
    return sorted(sigs)


def ball_spec_multiset(g: nx.Graph, radius: int) -> list[tuple[float, ...]]:
    sigs = []
    for v in sorted(g.nodes()):
        nodes = sorted(nx.single_source_shortest_path_length(g, v, cutoff=radius).keys())
        sub = g.subgraph(nodes)
        eigs = np.round(np.sort(np.linalg.eigvalsh(nx.to_numpy_array(sub, dtype=float))), 6)
        sigs.append(tuple(float(x) for x in eigs))
    return sorted(sigs)


def pynauty_iso_ms(g1: nx.Graph, g2: nx.Graph) -> tuple[bool, float]:
    def to_pn(g: nx.Graph) -> pynauty.Graph:
        n = g.number_of_nodes()
        return pynauty.Graph(n, False, {u: list(g.neighbors(u)) for u in range(n)})
    t0 = time.perf_counter()
    res = pynauty.isomorphic(to_pn(g1), to_pn(g2))
    return res, (time.perf_counter() - t0) * 1000.0


def main() -> None:
    shr, rook = make_shrikhande(), make_rook4x4()
    x0_k4, x1_k4 = make_cfi_pair(nx.convert_node_labels_to_integers(nx.complete_graph(4)))
    x0_k33, x1_k33 = make_cfi_pair(nx.convert_node_labels_to_integers(nx.complete_bipartite_graph(3, 3)))

    for label, g1, g2 in [
        ("Shrikhande vs Rook4x4", shr, rook),
        ("CFI(K4) X0 vs X1", x0_k4, x1_k4),
        ("CFI(K3,3) X0 vs X1", x0_k33, x1_k33),
    ]:
        e1 = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(g1, dtype=float)))
        e2 = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(g2, dtype=float)))
        global_diff = float(np.max(np.abs(e1 - e2)))
        nbr_eq = local_nbr_spec_multiset(g1) == local_nbr_spec_multiset(g2)
        b2_eq = ball_spec_multiset(g1, 2) == ball_spec_multiset(g2, 2)
        b3_eq = ball_spec_multiset(g1, 3) == ball_spec_multiset(g2, 3)
        iso, ms = pynauty_iso_ms(g1, g2)
        print(f"{label}:")
        print(f"  Global Spec Diff = {global_diff:.2e} | N(v) Spec Equal? {nbr_eq} | Ball-2 Equal? {b2_eq} | Ball-3 Equal? {b3_eq}")
        print(f"  pynauty isomorphic? {iso} ({ms:.3f} ms)")


if __name__ == "__main__":
    main()
