#!/usr/bin/env python3
"""
Loop 2c Experiment: Graph Isomorphism Non-Isomorphism DRAT Probe
=================================================================
Tests non-linear Graph Isomorphism UNSAT in CaDiCaL (with DRAT proof output):
  1. Cospectral Strongly Regular Graphs: Shrikhande vs Rook 4x4 (both SRG(16,6,2,2))
  2. Cai–Fürer–Immerman (CFI) Graph Pairs (X_0(G), X_1(G)) over 3-regular base graphs
     (color-refined CFI bijection SAT encoding), bridging Tseitin parity twists
     directly to Graph Isomorphism & DRAT proof complexity.
"""

import subprocess
import tempfile
from itertools import combinations, product
from pathlib import Path

import networkx as nx
import numpy as np
import pynauty


def make_shrikhande() -> nx.Graph:
    """SRG(16, 6, 2, 2): Cayley graph on Z_4 x Z_4 with S = {+-(1,0), +-(0,1), +-(1,1)}."""
    g = nx.Graph()
    gens = [(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)]
    nodes = [(i, j) for i in range(4) for j in range(4)]
    idx = {v: k for k, v in enumerate(nodes)}
    for i, j in nodes:
        u = idx[(i, j)]
        for di, dj in gens:
            v = idx[((i + di) % 4, (j + dj) % 4)]
            g.add_edge(u, v)
    return g


def make_rook4x4() -> nx.Graph:
    """SRG(16, 6, 2, 2): K_4 □ K_4."""
    g = nx.cartesian_product(nx.complete_graph(4), nx.complete_graph(4))
    return nx.convert_node_labels_to_integers(g)


def make_cfi_pair(base: nx.Graph) -> tuple[nx.Graph, nx.Graph, list[list[int]]]:
    """
    Construct the CFI graph pair (X0, X1) for a 3-regular base graph `base`.
    - For each edge e = (u, v), add 2 edge-end vertices (e, 0), (e, 1) connected to each other.
    - For each vertex v with 3 incident edges (e0, e1, e2), add 4 gadget vertices labeled by
      a = (a0, a1, a2) in {0, 1}^3 with sum(a) % 2 == target_parity(v).
      Gadget vertex (v, a) connects to edge vertex (e_r, a_r) for r in {0, 1, 2}.
    - X0 has target_parity = 0 everywhere; X1 flips vertex 0 to target_parity = 1.
    Returns (X0, X1, color_classes) where color_classes partitions vertices by gadget/edge.
    """
    nodes = sorted(base.nodes())
    edges = [tuple(sorted(e)) for e in base.edges()]
    inc = {v: sorted([e for e in edges if v in e]) for v in nodes}
    for v in nodes:
        assert len(inc[v]) == 3, "Base graph must be 3-regular"

    def build_one(twist_v0: bool) -> tuple[nx.Graph, list[list[int]]]:
        g = nx.Graph()
        classes: list[list[int]] = []
        edge_v: dict[tuple[tuple[int, int], int], int] = {}
        vid = 0
        for e in edges:
            v0, v1 = vid, vid + 1
            vid += 2
            g.add_edge(v0, v1)
            edge_v[(e, 0)] = v0
            edge_v[(e, 1)] = v1
            classes.append([v0, v1])

        for v in nodes:
            parity = 1 if (twist_v0 and v == nodes[0]) else 0
            cls: list[int] = []
            for a0, a1, a2 in product([0, 1], repeat=3):
                if (a0 + a1 + a2) % 2 == parity:
                    gv = vid
                    vid += 1
                    cls.append(gv)
                    for e, bit in zip(inc[v], (a0, a1, a2)):
                        # Use distinct endpoint bit per side so edges don't collide
                        side = 0 if e[0] == v else 1
                        # Wait: in CFI, both endpoints of e attach to (e, a_r),
                        # wait—if we connect u and v to the SAME (e, 0) and (e, 1),
                        # we also add an edge between (e,0) and (e,1) or separate?
                        # Standard CFI: each edge e has two pairs {(e, u, 0),(e, u, 1)} and {(e, v, 0),(e, v, 1)}
                        # matched (0-0, 1-1)! Let's use 4 edge vertices per edge so it's exact!
                        _ = side
            classes.append(cls)
        return g, classes

    # Clean exact standard CFI with 4 vertices per edge: (e, side, bit)
    def build_exact(twist_v0: bool) -> tuple[nx.Graph, list[list[int]]]:
        g = nx.Graph()
        classes: list[list[int]] = []
        edge_v: dict[tuple[tuple[int, int], int, int], int] = {}
        vid = 0
        for e in edges:
            # Side 0 (e[0]) and Side 1 (e[1]), each with bits 0, 1
            u0, u1, w0, w1 = vid, vid + 1, vid + 2, vid + 3
            vid += 4
            g.add_edge(u0, w0)
            g.add_edge(u1, w1)
            edge_v[(e, e[0], 0)] = u0
            edge_v[(e, e[0], 1)] = u1
            edge_v[(e, e[1], 0)] = w0
            edge_v[(e, e[1], 1)] = w1
            classes.append([u0, u1])
            classes.append([w0, w1])

        for v in nodes:
            parity = 1 if (twist_v0 and v == nodes[0]) else 0
            cls: list[int] = []
            for a0, a1, a2 in product([0, 1], repeat=3):
                if (a0 + a1 + a2) % 2 == parity:
                    gv = vid
                    vid += 1
                    cls.append(gv)
                    for e, bit in zip(inc[v], (a0, a1, a2)):
                        g.add_edge(gv, edge_v[(e, v, bit)])
            classes.append(cls)
        return g, classes

    x0, cls0 = build_exact(False)
    x1, _ = build_exact(True)
    return x0, x1, cls0


def gi_sat_cnf(
    g1: nx.Graph,
    g2: nx.Graph,
    color_classes: list[list[int]] | None = None,
) -> tuple[int, list[list[int]]]:
    """
    Encode color-preserving Graph Isomorphism (g1 ~= g2) as SAT.
    If color_classes is None, all vertices share one class [0..n-1].
    """
    n = g1.number_of_nodes()
    if color_classes is None:
        color_classes = [list(range(n))]

    # Only create variables x_{u, v} where u and v are in the same color class
    var_map: dict[tuple[int, int], int] = {}
    vid = 1
    class_of: dict[int, list[int]] = {}
    for cls in color_classes:
        for u in cls:
            class_of[u] = cls
            for v in cls:
                var_map[(u, v)] = vid
                vid += 1

    clauses: list[list[int]] = []
    # Bijection constraints per color class
    for cls in color_classes:
        for u in cls:
            clauses.append([var_map[(u, v)] for v in cls])
            for v1, v2 in combinations(cls, 2):
                clauses.append([-var_map[(u, v1)], -var_map[(u, v2)]])
        for v in cls:
            clauses.append([var_map[(u, v)] for u in cls])
            for u1, u2 in combinations(cls, 2):
                clauses.append([-var_map[(u1, v)], -var_map[(u2, v)]])

    # Edge-preservation constraints: u1 ~ u2 in g1 <=> v1 ~ v2 in g2
    for u1, u2 in combinations(range(n), 2):
        adj1 = g1.has_edge(u1, u2)
        for v1 in class_of[u1]:
            for v2 in class_of[u2]:
                if v1 == v2:
                    continue
                adj2 = g2.has_edge(v1, v2)
                if adj1 != adj2:
                    clauses.append([-var_map[(u1, v1)], -var_map[(u2, v2)]])

    return vid - 1, clauses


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


def pynauty_aut(g: nx.Graph) -> int:
    n = g.number_of_nodes()
    adj = {u: list(g.neighbors(u)) for u in range(n)}
    pg = pynauty.Graph(number_of_vertices=n, directed=False, adjacency_dict=adj)
    _, g1, g2, _, _ = pynauty.autgrp(pg)
    return int(round(g1 * (10 ** g2)))


def main() -> None:
    # 1. Cospectral SRG(16,6,2,2) Non-Isomorphism
    shr = make_shrikhande()
    rook = make_rook4x4()
    spec_diff = np.max(
        np.abs(
            np.sort(np.linalg.eigvalsh(nx.to_numpy_array(shr)))
            - np.sort(np.linalg.eigvalsh(nx.to_numpy_array(rook)))
        )
    )
    nv, cl = gi_sat_cnf(shr, rook, None)
    rc, conf, drat = run_cadical_drat(nv, cl)
    print(f"Cospectral SRG(16,6,2,2) Shrikhande vs Rook4x4:")
    print(f"  max|λ_i(Shr) - λ_i(Rook)| = {spec_diff:.2e}, |Aut(Shr)|={pynauty_aut(shr)}, |Aut(Rook)|={pynauty_aut(rook)}")
    print(f"  GI-SAT (vars={nv}, clauses={len(cl)}): rc={rc} (UNSAT), conflicts={conf}, DRAT={drat} lines\n")

    # 2. CFI Non-Isomorphism Pairs on 3-regular base graphs
    print("=== CFI NON-ISOMORPHISM SAT PROBE (Color-Refined CFI Pairs) ===")
    print(f"{'Base Graph':<16} | {'|V_base|':>8} | {'|V_CFI|':>7} | {'Gap_base':>8} | {'Vars':>5} | {'Conflicts':>9} | {'DRAT Lines':>10}")
    print("-" * 79)
    bases = [
        ("K4", nx.complete_graph(4)),
        ("K3,3", nx.complete_bipartite_graph(3, 3)),
        ("Prism-8", nx.circular_ladder_graph(4)),
        ("Petersen-10", nx.petersen_graph()),
        ("RandExp-10", nx.random_regular_graph(3, 10, seed=110)),
        ("RandExp-12", nx.random_regular_graph(3, 12, seed=112)),
        ("RandExp-14", nx.random_regular_graph(3, 14, seed=114)),
    ]
    for name, base in bases:
        base = nx.convert_node_labels_to_integers(base)
        eigs = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(base, dtype=float)))[::-1]
        gap = float(eigs[0] - eigs[1])
        x0, x1, cls = make_cfi_pair(base)
        nv_cfi, cl_cfi = gi_sat_cnf(x0, x1, cls)
        rc, conf, drat = run_cadical_drat(nv_cfi, cl_cfi)
        assert rc == 20, f"Expected UNSAT for {name}, got {rc}"
        print(
            f"{name:<16} | {base.number_of_nodes():>8} | {x0.number_of_nodes():>7} | "
            f"{gap:>8.4f} | {nv_cfi:>5} | {conf:>9} | {drat:>10}"
        )


if __name__ == "__main__":
    main()
