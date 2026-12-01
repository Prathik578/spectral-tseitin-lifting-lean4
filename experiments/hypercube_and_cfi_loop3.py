#!/usr/bin/env python3
"""
Loop 3 Experiment:
  Part A: Uncolored (Degree-Only) CFI Non-Isomorphism SAT on K4 & K3,3
          vs Color-Refined CFI — measuring the true WL-blind symmetry explosion.
  Part B: Tseitin UNSAT on Hypercubes Q_3 (d=3) & Q_4 (d=4) + Spectral Gap check.
"""

import itertools
import subprocess
import tempfile
import time
from itertools import combinations, product
from pathlib import Path

import networkx as nx
import numpy as np


def make_cfi_pair(base: nx.Graph) -> tuple[nx.Graph, nx.Graph, list[list[int]]]:
    nodes = sorted(base.nodes())
    edges = [tuple(sorted(e)) for e in base.edges()]
    inc = {v: sorted([e for e in edges if v in e]) for v in nodes}

    def build_exact(twist_v0: bool) -> tuple[nx.Graph, list[list[int]]]:
        g = nx.Graph()
        classes: list[list[int]] = []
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
    color_classes: list[list[int]],
) -> tuple[int, list[list[int]]]:
    n = g1.number_of_nodes()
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
    for cls in color_classes:
        for u in cls:
            clauses.append([var_map[(u, v)] for v in cls])
            for v1, v2 in combinations(cls, 2):
                clauses.append([-var_map[(u, v1)], -var_map[(u, v2)]])
        for v in cls:
            clauses.append([var_map[(u, v)] for u in cls])
            for u1, u2 in combinations(cls, 2):
                clauses.append([-var_map[(u1, v)], -var_map[(u2, v)]])

    for u1, u2 in combinations(range(n), 2):
        adj1 = g1.has_edge(u1, u2)
        for v1 in class_of[u1]:
            for v2 in class_of[u2]:
                if v1 == v2:
                    continue
                if adj1 != g2.has_edge(v1, v2):
                    clauses.append([-var_map[(u1, v1)], -var_map[(u2, v2)]])

    return vid - 1, clauses


def run_cadical_drat(num_vars: int, clauses: list[list[int]], timeout_s: int = 15) -> dict:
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
            return {"status": f"TIMEOUT(>{timeout_s}s)", "conflicts": -1, "drat": -1, "sec": timeout_s}
        dt = time.perf_counter() - t0
        drat_lines = sum(1 for _ in drat_path.open()) if proc.returncode == 20 else 0
        conflicts = 0
        for line in proc.stdout.splitlines():
            if line.startswith("c conflicts:"):
                conflicts = int(line.split()[2])
        return {"status": "UNSAT" if proc.returncode == 20 else f"RC={proc.returncode}", "conflicts": conflicts, "drat": drat_lines, "sec": dt}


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


def main() -> None:
    print("=== PART A: Color-Refined vs. Uncolored (Degree-Only) CFI Non-Isomorphism ===")
    for name, base in [("K4", nx.complete_graph(4)), ("K3,3", nx.complete_bipartite_graph(3, 3))]:
        base = nx.convert_node_labels_to_integers(base)
        x0, x1, cls_refined = make_cfi_pair(base)
        deg2 = [v for v in x0.nodes() if x0.degree(v) == 2]
        deg3 = [v for v in x0.nodes() if x0.degree(v) == 3]
        cls_deg_only = [deg2, deg3]

        nv_r, cl_r = gi_sat_cnf(x0, x1, cls_refined)
        res_r = run_cadical_drat(nv_r, cl_r, timeout_s=15)
        nv_d, cl_d = gi_sat_cnf(x0, x1, cls_deg_only)
        res_d = run_cadical_drat(nv_d, cl_d, timeout_s=15)
        print(
            f"{name:<6} | Refined (vars={nv_r:>3}): {res_r['status']:<12} conf={res_r['conflicts']:>6}, DRAT={res_r['drat']:>7} "
            f"| Deg-Only (vars={nv_d:>4}): {res_d['status']:<12} conf={res_d['conflicts']:>6}, DRAT={res_d['drat']:>7} ({res_d['sec']:.2f}s)"
        )

    print("\n=== PART B: Hypercube Q_n Tseitin UNSAT ===")
    for dim in [3, 4]:
        q = nx.convert_node_labels_to_integers(nx.hypercube_graph(dim))
        eigs = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(q, dtype=float)))[::-1]
        gap = float(eigs[0] - eigs[1])
        nv, cl = tseitin_cnf(q)
        res = run_cadical_drat(nv, cl, timeout_s=15)
        print(f"Q_{dim} (n={q.number_of_nodes():>2}, d={dim}, gap={gap:.3f}): {res['status']} conf={res['conflicts']:>7}, DRAT={res['drat']:>8} ({res['sec']:.2f}s)")


if __name__ == "__main__":
    main()
