#!/usr/bin/env python3
"""
Day 3 Experiment:
  Part A: Cospectral Strongly Regular Graphs SRG(25, 12, 5, 6) — Paley(25) vs.
          Latin-Square / Intercalate-Switched L_3(5) (Non-Isomorphic, Identical Spectrum!)
          Tests N(v) triangle-neighborhood spectrum, pynauty, and CaDiCaL GI-SAT DRAT.
  Part B: OR-Lifted Tseitin under CaDiCaL Preprocessing Modes (Default vs --no-factor / --no-elim)
          to verify whether BVA/factoring or Congruence Closure defeats the non-linear lift.
"""

import itertools
import subprocess
import tempfile
import time
from itertools import combinations
from pathlib import Path

import networkx as nx
import numpy as np
import pynauty


def make_paley25() -> nx.Graph:
    """
    Paley(25) = SRG(25, 12, 5, 6) over GF(25) = F_5[x]/(x^2 - 2).
    Quadratic residues in GF(25)^* (2 is non-square in F_5, so x^2 - 2 is irreducible).
    """
    # Represent GF(25) elements as (a, b) in F_5^2 representing a + b*sqrt(2)
    elems = [(a, b) for a in range(5) for b in range(5)]
    idx = {e: i for i, e in enumerate(elems)}

    def mul(e1, e2):
        a, b = e1
        c, d = e2
        return ((a * c + 2 * b * d) % 5, (a * d + b * c) % 5)

    squares = {mul(e, e) for e in elems if e != (0, 0)}
    assert len(squares) == 12
    g = nx.Graph()
    for i, (a, b) in enumerate(elems):
        for j, (c, d) in enumerate(elems):
            if i < j and ((a - c) % 5, (b - d) % 5) in squares:
                g.add_edge(i, j)
    return g


def make_latin_srg25(intercalate_swap: bool = False) -> nx.Graph:
    """
    OA(5, 3) / Latin-square graph SRG(25, 12, 5, 6) on 5x5 grid.
    With cyclic Latin square L[i][j] = (i + j) % 5, this is isomorphic to Paley(25)?
    Wait: swapping a 2x2 Latin subsquare (intercalate) produces a DIFFERENT non-isomorphic
    Latin square? Actually order-5 Latin squares have 2 isotopy classes: cyclic Z_5 and one
    with an intercalate! Let's build the classic non-cyclic order-5 Latin square with intercalates.
    """
    # Cyclic order-5 Latin square:
    L_cyc = [[(i + j) % 5 for j in range(5)] for i in range(5)]
    # Non-cyclic order-5 Latin square (has intercalates, cannot come from Z_5 Cayley table):
    L_non = [
        [0, 1, 2, 3, 4],
        [1, 0, 3, 4, 2],
        [2, 4, 0, 1, 3],
        [3, 2, 4, 0, 1],
        [4, 3, 1, 2, 0],
    ]
    L = L_non if intercalate_swap else L_cyc
    # Verify Latin square property
    for r in range(5):
        assert sorted(L[r]) == [0, 1, 2, 3, 4]
    for c in range(5):
        assert sorted(L[r][c] for r in range(5)) == [0, 1, 2, 3, 4]

    g = nx.Graph()
    cells = [(i, j) for i in range(5) for j in range(5)]
    for u, (r1, c1) in enumerate(cells):
        for v, (r2, c2) in enumerate(cells):
            if u < v and (r1 == r2 or c1 == c2 or L[r1][c1] == L[r2][c2]):
                g.add_edge(u, v)
    return g


def local_nbr_spec_multiset(g: nx.Graph) -> list[tuple[float, ...]]:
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


def run_cadical(num_vars: int, clauses: list[list[int]], extra_flags: list[str] | None = None, timeout_s: int = 20):
    with tempfile.TemporaryDirectory() as tmpdir:
        cnf_path = Path(tmpdir) / "inst.cnf"
        drat_path = Path(tmpdir) / "proof.drat"
        with cnf_path.open("w") as f:
            f.write(f"p cnf {num_vars} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        cmd = ["cadical", "--no-binary"] + (extra_flags or []) + [str(cnf_path), str(drat_path)]
        t0 = time.perf_counter()
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, check=False)
        except subprocess.TimeoutExpired:
            return "TIMEOUT", -1, -1, float(timeout_s)
        dt = time.perf_counter() - t0
        drat_lines = sum(1 for _ in drat_path.open()) if proc.returncode == 20 else 0
        conflicts = 0
        for line in proc.stdout.splitlines():
            if line.startswith("c conflicts:"):
                conflicts = int(line.split()[2])
        return ("UNSAT" if proc.returncode == 20 else f"RC={proc.returncode}"), conflicts, drat_lines, dt


def make_gp(n_half: int, k: int) -> nx.Graph:
    g = nx.Graph()
    for i in range(n_half):
        g.add_edge(i, (i + 1) % n_half)
        g.add_edge(i, i + n_half)
        g.add_edge(i + n_half, ((i + k) % n_half) + n_half)
    return g


def or_lifted_tseitin(g: nx.Graph) -> tuple[int, list[list[int]]]:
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
    lifted: list[list[int]] = []
    for cl in clauses:
        expanded = [[]]
        for lit in cl:
            e = abs(lit)
            a_e, b_e = 2 * e - 1, 2 * e
            if lit > 0:
                expanded = [c + [a_e, b_e] for c in expanded]
            else:
                expanded = [c + [-a_e] for c in expanded] + [c + [-b_e] for c in expanded]
        lifted.extend(expanded)
    return 2 * len(edges), lifted


def main() -> None:
    print("=== PART A: Cospectral SRG(25, 12, 5, 6) Non-Isomorphism ===")
    p25 = make_paley25()
    l_cyc = make_latin_srg25(intercalate_swap=False)
    l_non = make_latin_srg25(intercalate_swap=True)

    def to_pn(g):
        return pynauty.Graph(g.number_of_nodes(), False, {u: list(g.neighbors(u)) for u in g.nodes()})

    print(f"Paley(25) ~= L_cyc(5)? {pynauty.isomorphic(to_pn(p25), to_pn(l_cyc))}")
    print(f"Paley(25) ~= L_non(5)? {pynauty.isomorphic(to_pn(p25), to_pn(l_non))}")
    print(f"L_cyc(5)  ~= L_non(5)? {pynauty.isomorphic(to_pn(l_cyc), to_pn(l_non))}")

    e1 = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(l_cyc, dtype=float)))
    e2 = np.sort(np.linalg.eigvalsh(nx.to_numpy_array(l_non, dtype=float)))
    print(f"Global Spec Diff (L_cyc vs L_non) = {np.max(np.abs(e1 - e2)):.2e}")
    print(f"Local N(v) Spec Equal (L_cyc vs L_non)? {local_nbr_spec_multiset(l_cyc) == local_nbr_spec_multiset(l_non)}")

    t0 = time.perf_counter()
    iso_pn = pynauty.isomorphic(to_pn(l_cyc), to_pn(l_non))
    ms_pn = (time.perf_counter() - t0) * 1000.0
    print(f"pynauty isomorphic(L_cyc, L_non) = {iso_pn} ({ms_pn:.3f} ms)")

    nv, cl = gi_sat_cnf(l_cyc, l_non)
    st, conf, drat, sec = run_cadical(nv, cl, timeout_s=20)
    print(f"CaDiCaL GI-SAT (vars={nv}, clauses={len(cl)}): {st}, conf={conf}, DRAT={drat} ({sec:.2f}s)")

    print("\n=== PART B: OR-Lifted Tseitin under CaDiCaL Preprocessing Ablation ===")
    for name, g in [("GP(5,2)", make_gp(5, 2)), ("GP(8,3)", make_gp(8, 3)), ("GP(10,3)", make_gp(10, 3))]:
        nv, cl = or_lifted_tseitin(g)
        for mode, flags in [("Default", []), ("--plain", ["--plain"])]:
            st, conf, drat, sec = run_cadical(nv, cl, flags, timeout_s=20)
            print(f"{name:<10} | {mode:<8} | {st:<7} | conf={conf:>7} | DRAT={drat:>8} ({sec:.2f}s)")


if __name__ == "__main__":
    main()
