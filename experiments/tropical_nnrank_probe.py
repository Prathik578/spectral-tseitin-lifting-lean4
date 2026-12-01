#!/usr/bin/env python3
"""
Day 2 Experiment A (Strategy 3): Boolean Lift of VP vs VNP via Tropical & Non-Negative Rank
===========================================================================================
Investigates:
  1. Permanent vs. Determinant & Rank Collapse mod 2 vs. Non-Negative / Tropical Rank
     on small bipartite graphs and symmetric Strongly Regular Graph (SRG) adjacency/slack matrices.
  2. Fooling-set lower bounds on non-negative rank (rank_+(M)) vs. F_2 rank and R rank
     for unique-disjointness / matching / Shrikhande vs Rook4x4 neighborhood slack matrices.
"""

import itertools
import math

import networkx as nx
import numpy as np


def gf2_rank(mat: np.ndarray) -> int:
    """Compute exact rank over F_2 via Gaussian elimination."""
    M = (mat.astype(int) % 2).copy()
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] == 1:
                piv = i
                break
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c] == 1:
                M[i] ^= M[r]
        r += 1
    return r


def max_fooling_set_greedy(M: np.ndarray) -> int:
    """
    Lower bound on nonnegative rank rank_+(M) and boolean rank via fooling set:
    Find largest set of indices {(i_k, j_k)} with M[i_k, j_k] > 0 and
    for k != l, either M[i_k, j_l] == 0 or M[i_l, j_k] == 0.
    """
    pts = [(i, j) for i in range(M.shape[0]) for j in range(M.shape[1]) if M[i, j] > 0]
    # Degree-ordered greedy clique in the fooling graph
    adj: dict[int, set[int]] = {idx: set() for idx in range(len(pts))}
    for a in range(len(pts)):
        ia, ja = pts[a]
        for b in range(a + 1, len(pts)):
            ib, jb = pts[b]
            if M[ia, jb] == 0 or M[ib, ja] == 0:
                adj[a].add(b)
                adj[b].add(a)
    best = 0
    order = sorted(range(len(pts)), key=lambda u: len(adj[u]), reverse=True)
    for start in order[: min(len(order), 80)]:
        clique = [start]
        cand = sorted(adj[start], key=lambda u: len(adj[u]), reverse=True)
        for u in cand:
            if all(u in adj[v] for v in clique):
                clique.append(u)
        best = max(best, len(clique))
    return best


def unique_disjointness_matrix(k: int) -> np.ndarray:
    """
    2^k x 2^k Disjointness / Non-intersection matrix D_k[x, y] = 1 iff <x, y> == 0.
    Classic Yannakakis / Razborov fooling set = 2^k, while F_2 rank is also structured.
    Wait: complement (1 - <x, y> mod 2) has F_2 rank <= k+1 while real/nn-rank is exponential!
    """
    n = 1 << k
    M = np.zeros((n, n), dtype=int)
    for x in range(n):
        for y in range(n):
            M[x, y] = 1 if (x & y) == 0 else 0
    return M


def xnor_inner_product_matrix(k: int) -> np.ndarray:
    """
    Inner Product mod 2 complement: IP_k[x, y] = 1 - (<x, y> mod 2).
    In F_2: rank = ? Over R / R_+: rank_+(IP_k) vs F_2-rank!
    """
    n = 1 << k
    M = np.zeros((n, n), dtype=int)
    for x in range(n):
        for y in range(n):
            M[x, y] = 1 if ((x & y).bit_count() % 2 == 0) else 0
    return M


def perm_vs_det_eval(n: int) -> None:
    """Compare Permanent vs Determinant over R, F_2, and Tropical (min-plus) on 0-1 matrices."""
    rng = np.random.default_rng(42)
    same_mod2 = 0
    same_real = 0
    trials = 50
    for _ in range(trials):
        A = rng.integers(0, 2, size=(n, n))
        perm = sum(
            math.prod(int(A[i, p[i]]) for i in range(n))
            for p in itertools.permutations(range(n))
        )
        det = int(round(np.linalg.det(A.astype(float))))
        if perm % 2 == det % 2:
            same_mod2 += 1
        if perm == det:
            same_real += 1
    print(f"n={n}: perm==det (mod 2): {same_mod2}/{trials}, perm==det (over Z): {same_real}/{trials}")


def make_shrikhande() -> nx.Graph:
    g = nx.Graph()
    gens = [(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)]
    nodes = [(i, j) for i in range(4) for j in range(4)]
    idx = {v: k for k, v in enumerate(nodes)}
    for i, j in nodes:
        for di, dj in gens:
            g.add_edge(idx[(i, j)], idx[((i + di) % 4, (j + dj) % 4)])
    return g


def make_rook4x4() -> nx.Graph:
    return nx.convert_node_labels_to_integers(nx.cartesian_product(nx.complete_graph(4), nx.complete_graph(4)))


def main() -> None:
    print("=== 1. Permanent vs. Determinant Boolean Collapse (mod 2 vs Z) ===")
    for n in [3, 4, 5]:
        perm_vs_det_eval(n)

    print("\n=== 2. Rank Separation: F_2 Rank vs. Real Rank vs. Fooling-Set Lower Bound on rank_+ ===")
    print(f"{'Matrix Family':<28} | {'Dim':>7} | {'rk_F2':>5} | {'rk_R':>5} | {'FoolLB(rk+)':>11}")
    print("-" * 68)
    for k in [3, 4, 5]:
        D = unique_disjointness_matrix(k)
        IP = xnor_inner_product_matrix(k)
        for name, M in [(f"Disjointness(k={k})", D), (f"EvenInnerProd(k={k})", IP)]:
            rk2 = gf2_rank(M)
            rkR = int(np.linalg.matrix_rank(M.astype(float)))
            fl = max_fooling_set_greedy(M)
            print(f"{name:<28} | {M.shape[0]:>3}x{M.shape[1]:<3} | {rk2:>5} | {rkR:>5} | {fl:>11}")

    print("\n=== 3. Cospectral SRG(16,6,2,2) Non-Adjacency / Triangle-Slack Rank Audit ===")
    shr, rook = make_shrikhande(), make_rook4x4()
    for name, g in [("Shrikhande A(G)", shr), ("Rook 4x4 A(G)", rook)]:
        A = nx.to_numpy_array(g, dtype=int)
        # Complement non-edge slack matrix: J - I - A (non-edges)
        non_edge = 1 - np.eye(16, dtype=int) - A
        # Common-neighbor matrix A^2
        A2 = A @ A
        # Triangle-adjacency indicator: (A * A2) > 0 (edges participating in triangles)
        print(
            f"{name:<18} | rk_F2(A)={gf2_rank(A):>2} | rk_R(A)={np.linalg.matrix_rank(A):>2} | "
            f"rk_F2(A_bar)={gf2_rank(non_edge):>2} | rk_R(A_bar)={np.linalg.matrix_rank(non_edge):>2} | "
            f"FoolLB(A)={max_fooling_set_greedy(A):>2} | A^2 diag={A2[0,0]}"
        )


if __name__ == "__main__":
    main()
