#!/usr/bin/env python3
"""Generate full Day 1 synthesis figure (Loop 1 + Loop 2 + Loop 3)."""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 5.2), dpi=160)

# Panel 1: Symmetry Breaking Disentangles Tseitin DRAT Hardness (n=16, 20, 24)
labels = ["Möbius-16", "GP(8,3)", "RandExp-16", "GP(10,3)", "RandExp-20", "Möbius-24", "GP(12,5)", "RandExp-24"]
raw_drat = [1112, 973, 155, 3558, 201, 5905, 8464, 3335]
sym_drat = [160, 415, 136, 936, 182, 254, 3459, 3335]

x = np.arange(len(labels))
w = 0.36
ax1.bar(x - w / 2, raw_drat, width=w, label="Raw CaDiCaL DRAT", color="#7c3aed")
ax1.bar(x + w / 2, sym_drat, width=w, label="+ Stabilizer-0 Lex-Leader", color="#059669")
ax1.set_yscale("log")
ax1.set_xticks(x)
ax1.set_xticklabels(labels, rotation=28, ha="right", fontsize=8.5)
ax1.set_ylabel("DRAT Proof Lines (log scale)")
ax1.set_title("Symmetry Breaking vs. Spectral Expansion (Tseitin UNSAT)", fontsize=10.5, fontweight="bold")
ax1.grid(True, axis="y", linestyle="--", alpha=0.35)
ax1.legend(fontsize=8.5)

# Panel 2: Graph Isomorphism UNSAT Explosion on Cospectral / CFI Pairs
gi_labels = ["Shrikhande vs Rook4x4\n(SRG 16,6,2,2)", "CFI(K4)\n(Color-Refined)", "CFI(K4)\n(WL-Blind Deg-Only)", "CFI(K3,3)\n(Color-Refined)", "CFI(K3,3)\n(WL-Blind Deg-Only)"]
gi_drat = [1904, 116, 141145, 185, 367288]
colors = ["#2563eb", "#10b981", "#dc2626", "#10b981", "#dc2626"]
x2 = np.arange(len(gi_labels))
bars = ax2.bar(x2, gi_drat, color=colors, width=0.55)
ax2.set_yscale("log")
ax2.set_xticks(x2)
ax2.set_xticklabels(gi_labels, rotation=22, ha="right", fontsize=8.5)
ax2.set_ylabel("CaDiCaL DRAT Proof Lines (log scale)")
ax2.set_title("GI-SAT DRAT Explosion: Cospectral SRG & WL-Blind CFI", fontsize=10.5, fontweight="bold")
ax2.grid(True, axis="y", linestyle="--", alpha=0.35)
for b, val in zip(bars, gi_drat):
    ax2.text(b.get_x() + b.get_width() / 2, val * 1.18, f"{val:,}", ha="center", va="bottom", fontsize=8)

fig.tight_layout()
out_lab = Path(__file__).resolve().parent / "day1_synthesis.png"
fig.savefig(out_lab)
print(f"Saved synthesis plot to {out_lab}")
