#!/usr/bin/env python3
"""Generate Stage 2 Frontier (2/3 -> 3/3) synthesis chart:
Panel 1: Higher-Degree Algebraic Immunity over R vs F2 (MonotoneLifting.lean Theorem Separation)
Panel 2: Track Alpha & Beta Exact CaDiCaL195 {AND, OR, NOT} Circuit Gate Bounds vs ANF Degree
"""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(14.2, 5.4), dpi=160)

# Panel 1: Exact Minimum Annihilator Degree over R vs GF(2) (verified matrix rank)
fams = [
    "OR(2,2)\nt=1",
    "OR(3,3)\nt=0",
    "OR(3,3)\nt=1",
    "AND(3,3)\nt=1",
    "MAJ3(2)\nt=1",
    "MAJ3(3)\nt=1",
    "IND2(2)\nt=1",
    "IND2(3)\nt=1",
]
r_deg = [2, 3, 4, 3, 3, 5, 2, 4]    # MAJ3(3) R deg > 4 (plotted at 5 with '>' label)
f2_deg = [2, 3, 3, 3, 2, 2, 2, 2]

x = np.arange(len(fams))
w = 0.35
b1 = ax1.bar(x - w / 2, r_deg, width=w, label="Min Annihilator Deg over R", color="#2563eb")
b2 = ax1.bar(x + w / 2, f2_deg, width=w, label="Min Annihilator Deg over GF(2)", color="#d97706")
ax1.axhline(3.0, color="#059669", linestyle="--", linewidth=1.3, label="Lean4 Bound: deg >= min(d,k)=3 (d=k=3)")
ax1.set_xticks(x)
ax1.set_xticklabels(fams, fontsize=8.4)
ax1.set_ylim(0, 6.1)
ax1.set_ylabel("Minimum Nonzero Annihilator Degree")
ax1.set_title("Higher-Degree Immunity: OR/AND Hold Over Every Ring; MAJ/IND2 Drop Mod 2", fontsize=10.0, fontweight="bold")
ax1.grid(True, axis="y", linestyle="--", alpha=0.35)
ax1.legend(fontsize=8.0, loc="upper left")
for i, rect in enumerate(b1):
    lbl = ">4" if fams[i].startswith("MAJ3(3)") else str(r_deg[i])
    ax1.text(rect.get_x() + rect.get_width() / 2, r_deg[i] + 0.1, lbl, ha="center", va="bottom", fontsize=7.8)
for i, rect in enumerate(b2):
    ax1.text(rect.get_x() + rect.get_width() / 2, f2_deg[i] + 0.1, str(f2_deg[i]), ha="center", va="bottom", fontsize=7.8)

# Panel 2: Exact Minimum General {AND, OR, NOT} Gates (CaDiCaL195 CEGAR) vs ANF deg_F2
targets = [
    "Linear Parity\nd=2 (ANF=1)",
    "Linear Parity\nd=3 (ANF=1)",
    "OR-Lifted\nd=2 (ANF=2)",
    "OR-Lifted\nd=3 (ANF=2)",
    "K4 Lin-SAT\nMask (ANF=5)",
    "HC(K4)\nUnres (ANF=4)",
    "HC(K4)\nZ2-Swap",
    "HC(K4)\nZ4-Cycle",
    "HC(K4)\nS4-Sym (>=9)",
]
gates = [4, 8, 6, 11, 8, 7, 7, 8, 9]
anf =   [1, 1, 2,  2, 5, 4, 4, 4, 4]
colors = ["#64748b", "#64748b", "#0284c7", "#0284c7", "#ef4444", "#7c3aed", "#8b5cf6", "#a855f7", "#b91c1c"]

x2 = np.arange(len(targets))
bars = ax2.bar(x2, gates, width=0.58, color=colors, label="Exact Min {AND, OR, NOT} Gates")
ax2.plot(x2, anf, color="#059669", marker="o", linewidth=2.0, markersize=6, label="ANF Degree over GF(2)")
ax2.set_xticks(x2)
ax2.set_xticklabels(targets, rotation=24, ha="right", fontsize=8.0)
ax2.set_ylim(0, 13.0)
ax2.set_ylabel("Gate Count / ANF Degree")
ax2.set_title("Tracks Alpha & Beta: S4-Orbit Jump on HC(K4) & ANF=5 Collapse at 8 Gates", fontsize=9.8, fontweight="bold")
ax2.grid(True, axis="y", linestyle="--", alpha=0.35)
ax2.legend(fontsize=8.0, loc="upper left")
tags = ["4", "8", "6", "<=11", "8\n(NOT=0)", "7", "7", "<=8", ">=9\n(k=8 UNSAT)"]
for rect, t in zip(bars, tags):
    ax2.text(rect.get_x() + rect.get_width() / 2, rect.get_height() + 0.2, t, ha="center", va="bottom", fontsize=7.3)

fig.tight_layout()
out_lab = Path(__file__).resolve().parent / "frontier_2_3_synthesis.png"
fig.savefig(out_lab)
print(f"Saved synthesis plot to {out_lab}")
