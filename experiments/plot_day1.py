#!/usr/bin/env python3
"""Generate Day 1 DRAT proof scaling plot across Symmetric Cayley/GP, Random Expander, and Bottleneck graphs."""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

# Exact observed data from orbit_spectral_sat.py
data = [
    ("Symmetric (GP / Möbius)", [10, 16, 16, 20, 24, 24, 28], [111, 973, 1112, 3558, 8464, 5905, 11874], "#7c3aed", "o"),
    ("Random 3-Regular Expander", [10, 16, 20, 24, 28], [120, 155, 201, 3335, 1581], "#2563eb", "s"),
    ("Bottleneck 3-Regular", [16, 20, 24, 28], [104, 264, 216, 219], "#059669", "^"),
]

fig, ax = plt.subplots(figsize=(8.5, 5.0), dpi=160)
for label, xs, ys, color, marker in data:
    # Average duplicate x (e.g. n=16, n=24 for Symmetric) or plot all points
    ax.scatter(xs, ys, color=color, marker=marker, s=75, label=label, zorder=3)
    # Trend line on unique sorted x mean
    ux = sorted(set(xs))
    uy = [np.mean([y for x, y in zip(xs, ys) if x == xv]) for xv in ux]
    ax.plot(ux, uy, color=color, linewidth=2.0, alpha=0.8)

ax.set_yscale("log")
ax.set_xlabel("Number of Vertices n (3-regular Tseitin UNSAT)", fontsize=11)
ax.set_ylabel("CaDiCaL DRAT Proof Lines (log scale)", fontsize=11)
ax.set_title("Day 1 Probe: Orbit Symmetry & Spectral Gap Amplify DRAT Proof Size", fontsize=12, fontweight="bold")
ax.grid(True, which="both", linestyle="--", alpha=0.35)
ax.legend(frameon=True, fontsize=9.5)

out_lab = Path(__file__).resolve().parent / "day1_drat_scaling.png"
fig.tight_layout()
fig.savefig(out_lab)
print(f"Saved plot to {out_lab}")
