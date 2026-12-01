#!/usr/bin/env python3
"""Generate 1/3 Milestone synthesis chart covering Pillars A, B, and C."""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 5.2), dpi=160)

# Panel 1: Pillar B — Defeating Polynomial Calculus (GF(2) GB) & Cutting Planes (HiGHS 0-1 ILP)
systems = ["GF(2) GB\n(K4, s)", "HiGHS CP/ILP\n(Petersen, s)", "HiGHS CP/ILP\n(GP(10,3), s)", "HiGHS CP/ILP\n(RandExp-20, s)"]
lin_vals = [0.0077, 0.1239, 0.2784, 0.4352]
or_vals = [1.4303, 0.3038, 3.3127, 4.0]    # RandExp-20 OR-Lift hit >4.0s cap
ind_vals = [62.6252, 4.0, 4.0, 4.0]        # Petersen, GP(10,3), RandExp-20 IND2 hit >4.0s cap

x = np.arange(len(systems))
w = 0.26
ax1.bar(x - w, lin_vals, width=w, label="Linear Tseitin", color="#2563eb")
ax1.bar(x, or_vals, width=w, label="OR-Lifted Tseitin", color="#d97706")
ax1.bar(x + w, ind_vals, width=w, label="IND2-Lifted Tseitin (hat = 4s cap)", color="#dc2626")
ax1.set_yscale("log")
ax1.set_xticks(x)
ax1.set_xticklabels(systems, fontsize=8.8)
ax1.set_ylabel("Runtime / Timeout (seconds, log scale)")
ax1.set_title("Pillar B: Gadget Lifting Defeats PC (GF(2) GB) & Cutting Planes", fontsize=10.5, fontweight="bold")
ax1.grid(True, axis="y", linestyle="--", alpha=0.35)
ax1.legend(fontsize=8.3)

# Panel 2: Cross-System Separation (CaDiCaL GI-SAT vs pynauty / Local N(v) Spectrum)
pairs = ["Shrikhande vs Rook4x4\n(SRG 16,6,2,2)", "Paley(25) vs L_non(5)\n(SRG 25,12,5,6)", "T(8) vs Chang(Mob8)\n(28v, 12-reg)", "CFI(K4)\n(WL-Blind)", "CFI(K3,3)\n(WL-Blind)"]
drat_lines = [1904, 99437, 150444, 141145, 367288]
pynauty_ms = [0.378, 0.322, 0.465, 0.389, 1.219]

x2 = np.arange(len(pairs))
bars = ax2.bar(x2, drat_lines, color=["#2563eb", "#7c3aed", "#9333ea", "#dc2626", "#b91c1c"], width=0.52)
ax2.set_yscale("log")
ax2.set_xticks(x2)
ax2.set_xticklabels(pairs, rotation=18, ha="right", fontsize=8.3)
ax2.set_ylabel("CaDiCaL DRAT Proof Lines (log scale)")
ax2.set_title("Pillar C: Cospectral SRG & WL-Blind CFI Trap CDCL (pynauty ≤1.2ms)", fontsize=10.0, fontweight="bold")
ax2.grid(True, axis="y", linestyle="--", alpha=0.35)
for b, val, ms in zip(bars, drat_lines, pynauty_ms):
    ax2.text(b.get_x() + b.get_width() / 2, val * 1.18, f"{val:,}\n({ms:.2f}ms)", ha="center", va="bottom", fontsize=7.5)

fig.tight_layout()
out_lab = Path(__file__).resolve().parent / "milestone_1_3_synthesis.png"
fig.savefig(out_lab)
print(f"Saved milestone synthesis plot to {out_lab}")
