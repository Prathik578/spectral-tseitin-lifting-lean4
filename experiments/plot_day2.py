#!/usr/bin/env python3
"""Generate Day 2 figure: Strategy 3 F_2 vs Real/Fooling Rank + Non-Linear OR-Lifted Tseitin DRAT."""

from pathlib import Path
import matplotlib.pyplot as plt
import numpy as np

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.5, 5.2), dpi=160)

# Panel 1: EvenInnerProd(k) Rank Separation
ks = np.array([3, 4, 5])
rk_f2 = np.array([4, 5, 6])
fool_lb = np.array([6, 10, 15])
rk_r = np.array([8, 16, 32])

ax1.plot(ks, rk_f2, "o-", linewidth=2.2, color="#059669", label="F_2 Rank (k + 1)")
ax1.plot(ks, fool_lb, "s--", linewidth=2.2, color="#d97706", label="Fooling-Set LB on rank_+ (k(k+1)/2)")
ax1.plot(ks, rk_r, "^-", linewidth=2.2, color="#2563eb", label="Real Rank (2^k)")
ax1.set_xticks(ks)
ax1.set_xlabel("Bit-length k (Matrix dim 2^k x 2^k)", fontsize=10.5)
ax1.set_ylabel("Rank / Lower Bound", fontsize=10.5)
ax1.set_title("Strategy 3 Audit: F_2 Cancellation Collapses Real/NN Rank", fontsize=10.5, fontweight="bold")
ax1.grid(True, linestyle="--", alpha=0.35)
ax1.legend(fontsize=8.5)

# Panel 2: Linear vs OR-Lifted Tseitin DRAT
labels = ["GP(5,2)", "RandExp-10", "Möbius-16", "GP(8,3)", "RandExp-16", "Bottleneck-16", "GP(10,3)", "RandExp-20", "Bottleneck-20"]
lin_drat = [111, 120, 1112, 973, 155, 104, 3558, 201, 264]
or_drat = [3311, 1101, 6392, 29387, 2781, 1472, 77201, 2634, 4033]

x = np.arange(len(labels))
w = 0.36
ax2.bar(x - w / 2, lin_drat, width=w, label="Linear Tseitin DRAT", color="#2563eb")
ax2.bar(x + w / 2, or_drat, width=w, label="OR-Lifted Tseitin DRAT (Non-Linear)", color="#dc2626")
ax2.set_yscale("log")
ax2.set_xticks(x)
ax2.set_xticklabels(labels, rotation=28, ha="right", fontsize=8.5)
ax2.set_ylabel("CaDiCaL DRAT Proof Lines (log scale)")
ax2.set_title("Non-Linear OR-Lift (x_e := a_e ∨ b_e) Explodes GP(10,3) to 77,201 Lines", fontsize=10.0, fontweight="bold")
ax2.grid(True, axis="y", linestyle="--", alpha=0.35)
ax2.legend(fontsize=8.5)

fig.tight_layout()
out_lab = Path(__file__).resolve().parent / "day2_nonlinear_lift.png"
fig.savefig(out_lab)
print(f"Saved Day 2 plot to {out_lab}")
