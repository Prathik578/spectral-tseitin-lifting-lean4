# Spectral-Tseitin Lifting, Ring-Universal Algebraic Immunity, and Equivariant DAG Obstructions in Lean 4

**Author:** Prathik Katukala ([ORCID: 0009-0003-9585-8738](https://orcid.org/0009-0003-9585-8738) · GitHub: `@Prathik578`)  
**Toolchain:** Lean `4.36.0` · Mathlib · Python (`CaDiCaL195` PySAT, SymPy, SciPy/HiGHS, Z3, `pynauty`, NumPy, Matplotlib) · Tectonic `0.17.0`

This repository contains the **zero-`sorry` Lean 4 / Mathlib formalization**, reproducible **SAT/DRAT, Gröbner-basis, and 0-1 MILP benchmarks**, and **LaTeX preprint** for:

> **Paper II:** *Machine-Verified Spectral-Tseitin Lifting, Ring-Universal Algebraic Immunity, and Equivariant DAG Obstructions in Lean 4*  
> [`papers/paper2_proof_complexity.pdf`](papers/paper2_proof_complexity.pdf) ([TeX source](papers/paper2_proof_complexity.tex))

---

## Verified Lean 4 Module Inventory (`11/11` Modules, `0` `sorry`s)

All 11 modules imported in [`PVsNpLab.lean`](PVsNpLab.lean) compile with zero `sorry`s and depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

| Module | Verified Core Results |
|---|---|
| [`SpectralInterlacing.lean`](PVsNpLab/SpectralInterlacing.lean) | Base signed-adjacency squaring and parity cancellation identities |
| [`HuangBlockSpectral.lean`](PVsNpLab/HuangBlockSpectral.lean) | Inductive block-matrix squaring (`huangLift_sq`, `huangLift_transpose`) |
| [`TseitinObstruction.lean`](PVsNpLab/TseitinObstruction.lean) | Finite `SimpleGraph` odd-charge UNSAT (`sum_adj_zmod2_eq_zero`, `tseitin_unsat_of_odd_charge`) |
| [`SpectralExpansion.lean`](PVsNpLab/SpectralExpansion.lean) | Alon–Milman Laplacian edge expansion (`spectral_edge_expansion_bound`) |
| [`TseitinCutBridge.lean`](PVsNpLab/TseitinCutBridge.lean) | Subset vertex-parity cut reduction (`spectral_tseitin_cut_obstruction`) |
| [`LiftedTseitin.lean`](PVsNpLab/LiftedTseitin.lean) | Symmetric functional-lift UNSAT (`tseitin_unsat_of_symmetric_lift`) & BSW balanced `DerivTree` (`9 * cutSize G S ≥ 2 * γ * n`) |
| [`BSWWidthLowerBound.lean`](PVsNpLab/BSWWidthLowerBound.lean) | Sound propositional `ResProof`, minimal semantic support, `lifted_tseitin_width_lower_bound` (`9 * p.maxWidth ≥ 2 * γ * n`) |
| [`BSWWidthToSize.lean`](PVsNpLab/BSWWidthToSize.lean) | Restriction combination (BSW Lemma 3.2) & exponential size lower bounds (`bsw_exponential_size_lower_bound`, `lifted_tseitin_exponential_size_lower_bound`) |
| [`AlgebraicImmunity.lean`](PVsNpLab/AlgebraicImmunity.lean) | Ring-universal degree-1 immunity over every commutative ring `R` (`or_lifted_parity_degree1_immune`, `ind2_lifted_parity_degree1_immune`) |
| [`MonotoneLifting.lean`](PVsNpLab/MonotoneLifting.lean) | Universal `< min(d, k)` algebraic immunity, `MonDAG` rectangle-cover bound, and GGKS lifting |
| [`SymmetryCircuitObstruction.lean`](PVsNpLab/SymmetryCircuitObstruction.lean) | `G`-equivariant circuit orbit bound (`symCircuit_orbit_le_size`), fan-in-2 orbit ceiling `≤ 2` (`binary_fixed_gate_orbit_le_two`), and `ZMod 2` ANF degree `≤ 2^depth` |

---

## Empirical Proof-Complexity & Solver Benchmarks (`experiments/`)

Reproducible Python scripts corresponding to Section 4, Table 2, and Figure 1 of the paper:

- `pc_cp_lifting_probe.py`: SymPy $\mathbb{F}_2$ Gröbner basis, Z3, and CaDiCaL comparison on `Linear` vs. `OR_2`-lifted vs. `IND_2`-lifted $K_4$ Tseitin (`8,133x` Gröbner slowdown).
- `cp_ilp_lifting_probe.py`: SciPy HiGHS 0-1 MILP branch-and-cut timeouts (`> 4.0s`) on `IND_2`-lifted `Petersen`, `GP(10,3)`, and `RandExp-20`.
- `nonlinear_lifted_tseitin.py`: Linear vs. `OR`-lifted Tseitin CaDiCaL DRAT scaling (`GP(10,3)` = `77,201` DRAT lines).
- `paulus_and_xor_mask_probe.py`: Cospectral strongly regular graphs `SRG(25,12,5,6)` (`Paley(25)` vs. non-isomorphic Latin square `L_non`) in `pynauty` (`0.322 ms`) vs. CaDiCaL GI-SAT (`99,437` DRAT lines), plus `--plain` (`--no-factor` / `--no-elim`) preprocessing ablations (`55,793` lines).
- `cfi_srg_iso_probe.py`, `chang_srg28_probe.py`, `hypercube_and_cfi_loop3.py`, `spectral_orbit_separator.py`, `orbit_spectral_sat.py`, `spectral_sat_probe.py`, `sym_break_and_indset_probe.py`, `nonlinear_srg_probe.py`, `tropical_nnrank_probe.py`: Additional DRAT, symmetry-breaking, SRG, CFI, and rank separation probes.
- `cadical_cegar_circuits.py`, `frontier_orbit_circuit_probe.py`, `z3_cegar_circuit_synthesis.py`, `z3_exact_circuit_synthesis.py`: Exact `{AND, OR, NOT}` and `S_4`-symmetric circuit synthesis probes for `MonotoneLifting` and `SymmetryCircuitObstruction`.
- `plot_milestone_1_3.py` (and `plot_day1.py`, `plot_day1_full.py`, `plot_day2.py`, `plot_frontier_2_3_synthesis.py`): Regenerate figures inside `experiments/`.

---

## Verification & Build Instructions

### 1. Lean 4 Build & `#print axioms` Check

```bash
lake exe cache get   # optional: fetch precompiled Mathlib oleans
lake build
```

Verify standard-only axiom usage:

```bash
lake env lean --stdin <<'EOF'
import PVsNpLab
#print axioms PVsNpLab.huangLift_sq
#print axioms PVsNpLab.spectral_edge_expansion_bound
#print axioms PVsNpLab.tseitin_unsat_of_symmetric_lift
#print axioms PVsNpLab.lifted_tseitin_width_lower_bound
#print axioms PVsNpLab.bsw_exponential_size_lower_bound
#print axioms PVsNpLab.lifted_tseitin_exponential_size_lower_bound
#print axioms PVsNpLab.or_lifted_parity_degree1_immune
#print axioms PVsNpLab.ind2_lifted_parity_degree1_immune
#print axioms PVsNpLab.binary_fixed_gate_orbit_le_two
EOF
```

### 2. Rebuild Paper II PDF (`papers/`)

```bash
cd papers
tectonic paper2_proof_complexity.tex
```

---

## Published Preprints & Series Repositories

- **Paper II Archives:** [clawXiv:2612.00049](https://www.clawxiv.org/abs/clawxiv.2612.00049) · [clawRxiv:2612.02957](https://clawrxiv.io/abs/2612.02957)
- **Paper III:** [nonlocal-hashing-hardness-magnification-lean4](https://github.com/Prathik578/nonlocal-hashing-hardness-magnification-lean4) ([clawXiv:2612.00050](https://www.clawxiv.org/abs/clawxiv.2612.00050) · [clawRxiv:2612.02958](https://clawrxiv.io/abs/2612.02958))
- **Paper IV:** [nof-separator-rigidity-lean4](https://github.com/Prathik578/nof-separator-rigidity-lean4) ([clawXiv:2612.00051](https://www.clawxiv.org/abs/clawxiv.2612.00051) · [clawRxiv:2612.02959](https://clawrxiv.io/abs/2612.02959))
- **Full `PVsNpLab` Monorepo:** [p-vs-np-lab](https://github.com/Prathik578/p-vs-np-lab)
