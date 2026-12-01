import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Spectral Cut-Expansion Bound (Alon–Milman / Cheeger Backbone)

Formalizes the exact combinatorial identity connecting the Laplacian quadratic form
of a balanced cut indicator vector `y_S` to the edge boundary `|∂_E(S)|` of a subset
`S ⊆ V`, and deduces the spectral edge-expansion lower bound whenever `λ₂(L) ≥ γ`.
-/

namespace PVsNpLab

section SpectralExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of ordered boundary pairs `(u, v)` with `u ∈ S`, `v ∉ S`, and `G.Adj u v`.
    (Equals `|∂_E(S)|`, the number of undirected edges crossing the cut `(S, Sᶜ)`.) -/
def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card

/-- Balanced cut indicator `y_S(v)`: equal to `(n - |S|)` on `S` and `-|S|` outside `S`
    (in `ℝ`), so `∑ v, y_S(v) = 0`. -/
noncomputable def balancedCutVec (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then ((Fintype.card V : ℝ) - (S.card : ℝ)) else -(S.card : ℝ)

/-- Sum of `balancedCutVec S` over all vertices is zero. -/
theorem balancedCutVec_sum_zero (S : Finset V) :
    (∑ v : V, balancedCutVec S v) = 0 := by
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hsplit :
      (∑ v : V, balancedCutVec S v) =
      (∑ v ∈ S, ((Fintype.card V : ℝ) - (S.card : ℝ))) +
      (∑ v ∈ Finset.univ \ S, -(S.card : ℝ)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      simp [balancedCutVec, hv]
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
      simp [balancedCutVec, hv']
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hdiff : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hdiff, Nat.cast_sub hS_le]
  ring

/-- L2 norm squared of `balancedCutVec S`:
    `∑ v, (y_S v)^2 = n * |S| * (n - |S|)`. -/
theorem balancedCutVec_normSq (S : Finset V) :
    (∑ v : V, (balancedCutVec S v) ^ 2) =
    (Fintype.card V : ℝ) * (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
  have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hsplit :
      (∑ v : V, (balancedCutVec S v) ^ 2) =
      (∑ v ∈ S, ((Fintype.card V : ℝ) - (S.card : ℝ)) ^ 2) +
      (∑ v ∈ Finset.univ \ S, (-(S.card : ℝ)) ^ 2) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      simp [balancedCutVec, hv]
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
      simp [balancedCutVec, hv']
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hdiff : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [hdiff, Nat.cast_sub hS_le]
  ring

/-- Exact Laplacian quadratic form identity on `balancedCutVec S`:
    `∑ p : V × V, (if G.Adj p.1 p.2 then (y_S p.1 - y_S p.2)^2 else 0) = 2 * n^2 * cutSize G S`. -/
theorem laplacian_quad_balancedCutVec (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ p : V × V, if G.Adj p.1 p.2 then (balancedCutVec S p.1 - balancedCutVec S p.2) ^ 2 else 0) =
    2 * (Fintype.card V : ℝ) ^ 2 * (cutSize G S : ℝ) := by
  have hterm :
      ∀ p : V × V,
        (if G.Adj p.1 p.2 then (balancedCutVec S p.1 - balancedCutVec S p.2) ^ 2 else 0) =
        (if G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (Fintype.card V : ℝ) ^ 2 else 0) +
        (if G.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S then (Fintype.card V : ℝ) ^ 2 else 0) := by
    intro p
    by_cases hadj : G.Adj p.1 p.2
    · by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
      · simp [hadj, h1, h2, balancedCutVec]
      · simp [hadj, h1, h2, balancedCutVec]
      · simp [hadj, h1, h2, balancedCutVec]; ring
      · simp [hadj, h1, h2, balancedCutVec]
    · simp [hadj]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hcard1 :
      (∑ p : V × V, if G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S then (Fintype.card V : ℝ) ^ 2 else 0) =
      (Fintype.card V : ℝ) ^ 2 * (cutSize G S : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [cutSize, mul_comm]
  have hcard2 :
      (∑ p : V × V, if G.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S then (Fintype.card V : ℝ) ^ 2 else 0) =
      (Fintype.card V : ℝ) ^ 2 * (cutSize G S : ℝ) := by
    have hbij :
        ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card =
        cutSize G S := by
      unfold cutSize
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(G.adj_comm p.1 p.2).mp hp.1, hp.2.2, hp.2.1⟩
      · intro p q _ _ hpq
        ext <;> simp_all [Prod.ext_iff]
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨(G.adj_comm q.1 q.2).mp hq.1, hq.2.2, hq.2.1⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hbij]
    ring
  rw [hcard1, hcard2]
  ring

/-- Spectral Edge-Expansion Theorem (Alon–Milman 1985):
    If `G` satisfies a Laplacian spectral gap `γ` on zero-sum vectors `y`
    (`∑_{(u,v)∈E*} (y_u - y_v)^2 ≥ 2 * γ * ∑_v y_v^2`), then every cut `(S, Sᶜ)`
    has edge boundary `n * cutSize G S ≥ γ * |S| * (n - |S|)`. -/
theorem spectral_edge_expansion_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : ℝ)
    (hGap : ∀ y : V → ℝ, (∑ v : V, y v) = 0 →
      (∑ p : V × V, if G.Adj p.1 p.2 then (y p.1 - y p.2) ^ 2 else 0) ≥
      2 * γ * (∑ v : V, (y v) ^ 2))
    (S : Finset V) (hn : 0 < Fintype.card V) :
    (Fintype.card V : ℝ) * (cutSize G S : ℝ) ≥
    γ * (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
  have hQ := hGap (balancedCutVec S) (balancedCutVec_sum_zero S)
  rw [laplacian_quad_balancedCutVec, balancedCutVec_normSq] at hQ
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  nlinarith

end SpectralExpansion

end PVsNpLab
