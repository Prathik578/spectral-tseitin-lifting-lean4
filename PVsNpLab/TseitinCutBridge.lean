import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import PVsNpLab.TseitinObstruction
import PVsNpLab.SpectralExpansion

/-!
# Tseitin Cut-Boundary & Spectral Width Bridge

Bridges `TseitinObstruction` (`ZMod 2` parity cancellation) and `SpectralExpansion`
(Alon–Milman cut-boundary lower bound):
  1. For any vertex subset `S ⊆ V` and symmetric edge assignment `w : V → V → ZMod 2`,
     all internal edges inside `S` cancel in `ZMod 2`, leaving only the cut-boundary sum.
  2. Any odd-charge subset `S` (`∑ v ∈ S, charge v ≠ 0`) forces at least one active
     cut-boundary edge, and under Laplacian gap `γ` forces `n * cutSize G S ≥ γ * |S| * (n - |S|)`.
-/

namespace PVsNpLab

section TseitinCutBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma zmod2_add_self' (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-- Internal-edge cancellation on a subset `S`:
    the sum of `w v u` over ordered pairs `(v, u) ∈ S × S` with `G.Adj v u` vanishes in `ZMod 2`. -/
theorem sum_internal_zmod2_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (w : V → V → ZMod 2) (hw : ∀ u v, w u v = w v u) :
    (∑ p ∈ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2), w p.1 p.2) = 0 := by
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    rw [hw p.1 p.2, zmod2_add_self']
  · intro p hp _
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    intro hswap
    have heq : p.2 = p.1 := congrArg Prod.fst hswap
    exact G.ne_of_adj hp.2 heq.symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (G.adj_comm p.1 p.2).mp hp.2⟩
  · intro _ _
    rfl

/-- Cut-Parity Identity on any subset `S ⊆ V`:
    summing vertex parities over `S` cancels internal `S × S` edges and equals
    the sum over the ordered cut boundary `{(v, u) | G.Adj v u, v ∈ S, u ∉ S}`. -/
theorem sum_subset_adj_eq_cut_zmod2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (w : V → V → ZMod 2) (hw : ∀ u v, w u v = w v u) :
    (∑ v ∈ S, ∑ u ∈ G.neighborFinset v, w v u) =
    ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S),
      w p.1 p.2 := by
  have hfilter :
      ∀ v : V,
        (∑ u ∈ G.neighborFinset v, w v u) =
        ∑ u ∈ Finset.univ, if G.Adj v u then w v u else 0 := by
    intro v
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hfilter]
  have hprod :
      (∑ v ∈ S, ∑ u ∈ (Finset.univ : Finset V), if G.Adj v u then w v u else 0) =
      ∑ p ∈ S ×ˢ (Finset.univ : Finset V), if G.Adj p.1 p.2 then w p.1 p.2 else 0 := by
    rw [Finset.sum_product]
  rw [hprod]
  -- Split S × univ into internal (S × S) and boundary (S × (univ \ S))
  have hdisj : Disjoint (S ×ˢ S) (S ×ˢ (Finset.univ \ S)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, Finset.mem_sdiff] at hp1 hp2
    exact hp2.2.2 hp1.2
  have hunion : S ×ˢ (Finset.univ : Finset V) = (S ×ˢ S) ∪ (S ×ˢ (Finset.univ \ S)) := by
    ext p
    simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hp
      by_cases h2 : p.2 ∈ S
      · exact Or.inl ⟨hp, h2⟩
      · exact Or.inr ⟨hp, ⟨trivial, h2⟩⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  rw [hunion, Finset.sum_union hdisj]
  have hInt :
      (∑ p ∈ S ×ˢ S, if G.Adj p.1 p.2 then w p.1 p.2 else 0) = 0 := by
    rw [← Finset.sum_filter]
    exact sum_internal_zmod2_eq_zero G S w hw
  rw [hInt, zero_add, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- Odd-Charge Cut Witness:
    if a subset `S` has nonzero total charge (`∑ v ∈ S, charge v ≠ 0`), any assignment
    matching `S` forces at least one cut-boundary edge `(u ∈ S, v ∉ S)` to carry `1`,
    and if `G` has spectral gap `γ`, the cut boundary satisfies `n * cutSize G S ≥ γ * |S| * (n - |S|)`. -/
theorem spectral_tseitin_cut_obstruction (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : ℝ)
    (hGap : ∀ y : V → ℝ, (∑ v : V, y v) = 0 →
      (∑ p : V × V, if G.Adj p.1 p.2 then (y p.1 - y p.2) ^ 2 else 0) ≥
      2 * γ * (∑ v : V, (y v) ^ 2))
    (S : Finset V) (hn : 0 < Fintype.card V)
    (charge : V → ZMod 2) (hOddS : (∑ v ∈ S, charge v) ≠ 0)
    (w : V → V → ZMod 2) (hw : ∀ u v, w u v = w v u)
    (hsatS : ∀ v ∈ S, (∑ u ∈ G.neighborFinset v, w v u) = charge v) :
    (∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ w u v ≠ 0) ∧
    (Fintype.card V : ℝ) * (cutSize G S : ℝ) ≥
      γ * (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by
  constructor
  · by_contra hNone
    push_neg at hNone
    have hZero :
        (∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S),
          w p.1 p.2) = 0 := by
      refine Finset.sum_eq_zero (fun p hp => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hNone p.1 hp.2.1 p.2 hp.2.2 hp.1
    apply hOddS
    calc
      (∑ v ∈ S, charge v)
          = ∑ v ∈ S, ∑ u ∈ G.neighborFinset v, w v u := by
            refine Finset.sum_congr rfl (fun v hv => (hsatS v hv).symm)
      _ = ∑ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S),
            w p.1 p.2 := sum_subset_adj_eq_cut_zmod2 G S w hw
      _ = 0 := hZero
  · exact spectral_edge_expansion_bound G γ hGap S hn

end TseitinCutBridge

end PVsNpLab
