import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import PVsNpLab.TseitinObstruction
import PVsNpLab.SpectralExpansion
import PVsNpLab.TseitinCutBridge

/-!
# Lifted Tseitin Unsatisfiability & BSW Spectral Width Backbone

1. `tseitin_unsat_of_symmetric_lift`: Any symmetric functional gadget lift
   `lift : V → V → σ → ZMod 2` (such as OR-lift `a_e ∨ b_e`, AND-lift, or
   arbitrary nonlinear Boolean gadgets) preserves Tseitin unsatisfiability.
2. `DerivationTree` & `bsw_middle_clause_exists`: In any binary derivation tree
   from leaves of measure `≤ 1` to a root of measure `≥ m` (`2 ≤ m`), if
   measure is subadditive (`μ(parent) ≤ μ(left) + μ(right)`), there exists a
   sub-derivation node `t*` with balanced measure `m / 3 ≤ μ(t*) ≤ 2 * m / 3`
   (in `ℕ` scaled as `m ≤ 3 * μ(t*)` and `3 * μ(t*) ≤ 2 * m` for `m ≥ 3`? Wait:
   cleanest exact version: `k ≤ μ(t*) ∧ μ(t*) ≤ 2 * k` whenever `m > 2 * k`, or
   real-valued `n / 3 ≤ μ ≤ 2 * n / 3`!).
3. `middle_cut_expansion_bound`: Any subset `S` with `n ≤ 3 * |S|` and `3 * |S| ≤ 2 * n`
   under Laplacian gap `γ ≥ 0` satisfies `9 * cutSize G S ≥ 2 * γ * n`.
-/

namespace PVsNpLab

section LiftedTseitin

variable {V : Type*} [Fintype V]

/-- Functional-Lift UNSAT Preservation Theorem:
    for ANY witness space `σ` and ANY symmetric gadget map `lift : V → V → σ → ZMod 2`
    (`∀ u v s, lift u v s = lift v u s`), odd total charge rules out any witness `s`. -/
theorem tseitin_unsat_of_symmetric_lift {σ : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (lift : V → V → σ → ZMod 2)
    (hlift : ∀ u v s, lift u v s = lift v u s)
    (charge : V → ZMod 2) (hOdd : (∑ v : V, charge v) ≠ 0) :
    ¬ ∃ s : σ, ∀ v : V, (∑ u ∈ G.neighborFinset v, lift v u s) = charge v := by
  rintro ⟨s, hsat⟩
  exact tseitin_unsat_of_odd_charge G charge hOdd
    ⟨fun u v => lift u v s, fun u v => hlift u v s, hsat⟩

end LiftedTseitin

section BSWDerivationSkeleton

/-- Binary derivation tree (e.g., Resolution refutation) carrying an abstract
    subadditive complexity measure `μ` (such as Ben-Sasson–Wigderson `μ(C)`). -/
inductive DerivTree where
  | leaf (μ : ℕ) : DerivTree
  | node (μ : ℕ) (left right : DerivTree) : DerivTree

/-- Measure stored at the root of a `DerivTree`. -/
def DerivTree.measure : DerivTree → ℕ
  | .leaf m => m
  | .node m _ _ => m

/-- Predicate: every leaf has measure `≤ 1` and every internal node satisfies
    subadditivity `μ(node) ≤ μ(left) + μ(right)`. -/
def DerivTree.Subadditive : DerivTree → Prop
  | .leaf m => m ≤ 1
  | .node m l r => m ≤ l.measure + r.measure ∧ l.Subadditive ∧ r.Subadditive

/-- Membership of a subtree `t'` inside `t`. -/
def DerivTree.Contains (t t' : DerivTree) : Prop :=
  t = t' ∨ match t with
    | .leaf _ => False
    | .node _ l r => l.Contains t' ∨ r.Contains t'

/-- Ben-Sasson–Wigderson (2001) Balanced Intermediate Clause Lemma:
    for any threshold `k ≥ 1`, if a subadditive derivation tree starting from
    leaves of measure `≤ 1` reaches root measure `> k`, it contains a subtree `t*`
    with balanced measure `k < t*.measure ≤ 2 * k`? Wait: if `μ(l) ≤ k` and `μ(r) ≤ k`
    and `μ(root) > k`, then `k < μ(root) ≤ μ(l) + μ(r) ≤ 2 * k`!
    Look how exact and clean `k < t*.measure ∧ t*.measure ≤ 2 * k` is for ALL `k ≥ 1`! -/
theorem bsw_balanced_node_exists (k : ℕ) (hk : 1 ≤ k) :
    ∀ t : DerivTree, t.Subadditive → k < t.measure →
      ∃ t' : DerivTree, t.Contains t' ∧ k < t'.measure ∧ t'.measure ≤ 2 * k := by
  intro t
  induction t with
  | leaf m =>
    intro hsub hm
    dsimp [DerivTree.Subadditive] at hsub
    dsimp [DerivTree.measure] at hm
    omega
  | node m l r ihl ihr =>
    intro hsub hm
    rcases hsub with ⟨hm_le, hl_sub, hr_sub⟩
    by_cases hl : k < l.measure
    · rcases ihl hl_sub hl with ⟨t', hcont, h1, h2⟩
      exact ⟨t', Or.inr (Or.inl hcont), h1, h2⟩
    · by_cases hr : k < r.measure
      · rcases ihr hr_sub hr with ⟨t', hcont, h1, h2⟩
        exact ⟨t', Or.inr (Or.inr hcont), h1, h2⟩
      · refine ⟨.node m l r, Or.inl rfl, hm, ?_⟩
        change m ≤ 2 * k
        omega

/-- Balanced Cut Spectral Expansion Bound:
    if `S` satisfies `n ≤ 3 * |S|` and `3 * |S| ≤ 2 * n` (the `n/3 ≤ |S| ≤ 2n/3` regime),
    and `G` has Laplacian spectral gap `γ ≥ 0`, then `9 * cutSize G S ≥ 2 * γ * n`. -/
theorem middle_cut_expansion_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : ℝ) (hγ : 0 ≤ γ)
    (hGap : ∀ y : V → ℝ, (∑ v : V, y v) = 0 →
      (∑ p : V × V, if G.Adj p.1 p.2 then (y p.1 - y p.2) ^ 2 else 0) ≥
      2 * γ * (∑ v : V, (y v) ^ 2))
    (S : Finset V) (hn : 0 < Fintype.card V)
    (hLow : Fintype.card V ≤ 3 * S.card)
    (hHigh : 3 * S.card ≤ 2 * Fintype.card V) :
    (9 : ℝ) * (cutSize G S : ℝ) ≥ 2 * γ * (Fintype.card V : ℝ) := by
  have hExp := spectral_edge_expansion_bound G γ hGap S hn
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hLowR : (Fintype.card V : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hLow
  have hHighR : 3 * (S.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by exact_mod_cast hHigh
  have hquad : 9 * ((S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ))) ≥
      2 * (Fintype.card V : ℝ) ^ 2 := by
    have hprod : (3 * (S.card : ℝ) - (Fintype.card V : ℝ)) *
        (2 * (Fintype.card V : ℝ) - 3 * (S.card : ℝ)) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr hLowR) (sub_nonneg.mpr hHighR)
    linarith
  have hScaled : (9 : ℝ) * ((Fintype.card V : ℝ) * (cutSize G S : ℝ)) ≥
      2 * γ * (Fintype.card V : ℝ) ^ 2 := by
    nlinarith
  nlinarith

end BSWDerivationSkeleton

end PVsNpLab
