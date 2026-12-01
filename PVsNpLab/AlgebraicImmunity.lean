import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Algebraic Immunity of OR-Lifted & IND₂-Lifted Parity (Alekhnovich–Razborov Pillar B)

Proves over ANY commutative ring `R` (hence over `ZMod 2`, `ℚ`, `ℝ`, `𝔽_p`) for all `2 ≤ d`:
1. `or_lifted_parity_degree1_immune`: No nonzero degree-1 polynomial
   `c₀ + ∑ i, (α i * boolToR (a i) + β i * boolToR (b i))`
   vanishes on all satisfying assignments of an OR-lifted parity constraint
   `∑ i, boolToZ2 (a i || b i) = target`.
2. `ind2_lifted_parity_degree1_immune`: No nonzero degree-1 polynomial
   `c₀ + ∑ i, (α i * boolToR (s i) + β i * boolToR (y0 i) + γ i * boolToR (y1 i))`
   vanishes on all satisfying assignments of an Indexing-lifted (`IND₂`) parity constraint
   `∑ i, boolToZ2 (if s i then y1 i else y0 i) = target`.
-/

namespace PVsNpLab

section AlgebraicImmunity

open Finset

/-- Embed `Bool` into any ring `R` as `0` or `1`. -/
def boolToR {R : Type*} [Ring R] (b : Bool) : R := if b then 1 else 0

/-- Embed `Bool` into `ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma exists_other_parity {d : ℕ} (hd : 2 ≤ d) (i : Fin d) (target : ZMod 2) :
    ∃ z : Fin d → Bool, z i = true ∧ (∑ j : Fin d, boolToZ2 (z j)) = target := by
  classical
  fin_cases target
  · -- target = 0: pick j ≠ i, set z i = true, z j = true, others false
    have hex : ∃ j : Fin d, j ≠ i := by
      by_contra hnone
      push Not at hnone
      have hcard : Fintype.card (Fin d) ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hnone a, hnone b]
      simp at hcard
      omega
    rcases hex with ⟨j, hji⟩
    refine ⟨fun x => x = i ∨ x = j, by simp, ?_⟩
    have hsplit :
        (∑ x : Fin d, boolToZ2 (decide (x = i ∨ x = j))) =
        boolToZ2 true + boolToZ2 true := by
      have hsum :
          (∑ x : Fin d, boolToZ2 (decide (x = i ∨ x = j))) =
          ∑ x ∈ ({i, j} : Finset (Fin d)), boolToZ2 (decide (x = i ∨ x = j)) := by
        rw [← Finset.sum_subset (Finset.subset_univ {i, j})]
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2, boolToZ2]
      rw [hsum, Finset.sum_pair hji.symm]
      simp
    rw [hsplit]
    exact zmod2_one_add_one
  · -- target = 1: set z i = true, all others false
    refine ⟨fun x => decide (x = i), by simp, ?_⟩
    have hsum :
        (∑ x : Fin d, boolToZ2 (decide (x = i))) = boolToZ2 true := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi
        simp [hxi, boolToZ2]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    rfl

/-- **Pillar B Degree-1 Immunity (OR-Lift):**
    Over ANY commutative ring `R`, for any `d ≥ 2` and any `target : ZMod 2`,
    no nonzero degree-1 polynomial annihilates `∑ i, (a_i ∨ b_i) = target`. -/
theorem or_lifted_parity_degree1_immune {R : Type*} [CommRing R]
    {d : ℕ} (hd : 2 ≤ d) (target : ZMod 2)
    (c₀ : R) (α β : Fin d → R)
    (hAnn : ∀ a b : Fin d → Bool,
      (∑ i : Fin d, boolToZ2 (a i || b i)) = target →
      c₀ + ∑ i : Fin d, (α i * boolToR (a i) + β i * boolToR (b i)) = 0) :
    c₀ = 0 ∧ (∀ i, α i = 0) ∧ (∀ i, β i = 0) := by
  classical
  have hCoeff : ∀ i : Fin d, α i = 0 ∧ β i = 0 := by
    intro i
    rcases exists_other_parity hd i target with ⟨z, hzi, hsumz⟩
    let a11 : Fin d → Bool := z
    let b11 : Fin d → Bool := fun j => if j = i then true else false
    let a01 : Fin d → Bool := fun j => if j = i then false else z j
    let b01 : Fin d → Bool := b11
    let a10 : Fin d → Bool := a11
    let b10 : Fin d → Bool := fun _ => false
    have h11 : (∑ j : Fin d, boolToZ2 (a11 j || b11 j)) = target := by
      rw [← hsumz]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj; simp [a11, b11, hzi]
      · simp [a11, b11, hj]
    have h01 : (∑ j : Fin d, boolToZ2 (a01 j || b01 j)) = target := by
      rw [← hsumz]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj; simp [a01, b01, b11, hzi]
      · simp [a01, b01, b11, hj]
    have h10 : (∑ j : Fin d, boolToZ2 (a10 j || b10 j)) = target := by
      rw [← hsumz]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [a10, a11, b10]
    have e11 := hAnn a11 b11 h11
    have e01 := hAnn a01 b01 h01
    have e10 := hAnn a10 b10 h10
    have hα : α i = 0 := by
      have hdiff :
          (c₀ + ∑ j : Fin d, (α j * boolToR (a11 j) + β j * boolToR (b11 j))) -
          (c₀ + ∑ j : Fin d, (α j * boolToR (a01 j) + β j * boolToR (b01 j))) = α i := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [a11, a01, b11, b01, hzi, boolToR]
        · intro j _ hji
          simp [a11, a01, b11, b01, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [e11, e01, sub_zero] at hdiff
      exact hdiff.symm
    have hβ : β i = 0 := by
      have hdiff :
          (c₀ + ∑ j : Fin d, (α j * boolToR (a11 j) + β j * boolToR (b11 j))) -
          (c₀ + ∑ j : Fin d, (α j * boolToR (a10 j) + β j * boolToR (b10 j))) = β i := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [a11, a10, b11, b10, hzi, boolToR]
        · intro j _ hji
          simp [a11, a10, b11, b10, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [e11, e10, sub_zero] at hdiff
      exact hdiff.symm
    exact ⟨hα, hβ⟩
  have hc₀ : c₀ = 0 := by
    let i₀ : Fin d := ⟨0, by omega⟩
    rcases exists_other_parity hd i₀ target with ⟨z, _, hsumz⟩
    have hz := hAnn z (fun _ => false) (by simpa using hsumz)
    have hsum0 : ∑ i : Fin d, (α i * boolToR (z i) + β i * boolToR false) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp [(hCoeff i).1, (hCoeff i).2]
    rw [hsum0, add_zero] at hz
    exact hz
  exact ⟨hc₀, fun i => (hCoeff i).1, fun i => (hCoeff i).2⟩

/-- **Pillar B Degree-1 Immunity (Indexing `IND₂`-Lift):**
    Over ANY commutative ring `R`, for any `d ≥ 2` and any `target : ZMod 2`,
    no nonzero degree-1 polynomial annihilates `∑ i, (if s_i then y1_i else y0_i) = target`. -/
theorem ind2_lifted_parity_degree1_immune {R : Type*} [CommRing R]
    {d : ℕ} (hd : 2 ≤ d) (target : ZMod 2)
    (c₀ : R) (α β γ : Fin d → R)
    (hAnn : ∀ s y0 y1 : Fin d → Bool,
      (∑ i : Fin d, boolToZ2 (if s i then y1 i else y0 i)) = target →
      c₀ + ∑ i : Fin d,
        (α i * boolToR (s i) + β i * boolToR (y0 i) + γ i * boolToR (y1 i)) = 0) :
    c₀ = 0 ∧ (∀ i, α i = 0) ∧ (∀ i, β i = 0) ∧ (∀ i, γ i = 0) := by
  classical
  have hCoeff : ∀ i : Fin d, α i = 0 ∧ β i = 0 ∧ γ i = 0 := by
    intro i
    rcases exists_other_parity hd i target with ⟨z, hzi, hsumz⟩
    -- At block `i`, evaluate `(s_i, y0_i, y1_i)` at:
    --   p010 = (false, true, false)  -> output true
    --   p011 = (false, true, true)   -> output true  (diff gives γ i = 0)
    --   p111 = (true, true, true)    -> output true  (diff with p011 gives α i = 0)
    --   p101 = (true, false, true)   -> output true  (diff with p111 gives β i = 0)
    let s0 : Fin d → Bool := fun _ => false
    let s1 : Fin d → Bool := fun j => if j = i then true else false
    let y0_1 : Fin d → Bool := z
    let y0_0 : Fin d → Bool := fun j => if j = i then false else z j
    let y1_0 : Fin d → Bool := fun _ => false
    let y1_1 : Fin d → Bool := fun j => if j = i then true else false
    have h010 : (∑ j : Fin d, boolToZ2 (if s0 j then y1_0 j else y0_1 j)) = target := by
      simpa [s0, y0_1] using hsumz
    have h011 : (∑ j : Fin d, boolToZ2 (if s0 j then y1_1 j else y0_1 j)) = target := by
      simpa [s0, y0_1] using hsumz
    have h111 : (∑ j : Fin d, boolToZ2 (if s1 j then y1_1 j else y0_1 j)) = target := by
      rw [← hsumz]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj; simp [s1, y1_1, y0_1, hzi]
      · simp [s1, y0_1, hj]
    have h101 : (∑ j : Fin d, boolToZ2 (if s1 j then y1_1 j else y0_0 j)) = target := by
      rw [← hsumz]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = i
      · subst hj; simp [s1, y1_1, y0_0, hzi]
      · simp [s1, y0_0, hj]
    have e010 := hAnn s0 y0_1 y1_0 h010
    have e011 := hAnn s0 y0_1 y1_1 h011
    have e111 := hAnn s1 y0_1 y1_1 h111
    have e101 := hAnn s1 y0_0 y1_1 h101
    have hγ : γ i = 0 := by
      have hd1 :
          (c₀ + ∑ j : Fin d, (α j * boolToR (s0 j) + β j * boolToR (y0_1 j) + γ j * boolToR (y1_1 j))) -
          (c₀ + ∑ j : Fin d, (α j * boolToR (s0 j) + β j * boolToR (y0_1 j) + γ j * boolToR (y1_0 j))) = γ i := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [y1_1, y1_0, boolToR]
        · intro j _ hji; simp [y1_1, y1_0, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [e011, e010, sub_zero] at hd1; exact hd1.symm
    have hα : α i = 0 := by
      have hd2 :
          (c₀ + ∑ j : Fin d, (α j * boolToR (s1 j) + β j * boolToR (y0_1 j) + γ j * boolToR (y1_1 j))) -
          (c₀ + ∑ j : Fin d, (α j * boolToR (s0 j) + β j * boolToR (y0_1 j) + γ j * boolToR (y1_1 j))) = α i := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [s1, s0, boolToR]
        · intro j _ hji; simp [s1, s0, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [e111, e011, sub_zero] at hd2; exact hd2.symm
    have hβ : β i = 0 := by
      have hd3 :
          (c₀ + ∑ j : Fin d, (α j * boolToR (s1 j) + β j * boolToR (y0_1 j) + γ j * boolToR (y1_1 j))) -
          (c₀ + ∑ j : Fin d, (α j * boolToR (s1 j) + β j * boolToR (y0_0 j) + γ j * boolToR (y1_1 j))) = β i := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [y0_1, y0_0, hzi, boolToR]
        · intro j _ hji; simp [y0_1, y0_0, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [e111, e101, sub_zero] at hd3; exact hd3.symm
    exact ⟨hα, hβ, hγ⟩
  have hc₀ : c₀ = 0 := by
    let i₀ : Fin d := ⟨0, by omega⟩
    rcases exists_other_parity hd i₀ target with ⟨z, _, hsumz⟩
    have hz := hAnn (fun _ => false) z (fun _ => false) (by simpa using hsumz)
    have hsum0 :
        ∑ i : Fin d, (α i * boolToR false + β i * boolToR (z i) + γ i * boolToR false) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      simp [(hCoeff i).1, (hCoeff i).2.1, (hCoeff i).2.2]
    rw [hsum0, add_zero] at hz
    exact hz
  exact ⟨hc₀, fun i => (hCoeff i).1, fun i => (hCoeff i).2.1, fun i => (hCoeff i).2.2⟩

end AlgebraicImmunity

end PVsNpLab
