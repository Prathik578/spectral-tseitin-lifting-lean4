import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import PVsNpLab.BSWWidthToSize
import PVsNpLab.AlgebraicImmunity

/-!
# Monotone Circuit Lifting & Higher-Degree Algebraic Immunity (Stage 1 — 2/3 Milestone)

Literature Borrowed & Cited:
1. Garg, Göös, Kamath, Sokolov (2020), *Monotone Circuit Lower Bounds from Resolution*,
   ECCC TR17-175 / STOC 2018 / Theory of Computing 16(13).
2. de Rezende, Fleming, Janett, Nordström, Pang (STOC 2025), *Truly Supercritical
   Trade-Offs for Resolution, Cutting Planes, Monotone Circuits, and Weisfeiler–Leman*,
   arXiv:2411.14267 / ECCC TR24-185.
3. Alekhnovich & Razborov (2003), *Lower Bounds for Polynomial Calculus: Non-Binomial Case*,
   FOCS 2001 / Steklov 242.
4. Fedor Part (Nov 2026), *Nonnegative Rank Bounds for the Algebraic Monotone Calculus*,
   arXiv:2611.01055.

Machine-Verified Results (zero `sorry`):
1. Higher-Degree Algebraic Immunity (`andK_lifted_parity_degree_lt_immune`,
   `orK_lifted_parity_degree_lt_immune`): over ANY commutative ring `R`, no nonzero
   multilinear polynomial of degree `< min d k` vanishes on `d`-term `AND_k` / `OR_k`
   lifted parity constraints (generalizing `AlgebraicImmunity.lean` beyond degree 1).
2. Monotone Formulas (`MonFormula`) & Monotone Rectangle Covers (`monFormula_rectangle_cover`,
   `monFormula_size_ge_of_rectangle_density`): Razborov / Karchmer–Wigderson partition bound.
3. Shared-Wire Monotone DAG Circuits (`MonDAG`, `monDAG_monotone`) and Razborov–GGKS
   Approximation Union Bound (`monDAG_approximation_lower_bound`).
4. `ggks_expander_monotone_lifting_bridge`: connects `lifted_tseitin_width_lower_bound`
   (`BSWWidthLowerBound.lean`) + query-simulation certificates to super-polynomial
   monotone formula/circuit lower bounds on lifted expanders.
-/

namespace PVsNpLab

section HigherDegreeAlgebraicImmunity

/-- Evaluate a multilinear polynomial `coeff : Finset ι → R` at `x : ι → Bool`. -/
def evalMultilinear {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (coeff : Finset ι → R) (x : ι → Bool) : R :=
  ∑ S : Finset ι, coeff S * ∏ v ∈ S, boolToR (x v)

private lemma boolToR_if_subset {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A T : Finset ι) :
    (∏ u ∈ A, (boolToR (if u ∈ T then true else false) : R)) = if A ⊆ T then 1 else 0 := by
  by_cases hSub : A ⊆ T
  · rw [if_pos hSub]
    refine Finset.prod_eq_one (fun u hu => ?_)
    simp [hSub hu, boolToR]
  · rw [if_neg hSub]
    rcases Finset.not_subset.mp hSub with ⟨u₀, hu₀A, hu₀T⟩
    refine Finset.prod_eq_zero hu₀A ?_
    simp [hu₀T, boolToR]

private lemma sum_powerset_alternating_eq_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    {S A : Finset ι} (hAS : A ⊆ S) (hNe : A ≠ S) :
    (∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * (if A ⊆ T then 1 else 0)) = 0 := by
  classical
  have hSS : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hNe⟩
  obtain ⟨s₀, hs₀S, hs₀A⟩ := Finset.exists_of_ssubset hSS
  let S' := S.erase s₀
  have hs₀S' : s₀ ∉ S' := Finset.notMem_erase s₀ S
  have hIns : insert s₀ S' = S := Finset.insert_erase hs₀S
  have hDisj : Disjoint S'.powerset (S'.powerset.image (insert s₀)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
    have := Finset.mem_powerset.mp hT1 (Finset.mem_insert_self s₀ U)
    exact hs₀S' this
  have hInj : ∀ U₁ ∈ S'.powerset, ∀ U₂ ∈ S'.powerset, insert s₀ U₁ = insert s₀ U₂ → U₁ = U₂ := by
    intro U₁ hU₁ U₂ hU₂ hEq
    have hs1 : s₀ ∉ U₁ := fun h => hs₀S' (Finset.mem_powerset.mp hU₁ h)
    have hs2 : s₀ ∉ U₂ := fun h => hs₀S' (Finset.mem_powerset.mp hU₂ h)
    have h1 := congrArg (fun X => X.erase s₀) hEq
    simpa [Finset.erase_insert hs1, Finset.erase_insert hs2] using h1
  conv_lhs => rw [← hIns, Finset.powerset_insert]
  rw [Finset.sum_union hDisj, Finset.sum_image hInj, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun T hT => ?_)
  have hTS' : T ⊆ S' := Finset.mem_powerset.mp hT
  have hsT : s₀ ∉ T := fun h => hs₀S' (hTS' h)
  have hTcard : T.card ≤ S'.card := Finset.card_le_card hTS'
  have hScard : S.card = S'.card + 1 := by
    rw [← hIns, Finset.card_insert_of_notMem hs₀S']
  have hSubIff : (A ⊆ insert s₀ T) ↔ (A ⊆ T) := by
    constructor
    · intro h x hxA
      rcases Finset.mem_insert.mp (h hxA) with rfl | hxT
      · exact absurd hxA hs₀A
      · exact hxT
    · intro h x hxA
      exact Finset.mem_insert_of_mem (h hxA)
  rw [Finset.card_insert_of_notMem hsT]
  have hDiff : (insert s₀ S').card - T.card = ((insert s₀ S').card - (T.card + 1)) + 1 := by
    rw [Finset.card_insert_of_notMem hs₀S']
    omega
  rw [hDiff, pow_succ]
  by_cases hAT : A ⊆ T
  · have hATi : A ⊆ insert s₀ T := hSubIff.mpr hAT
    rw [if_pos hAT, if_pos hATi]
    ring
  · have hATi : ¬ A ⊆ insert s₀ T := fun h => hAT (hSubIff.mp h)
    rw [if_neg hAT, if_neg hATi]
    ring

private lemma sum_powerset_alternating_self {ι R : Type*} [DecidableEq ι] [CommRing R]
    (S : Finset ι) :
    (∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * (if S ⊆ T then 1 else 0)) = 1 := by
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hNe
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hNotSub : ¬ S ⊆ T := fun hST => hNe (Finset.Subset.antisymm hTS hST)
    simp [hNotSub]
  · intro hS
    exact absurd (Finset.mem_powerset_self S) hS

/-- **Boolean Derivative Extraction Lemma:**
    If `S` has maximal cardinality among all nonzero coefficients of `coeff`,
    then for ANY background completion `z : ι → Bool`, the alternating sum over `T ⊆ S`
    of `evalMultilinear coeff (xT T)` equals `coeff S`. -/
private theorem alternating_derivative_extracts_max_coeff
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (coeff : Finset ι → R) (S : Finset ι)
    (hMax : ∀ U : Finset ι, coeff U ≠ 0 → U.card ≤ S.card)
    (z : ι → Bool) :
    (∑ T ∈ S.powerset,
      (-1 : R) ^ (S.card - T.card) *
        evalMultilinear coeff (fun v => if v ∈ S then (if v ∈ T then true else false) else z v)) =
      coeff S := by
  classical
  have hExpand :
      (∑ T ∈ S.powerset,
        (-1 : R) ^ (S.card - T.card) *
          evalMultilinear coeff (fun v => if v ∈ S then (if v ∈ T then true else false) else z v)) =
      ∑ U : Finset ι, coeff U * (∏ v ∈ U \ S, boolToR (z v)) *
        (∑ T ∈ S.powerset,
          (-1 : R) ^ (S.card - T.card) * (if U ∩ S ⊆ T then 1 else 0)) := by
    simp only [evalMultilinear, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    have hSplitProd : ∀ T ∈ S.powerset,
        (∏ v ∈ U, (boolToR (if v ∈ S then (if v ∈ T then true else false) else z v) : R)) =
          (∏ v ∈ U \ S, (boolToR (z v) : R)) * (if U ∩ S ⊆ T then (1 : R) else 0) := by
      intro T _
      conv_lhs => rw [← Finset.sdiff_union_inter U S, Finset.prod_union (Finset.disjoint_sdiff_inter U S)]
      have hOut :
          (∏ v ∈ U \ S, (boolToR (if v ∈ S then (if v ∈ T then true else false) else z v) : R)) =
            ∏ v ∈ U \ S, (boolToR (z v) : R) := by
        refine Finset.prod_congr rfl (fun v hv => ?_)
        rw [if_neg (Finset.mem_sdiff.mp hv).2]
      have hIn :
          (∏ v ∈ U ∩ S, (boolToR (if v ∈ S then (if v ∈ T then true else false) else z v) : R)) =
            if U ∩ S ⊆ T then (1 : R) else 0 := by
        calc
          (∏ v ∈ U ∩ S, (boolToR (if v ∈ S then (if v ∈ T then true else false) else z v) : R))
              = ∏ v ∈ U ∩ S, (boolToR (if v ∈ T then true else false) : R) := by
                refine Finset.prod_congr rfl (fun v hv => ?_)
                rw [if_pos (Finset.mem_inter.mp hv).2]
          _ = if U ∩ S ⊆ T then (1 : R) else 0 := boolToR_if_subset (U ∩ S) T
      rw [hOut, hIn]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [hSplitProd T hT]
    ring
  rw [hExpand]
  rw [Finset.sum_eq_single S]
  · rw [Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.inter_self,
      sum_powerset_alternating_self, mul_one]
  · intro U _ hUNe
    by_cases hU0 : coeff U = 0
    · simp [hU0]
    · have hInterNe : U ∩ S ≠ S := by
        intro hEq
        have hSub : S ⊆ U := hEq ▸ Finset.inter_subset_left
        exact hUNe (Finset.eq_of_subset_of_card_le hSub (hMax U hU0)).symm
      rw [sum_powerset_alternating_eq_zero Finset.inter_subset_right hInterNe]
      ring
  · intro hS
    exact absurd (Finset.mem_univ S) hS

/-- **Higher-Degree Algebraic Immunity (`AND_k`-Lifted Parity):**
    Over ANY commutative ring `R`, for any `d, k ≥ 1` and `target : ZMod 2`,
    no nonzero multilinear polynomial of total degree `< min d k` vanishes on all
    satisfying assignments of `∑ i : Fin d, (⋀ j : Fin k, x (i, j)) = target (mod 2)`. -/
theorem andK_lifted_parity_degree_lt_immune {R : Type*} [CommRing R]
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (target : ZMod 2)
    (coeff : Finset (Fin d × Fin k) → R)
    (hDeg : ∀ S, min d k ≤ S.card → coeff S = 0)
    (hAnn : ∀ x : Fin d × Fin k → Bool,
      (∑ i : Fin d, if (∀ j : Fin k, x (i, j) = true) then (1 : ZMod 2) else 0) = target →
      evalMultilinear coeff x = 0) :
    ∀ S, coeff S = 0 := by
  classical
  by_contra hNotZero
  push Not at hNotZero
  let nz := (Finset.univ : Finset (Finset (Fin d × Fin k))).filter (fun T => coeff T ≠ 0)
  have hNz : nz.Nonempty := by
    rcases hNotZero with ⟨T₀, hT₀⟩
    exact ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩⟩
  obtain ⟨S, hSNz, hSMax⟩ := Finset.exists_max_image nz Finset.card hNz
  have hS_ne : coeff S ≠ 0 := (Finset.mem_filter.mp hSNz).2
  have hS_lt : S.card < min d k := by
    by_contra hGe
    exact hS_ne (hDeg S (by omega))
  have hMaxAll : ∀ U : Finset (Fin d × Fin k), coeff U ≠ 0 → U.card ≤ S.card :=
    fun U hU => hSMax U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
  -- Since `S.card < d`, there exists an untouched block `i₀ : Fin d` completely disjoint from `S`.
  have hUntouched : ∃ i₀ : Fin d, ∀ j : Fin k, (i₀, j) ∉ S := by
    by_contra hAllHit
    push Not at hAllHit
    choose w hw using hAllHit
    let img := (Finset.univ : Finset (Fin d)).image (fun i => (i, w i))
    have hSub : img ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hw i
    have hInj : ∀ i₁ ∈ (Finset.univ : Finset (Fin d)),
        ∀ i₂ ∈ (Finset.univ : Finset (Fin d)), (i₁, w i₁) = (i₂, w i₂) → i₁ = i₂ :=
      fun _ _ _ _ h => congrArg Prod.fst h
    have hCard : d ≤ img.card := by
      rw [Finset.card_image_of_injOn hInj]
      simp
    have hLe : img.card ≤ S.card := Finset.card_le_card hSub
    omega
  -- Since `S.card < k`, every block `i` has an index `w_i` outside `S`.
  have hWitness : ∀ i : Fin d, ∃ w : Fin k, (i, w) ∉ S := by
    intro i
    by_contra hFull
    push Not at hFull
    let img := (Finset.univ : Finset (Fin k)).image (fun j => (i, j))
    have hSub : img ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hFull j
    have hInj : ∀ j₁ ∈ (Finset.univ : Finset (Fin k)),
        ∀ j₂ ∈ (Finset.univ : Finset (Fin k)), (i, j₁) = (i, j₂) → j₁ = j₂ :=
      fun _ _ _ _ h => congrArg Prod.snd h
    have hCard : k ≤ img.card := by
      rw [Finset.card_image_of_injOn hInj]
      simp
    have hLe : img.card ≤ S.card := Finset.card_le_card hSub
    omega
  rcases hUntouched with ⟨i₀, hi₀⟩
  choose wit hwit using hWitness
  let tgtBool : Bool := decide (target = 1)
  let z : Fin d × Fin k → Bool := fun v => if v.1 = i₀ then tgtBool else false
  have hSatAll : ∀ T ∈ S.powerset,
      (∑ i : Fin d,
        if (∀ j : Fin k,
          (if (i, j) ∈ S then (if (i, j) ∈ T then true else false) else z (i, j)) = true)
        then (1 : ZMod 2) else 0) = target := by
    intro T _
    rw [Finset.sum_eq_single i₀]
    · have hi₀Block :
          (∀ j : Fin k,
            (if (i₀, j) ∈ S then (if (i₀, j) ∈ T then true else false) else z (i₀, j)) = true) ↔
          target = 1 := by
        have hk0 : Fin k := ⟨0, hk⟩
        simp [hi₀, z, tgtBool]
        exact ⟨fun h => h hk0, fun h _ => h⟩
      by_cases ht : target = 1
      · rw [if_pos (hi₀Block.mpr ht), ht]
      · have ht0 : target = 0 := by
          fin_cases target
          · rfl
          · exact absurd rfl ht
        rw [if_neg (by rw [hi₀Block]; exact ht), ht0]
    · intro i _ hi
      rw [if_neg]
      intro hAllTrue
      have hw := hAllTrue (wit i)
      rw [if_neg (hwit i)] at hw
      simp [z, hi] at hw
    · intro hMem
      exact absurd (Finset.mem_univ i₀) hMem
  have hZeroSum :
      (∑ T ∈ S.powerset,
        (-1 : R) ^ (S.card - T.card) *
          evalMultilinear coeff (fun v => if v ∈ S then (if v ∈ T then true else false) else z v)) =
        0 := by
    refine Finset.sum_eq_zero (fun T hT => ?_)
    rw [hAnn _ (hSatAll T hT), mul_zero]
  rw [alternating_derivative_extracts_max_coeff coeff S hMaxAll z] at hZeroSum
  exact hS_ne hZeroSum

/-- **Higher-Degree Algebraic Immunity (`OR_k`-Lifted Parity):**
    Over ANY commutative ring `R`, for any `d, k ≥ 1` and `target : ZMod 2`,
    no nonzero multilinear polynomial of total degree `< min d k` vanishes on all
    satisfying assignments of `∑ i : Fin d, (⋁ j : Fin k, x (i, j)) = target (mod 2)`. -/
theorem orK_lifted_parity_degree_lt_immune {R : Type*} [CommRing R]
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (target : ZMod 2)
    (coeff : Finset (Fin d × Fin k) → R)
    (hDeg : ∀ S, min d k ≤ S.card → coeff S = 0)
    (hAnn : ∀ x : Fin d × Fin k → Bool,
      (∑ i : Fin d, if (∃ j : Fin k, x (i, j) = true) then (1 : ZMod 2) else 0) = target →
      evalMultilinear coeff x = 0) :
    ∀ S, coeff S = 0 := by
  classical
  -- Dualize via `y(v) = !x(v)`: notice `∃ j, x(i,j)=true` iff `¬(∀ j, y(i,j)=true)`.
  --Wait: let's avoid polynomial substitution and prove identically using the untouched block `i₀`
  --with `z (i, j) = true` for `i ≠ i₀` (forcing `OR_k = 1` on `i ≠ i₀`) and balancing on `i₀`!
  by_contra hNotZero
  push Not at hNotZero
  let nz := (Finset.univ : Finset (Finset (Fin d × Fin k))).filter (fun T => coeff T ≠ 0)
  have hNz : nz.Nonempty := by
    rcases hNotZero with ⟨T₀, hT₀⟩
    exact ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀⟩⟩
  obtain ⟨S, hSNz, hSMax⟩ := Finset.exists_max_image nz Finset.card hNz
  have hS_ne : coeff S ≠ 0 := (Finset.mem_filter.mp hSNz).2
  have hS_lt : S.card < min d k := by
    by_contra hGe
    exact hS_ne (hDeg S (by omega))
  have hMaxAll : ∀ U : Finset (Fin d × Fin k), coeff U ≠ 0 → U.card ≤ S.card :=
    fun U hU => hSMax U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
  have hUntouched : ∃ i₀ : Fin d, ∀ j : Fin k, (i₀, j) ∉ S := by
    by_contra hAllHit
    push Not at hAllHit
    choose w hw using hAllHit
    let img := (Finset.univ : Finset (Fin d)).image (fun i => (i, w i))
    have hSub : img ⊆ S := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hw i
    have hInj : ∀ i₁ ∈ (Finset.univ : Finset (Fin d)),
        ∀ i₂ ∈ (Finset.univ : Finset (Fin d)), (i₁, w i₁) = (i₂, w i₂) → i₁ = i₂ :=
      fun _ _ _ _ h => congrArg Prod.fst h
    have hCard : d ≤ img.card := by
      rw [Finset.card_image_of_injOn hInj]
      simp
    have hLe : img.card ≤ S.card := Finset.card_le_card hSub
    omega
  have hWitness : ∀ i : Fin d, ∃ w : Fin k, (i, w) ∉ S := by
    intro i
    by_contra hFull
    push Not at hFull
    let img := (Finset.univ : Finset (Fin k)).image (fun j => (i, j))
    have hSub : img ⊆ S := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hFull j
    have hInj : ∀ j₁ ∈ (Finset.univ : Finset (Fin k)),
        ∀ j₂ ∈ (Finset.univ : Finset (Fin k)), (i, j₁) = (i, j₂) → j₁ = j₂ :=
      fun _ _ _ _ h => congrArg Prod.snd h
    have hCard : k ≤ img.card := by
      rw [Finset.card_image_of_injOn hInj]
      simp
    have hLe : img.card ≤ S.card := Finset.card_le_card hSub
    omega
  rcases hUntouched with ⟨i₀, hi₀⟩
  choose wit hwit using hWitness
  let otherParity : ZMod 2 := ∑ _i ∈ (Finset.univ : Finset (Fin d)).erase i₀, (1 : ZMod 2)
  let tgtBool : Bool := decide (target ≠ otherParity)
  let z : Fin d × Fin k → Bool := fun v => if v.1 = i₀ then tgtBool else true
  have hSatAll : ∀ T ∈ S.powerset,
      (∑ i : Fin d,
        if (∃ j : Fin k,
          (if (i, j) ∈ S then (if (i, j) ∈ T then true else false) else z (i, j)) = true)
        then (1 : ZMod 2) else 0) = target := by
    intro T _
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin d)) _ (Finset.mem_univ i₀)]
    have hOtherSum :
        (∑ i ∈ (Finset.univ : Finset (Fin d)).erase i₀,
          if (∃ j : Fin k,
            (if (i, j) ∈ S then (if (i, j) ∈ T then true else false) else z (i, j)) = true)
          then (1 : ZMod 2) else 0) = otherParity := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      rw [if_pos]
      refine ⟨wit i, ?_⟩
      rw [if_neg (hwit i)]
      simp [z, hne]
    rw [hOtherSum]
    have hi₀Term :
        (if (∃ j : Fin k,
          (if (i₀, j) ∈ S then (if (i₀, j) ∈ T then true else false) else z (i₀, j)) = true)
        then (1 : ZMod 2) else 0) = (if target ≠ otherParity then (1 : ZMod 2) else 0) := by
      have hk0 : Fin k := ⟨0, hk⟩
      by_cases ht : target ≠ otherParity
      · rw [if_pos ht, if_pos]
        exact ⟨hk0, by simp [hi₀, z, tgtBool, ht]⟩
      · rw [if_neg ht, if_neg]
        rintro ⟨j, hj⟩
        simp [hi₀, z, tgtBool, ht] at hj
    rw [hi₀Term]
    have hz2 : ∀ a b : ZMod 2, (if a ≠ b then (1 : ZMod 2) else 0) + b = a := by decide
    exact hz2 target otherParity
  have hZeroSum :
      (∑ T ∈ S.powerset,
        (-1 : R) ^ (S.card - T.card) *
          evalMultilinear coeff (fun v => if v ∈ S then (if v ∈ T then true else false) else z v)) =
        0 := by
    refine Finset.sum_eq_zero (fun T hT => ?_)
    rw [hAnn _ (hSatAll T hT), mul_zero]
  rw [alternating_derivative_extracts_max_coeff coeff S hMaxAll z] at hZeroSum
  exact hS_ne hZeroSum

end HigherDegreeAlgebraicImmunity

section MonotoneCircuits

/-- Inductive Monotone Boolean Formula (`{AND, OR}` only, zero `NOT` gates). -/
inductive MonFormula (α : Type*) where
  | const (b : Bool) : MonFormula α
  | var (x : α) : MonFormula α
  | and (f g : MonFormula α) : MonFormula α
  | or (f g : MonFormula α) : MonFormula α

def MonFormula.eval {α : Type*} (ρ : α → Bool) : MonFormula α → Bool
  | .const b => b
  | .var x => ρ x
  | .and f g => f.eval ρ && g.eval ρ
  | .or f g => f.eval ρ || g.eval ρ

def MonFormula.size {α : Type*} : MonFormula α → ℕ
  | .const _ => 1
  | .var _ => 1
  | .and f g => f.size + g.size
  | .or f g => f.size + g.size

theorem monFormula_monotone {α : Type*} (F : MonFormula α) {ρ ρ' : α → Bool}
    (hle : ∀ x, ρ x = true → ρ' x = true) :
    F.eval ρ = true → F.eval ρ' = true := by
  induction F with
  | const b => exact id
  | var x => exact hle x
  | and f g ihf ihg =>
    intro h
    simp only [MonFormula.eval, Bool.and_eq_true] at h ⊢
    exact ⟨ihf h.1, ihg h.2⟩
  | or f g ihf ihg =>
    intro h
    simp only [MonFormula.eval, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (ihf h)
    · exact Or.inr (ihg h)

/-- A monochromatic variable-witnessed rectangle separating `A` (`x_i = 1`) from `B` (`x_i = 0`). -/
structure MonoRect (α : Type*) (β : Type*) where
  A : Finset β
  B : Finset β
  varIdx : α
  deriving DecidableEq

/-- **Razborov–Karchmer–Wigderson Rectangle Cover Theorem:**
    Every monotone formula `F` separating `U` (`F u = true`) from `V` (`F w = false`)
    induces a cover of `U ×ˢ V` by at most `F.size` monochromatic variable rectangles. -/
theorem monFormula_rectangle_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (evalIdx : β → α → Bool) (F : MonFormula α) :
    ∀ (U V : Finset β),
      (∀ u ∈ U, F.eval (evalIdx u) = true) →
      (∀ w ∈ V, F.eval (evalIdx w) = false) →
      ∃ cov : Finset (MonoRect α β),
        cov.card ≤ F.size ∧
        (∀ r ∈ cov, r.A ⊆ U ∧ r.B ⊆ V ∧
          (∀ u ∈ r.A, evalIdx u r.varIdx = true) ∧
          (∀ w ∈ r.B, evalIdx w r.varIdx = false)) ∧
        U ×ˢ V ⊆ cov.biUnion (fun r => r.A ×ˢ r.B) := by
  classical
  induction F with
  | const b =>
    intro U V hU hV
    refine ⟨∅, by simp [MonFormula.size], by simp, ?_⟩
    intro ⟨u, w⟩ hMem
    rcases Finset.mem_product.mp hMem with ⟨hu, hw⟩
    have h1 := hU u hu
    have h2 := hV w hw
    cases b <;> simp [MonFormula.eval] at h1 h2
  | var x =>
    intro U V hU hV
    let r : MonoRect α β := ⟨U, V, x⟩
    refine ⟨{r}, by simp [MonFormula.size], ?_, ?_⟩
    · intro r' hr'
      rw [Finset.mem_singleton.mp hr']
      exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, hU, hV⟩
    · intro p hp
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_singleton_self r, hp⟩
  | and f g ihf ihg =>
    intro U V hU hV
    let V₁ := V.filter (fun w => f.eval (evalIdx w) = false)
    let V₂ := V.filter (fun w => g.eval (evalIdx w) = false)
    have hUf : ∀ u ∈ U, f.eval (evalIdx u) = true := fun u hu => by
      have h := hU u hu
      simp only [MonFormula.eval, Bool.and_eq_true] at h
      exact h.1
    have hUg : ∀ u ∈ U, g.eval (evalIdx u) = true := fun u hu => by
      have h := hU u hu
      simp only [MonFormula.eval, Bool.and_eq_true] at h
      exact h.2
    have hVf : ∀ w ∈ V₁, f.eval (evalIdx w) = false :=
      fun w hw => (Finset.mem_filter.mp hw).2
    have hVg : ∀ w ∈ V₂, g.eval (evalIdx w) = false :=
      fun w hw => (Finset.mem_filter.mp hw).2
    rcases ihf U V₁ hUf hVf with ⟨c₁, hs₁, hR₁, hCov₁⟩
    rcases ihg U V₂ hUg hVg with ⟨c₂, hs₂, hR₂, hCov₂⟩
    refine ⟨c₁ ∪ c₂, ?_, ?_, ?_⟩
    · calc
        (c₁ ∪ c₂).card ≤ c₁.card + c₂.card := Finset.card_union_le c₁ c₂
        _ ≤ f.size + g.size := Nat.add_le_add hs₁ hs₂
    · intro r hr
      rcases Finset.mem_union.mp hr with hr | hr
      · rcases hR₁ r hr with ⟨hA, hB, h1, h0⟩
        exact ⟨hA, le_trans hB (Finset.filter_subset _ _), h1, h0⟩
      · rcases hR₂ r hr with ⟨hA, hB, h1, h0⟩
        exact ⟨hA, le_trans hB (Finset.filter_subset _ _), h1, h0⟩
    · intro ⟨u, w⟩ hMem
      rcases Finset.mem_product.mp hMem with ⟨hu, hw⟩
      have hVfalse := hV w hw
      simp only [MonFormula.eval, Bool.and_eq_false_iff] at hVfalse
      rcases hVfalse with hw1 | hw2
      · have h1 := hCov₁ (Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hw, hw1⟩⟩)
        rcases Finset.mem_biUnion.mp h1 with ⟨r, hr, hpr⟩
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hpr⟩
      · have h2 := hCov₂ (Finset.mem_product.mpr ⟨hu, Finset.mem_filter.mpr ⟨hw, hw2⟩⟩)
        rcases Finset.mem_biUnion.mp h2 with ⟨r, hr, hpr⟩
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hpr⟩
  | or f g ihf ihg =>
    intro U V hU hV
    let U₁ := U.filter (fun u => f.eval (evalIdx u) = true)
    let U₂ := U.filter (fun u => g.eval (evalIdx u) = true)
    have hUf : ∀ u ∈ U₁, f.eval (evalIdx u) = true :=
      fun u hu => (Finset.mem_filter.mp hu).2
    have hUg : ∀ u ∈ U₂, g.eval (evalIdx u) = true :=
      fun u hu => (Finset.mem_filter.mp hu).2
    have hVf : ∀ w ∈ V, f.eval (evalIdx w) = false := fun w hw => by
      have h := hV w hw
      simp only [MonFormula.eval, Bool.or_eq_false_iff] at h
      exact h.1
    have hVg : ∀ w ∈ V, g.eval (evalIdx w) = false := fun w hw => by
      have h := hV w hw
      simp only [MonFormula.eval, Bool.or_eq_false_iff] at h
      exact h.2
    rcases ihf U₁ V hUf hVf with ⟨c₁, hs₁, hR₁, hCov₁⟩
    rcases ihg U₂ V hUg hVg with ⟨c₂, hs₂, hR₂, hCov₂⟩
    refine ⟨c₁ ∪ c₂, ?_, ?_, ?_⟩
    · calc
        (c₁ ∪ c₂).card ≤ c₁.card + c₂.card := Finset.card_union_le c₁ c₂
        _ ≤ f.size + g.size := Nat.add_le_add hs₁ hs₂
    · intro r hr
      rcases Finset.mem_union.mp hr with hr | hr
      · rcases hR₁ r hr with ⟨hA, hB, h1, h0⟩
        exact ⟨le_trans hA (Finset.filter_subset _ _), hB, h1, h0⟩
      · rcases hR₂ r hr with ⟨hA, hB, h1, h0⟩
        exact ⟨le_trans hA (Finset.filter_subset _ _), hB, h1, h0⟩
    · intro ⟨u, w⟩ hMem
      rcases Finset.mem_product.mp hMem with ⟨hu, hw⟩
      have hUtrue := hU u hu
      simp only [MonFormula.eval, Bool.or_eq_true] at hUtrue
      rcases hUtrue with hu1 | hu2
      · have h1 := hCov₁ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, hu1⟩, hw⟩)
        rcases Finset.mem_biUnion.mp h1 with ⟨r, hr, hpr⟩
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ hr, hpr⟩
      · have h2 := hCov₂ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, hu2⟩, hw⟩)
        rcases Finset.mem_biUnion.mp h2 with ⟨r, hr, hpr⟩
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ hr, hpr⟩

/-- **Rectangle-Density Lower Bound for Monotone Formulas:**
    If every monochromatic variable rectangle `(A, B)` covers at most `1/L` fraction of
    `U ×ˢ V`, then any monotone formula separating `U` and `V` has size `≥ L`. -/
theorem monFormula_size_ge_of_rectangle_density {α β : Type*} [DecidableEq α] [DecidableEq β]
    (evalIdx : β → α → Bool) (F : MonFormula α) (U V : Finset β) (L : ℕ)
    (hUVPos : 0 < U.card * V.card)
    (hU : ∀ u ∈ U, F.eval (evalIdx u) = true)
    (hV : ∀ w ∈ V, F.eval (evalIdx w) = false)
    (hDensity : ∀ (A B : Finset β) (x : α),
      A ⊆ U → B ⊆ V →
      (∀ u ∈ A, evalIdx u x = true) →
      (∀ w ∈ B, evalIdx w x = false) →
      A.card * B.card * L ≤ U.card * V.card) :
    L ≤ F.size := by
  classical
  rcases monFormula_rectangle_cover evalIdx F U V hU hV with ⟨cov, hSize, hRects, hCov⟩
  have hSum : U.card * V.card ≤ ∑ r ∈ cov, r.A.card * r.B.card := by
    calc
      U.card * V.card = (U ×ˢ V).card := (Finset.card_product U V).symm
      _ ≤ (cov.biUnion (fun r => r.A ×ˢ r.B)).card := Finset.card_le_card hCov
      _ ≤ ∑ r ∈ cov, (r.A ×ˢ r.B).card := Finset.card_biUnion_le
      _ = ∑ r ∈ cov, r.A.card * r.B.card := by
          refine Finset.sum_congr rfl (fun r _ => Finset.card_product r.A r.B)
  have hMul : U.card * V.card * L ≤ cov.card * (U.card * V.card) := by
    calc
      U.card * V.card * L ≤ (∑ r ∈ cov, r.A.card * r.B.card) * L :=
        Nat.mul_le_mul_right L hSum
      _ = ∑ r ∈ cov, r.A.card * r.B.card * L := Finset.sum_mul _ _ _
      _ ≤ ∑ _r ∈ cov, (U.card * V.card) := by
          refine Finset.sum_le_sum (fun r hr => ?_)
          rcases hRects r hr with ⟨hA, hB, h1, h0⟩
          exact hDensity r.A r.B r.varIdx hA hB h1 h0
      _ = cov.card * (U.card * V.card) := by
          simp [Finset.sum_const, smul_eq_mul]
  have hCovGe : L ≤ cov.card := by
    nlinarith
  exact le_trans hCovGe hSize

/-- **GGKS Monotone Lifting Bridge (`MonFormula`):**
    Connects our verified `lifted_tseitin_width_lower_bound` (`BSWWidthLowerBound.lean`) with
    any Garg–Göös–Kamath–Sokolov (2020) query-simulation reduction mapping a monotone cover
    of size `< L` to a narrow Resolution refutation (`p.maxWidth < wMin ≤ 2 γ n / 9`). -/
theorem ggks_expander_monotone_lifting_bridge
    {V α β : Type*} [Fintype V] [DecidableEq V] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (γ : ℝ) (hγ : 0 ≤ γ)
    (hGap : ∀ y : V → ℝ, (∑ v : V, y v) = 0 →
      (∑ p : V × V, if G.Adj p.1 p.2 then (y p.1 - y p.2) ^ 2 else 0) ≥
      2 * γ * (∑ v : V, (y v) ^ 2))
    (hn3 : 3 ≤ Fintype.card V)
    (Ax : V → CNF α) (block : Sym2 V → Finset α)
    (hDisj : ∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (block s(u₁, v₁)) (block s(u₂, v₂)))
    (hNoSmallEmpty : ∀ S : Finset V, S.card ≤ Fintype.card V / 3 → ¬ SemImplies Ax S ∅)
    (hFlip : ∀ (S : Finset V) (u : V), u ∈ S → ∀ (v : V), v ∉ S → G.Adj u v →
      ∀ (ρ : α → Bool),
      (∀ w ∈ S.erase u, (Ax w).Sat ρ) → ¬ (Ax u).Sat ρ →
      ∃ ρ' : α → Bool,
        (∀ x, x ∉ block s(u, v) → ρ' x = ρ x) ∧
        (∀ w ∈ S, (Ax w).Sat ρ'))
    {γ_var : Type*} [DecidableEq γ_var]
    (evalIdx : β → γ_var → Bool) (U V_no : Finset β) (L : ℕ)
    (hQuerySim : ∀ cov : Finset (MonoRect γ_var β),
      cov.card < L →
      U ×ˢ V_no ⊆ cov.biUnion (fun r => r.A ×ˢ r.B) →
      (∀ r ∈ cov, r.A ⊆ U ∧ r.B ⊆ V_no ∧
        (∀ u ∈ r.A, evalIdx u r.varIdx = true) ∧
        (∀ w ∈ r.B, evalIdx w r.varIdx = false)) →
      ∃ p : ResProof (Finset.univ.biUnion Ax) ∅,
        (9 : ℝ) * (p.maxWidth : ℝ) < 2 * γ * (Fintype.card V : ℝ))
    (F : MonFormula γ_var)
    (hU : ∀ u ∈ U, F.eval (evalIdx u) = true)
    (hV : ∀ w ∈ V_no, F.eval (evalIdx w) = false) :
    L ≤ F.size := by
  classical
  rcases monFormula_rectangle_cover evalIdx F U V_no hU hV with ⟨cov, hSize, hRects, hCov⟩
  by_contra hLt
  have hCovLt : cov.card < L := by omega
  rcases hQuerySim cov hCovLt hCov hRects with ⟨p, hpLt⟩
  have hpGe := lifted_tseitin_width_lower_bound G γ hγ hGap hn3 Ax block
    hDisj hNoSmallEmpty hFlip p
  linarith

/-- **True Shared-Wire Monotone Boolean DAG Circuits (`MonDAG`):**
    Models circuits with arbitrary wire fan-out sharing via a topological list of gates. -/
inductive MonGate (α : Type*) where
  | const (b : Bool) : MonGate α
  | var (x : α) : MonGate α
  | and (i j : ℕ) : MonGate α
  | or (i j : ℕ) : MonGate α

def MonDAG.evalPrefix {α : Type*} (ρ : α → Bool) : List (MonGate α) → List Bool
  | [] => []
  | g :: gs =>
    let prev := MonDAG.evalPrefix ρ gs
    let out := match g with
      | .const b => b
      | .var x => ρ x
      | .and i j => prev.getD i false && prev.getD j false
      | .or i j => prev.getD i false || prev.getD j false
    out :: prev

def MonDAG.eval {α : Type*} (C : List (MonGate α)) (ρ : α → Bool) : Bool :=
  (MonDAG.evalPrefix ρ C).headD false

theorem monDAG_monotone {α : Type*} (C : List (MonGate α)) {ρ ρ' : α → Bool}
    (hle : ∀ x, ρ x = true → ρ' x = true) :
    MonDAG.eval C ρ = true → MonDAG.eval C ρ' = true := by
  have hAll : ∀ gs : List (MonGate α),
      (MonDAG.evalPrefix ρ gs).length = (MonDAG.evalPrefix ρ' gs).length ∧
      ∀ k, (MonDAG.evalPrefix ρ gs).getD k false = true →
        (MonDAG.evalPrefix ρ' gs).getD k false = true := by
    intro gs
    induction gs with
    | nil => simp [MonDAG.evalPrefix]
    | cons g gs ih =>
      rcases ih with ⟨hlen, hget⟩
      constructor
      · simp [MonDAG.evalPrefix, hlen]
      · intro k hk
        cases k with
        | zero =>
          dsimp [MonDAG.evalPrefix] at hk ⊢
          cases g with
          | const b => exact hk
          | var x => exact hle x hk
          | and i j =>
            simp only [List.getD_cons_zero, Bool.and_eq_true] at hk ⊢
            exact ⟨hget i hk.1, hget j hk.2⟩
          | or i j =>
            simp only [List.getD_cons_zero, Bool.or_eq_true] at hk ⊢
            rcases hk with h | h
            · exact Or.inl (hget i h)
            · exact Or.inr (hget j h)
        | succ k' =>
          dsimp [MonDAG.evalPrefix] at hk ⊢
          exact hget k' hk
  have hHead : ∀ l : List Bool, l.getD 0 false = l.headD false := fun l => by cases l <;> rfl
  intro h
  dsimp [MonDAG.eval] at h ⊢
  rw [← hHead] at h ⊢
  exact (hAll C).2 0 h

/-- **Razborov–GGKS Approximation Union Bound on Shared-Wire `MonDAG`:**
    Given any semantic approximator `approx : List (MonGate α) → β → Bool` satisfying `approx [] u = false`,
    if the local gate-step approximation error between `approx (g :: gs)` and the exact gate evaluation
    over `approx (gs.drop ·)` has cardinality at most `Δ` on every suffix `(g :: gs)` of `C`,
    then the total number of inputs `u ∈ Ω` where `MonDAG.eval C (evalInput u) ≠ approx C u`
    is at most `C.length * Δ`. Thus `|Disagree| / Δ ≤ C.length` for arbitrary wire fan-out DAGs. -/
noncomputable def dagApproxStep {α β : Type*} (evalInput : β → α → Bool)
    (approx : List (MonGate α) → β → Bool) (g : MonGate α) (gs : List (MonGate α)) (u : β) : Bool :=
  match g with
  | .const b => b
  | .var x => evalInput u x
  | .and i j => approx (gs.drop i) u && approx (gs.drop j) u
  | .or i j => approx (gs.drop i) u || approx (gs.drop j) u

theorem monDAG_approximation_lower_bound {α β : Type*}
    (evalInput : β → α → Bool) (Ω : Finset β)
    (approx : List (MonGate α) → β → Bool)
    (hApproxEmpty : ∀ u ∈ Ω, approx [] u = false)
    (Δ : ℕ)
    (hLocalErr : ∀ (g : MonGate α) (gs : List (MonGate α)),
      (Ω.filter (fun u => approx (g :: gs) u != dagApproxStep evalInput approx g gs u)).card ≤ Δ) :
    ∀ C : List (MonGate α),
      (Ω.filter (fun u => MonDAG.eval C (evalInput u) != approx C u)).card ≤ C.length * Δ := by
  classical
  have hPrefix : ∀ (gs : List (MonGate α)) (k : ℕ) (u : β),
      u ∈ Ω →
      (MonDAG.evalPrefix (evalInput u) gs).getD k false != approx (gs.drop k) u →
      ∃ m < gs.length, ∃ g gs', gs.drop m = g :: gs' ∧
        approx (g :: gs') u != dagApproxStep evalInput approx g gs' u := by
    intro gs
    induction gs with
    | nil =>
      intro k u hu hNe
      simp [MonDAG.evalPrefix, List.getD, hApproxEmpty u hu] at hNe
    | cons g rest ih =>
      intro k u hu hNe
      cases k with
      | zero =>
        simp only [MonDAG.evalPrefix, List.drop_zero, List.getD_cons_zero] at hNe
        by_cases hStep : approx (g :: rest) u != dagApproxStep evalInput approx g rest u
        · exact ⟨0, by simp, g, rest, rfl, hStep⟩
        · have hApproxEq : approx (g :: rest) u = dagApproxStep evalInput approx g rest u := by
            simpa using hStep
          rw [hApproxEq] at hNe
          cases g with
          | const b => simp [dagApproxStep] at hNe
          | var x => simp [dagApproxStep] at hNe
          | and i j =>
            simp only [dagApproxStep] at hNe
            by_cases hi : (MonDAG.evalPrefix (evalInput u) rest).getD i false !=
                approx (rest.drop i) u
            · rcases ih i u hu hi with ⟨m, hm, g', gs', hDrop, hErr⟩
              exact ⟨m + 1, by simp; omega, g', gs', by simpa using hDrop, hErr⟩
            · have hiEq : (MonDAG.evalPrefix (evalInput u) rest).getD i false =
                  approx (rest.drop i) u := by simpa using hi
              have hj : (MonDAG.evalPrefix (evalInput u) rest).getD j false !=
                  approx (rest.drop j) u := by
                by_contra hjNot
                have hjEq : (MonDAG.evalPrefix (evalInput u) rest).getD j false =
                    approx (rest.drop j) u := by simpa using hjNot
                rw [hiEq, hjEq] at hNe
                simp at hNe
              rcases ih j u hu hj with ⟨m, hm, g', gs', hDrop, hErr⟩
              exact ⟨m + 1, by simp; omega, g', gs', by simpa using hDrop, hErr⟩
          | or i j =>
            simp only [dagApproxStep] at hNe
            by_cases hi : (MonDAG.evalPrefix (evalInput u) rest).getD i false !=
                approx (rest.drop i) u
            · rcases ih i u hu hi with ⟨m, hm, g', gs', hDrop, hErr⟩
              exact ⟨m + 1, by simp; omega, g', gs', by simpa using hDrop, hErr⟩
            · have hiEq : (MonDAG.evalPrefix (evalInput u) rest).getD i false =
                  approx (rest.drop i) u := by simpa using hi
              have hj : (MonDAG.evalPrefix (evalInput u) rest).getD j false !=
                  approx (rest.drop j) u := by
                by_contra hjNot
                have hjEq : (MonDAG.evalPrefix (evalInput u) rest).getD j false =
                    approx (rest.drop j) u := by simpa using hjNot
                rw [hiEq, hjEq] at hNe
                simp at hNe
              rcases ih j u hu hj with ⟨m, hm, g', gs', hDrop, hErr⟩
              exact ⟨m + 1, by simp; omega, g', gs', by simpa using hDrop, hErr⟩
      | succ k' =>
        simp only [MonDAG.evalPrefix, List.getD_cons_succ, List.drop_succ_cons] at hNe
        rcases ih k' u hu hNe with ⟨m, hm, g', gs', hDrop, hErr⟩
        exact ⟨m + 1, by simp; omega, g', gs', by simpa using hDrop, hErr⟩
  intro C
  let errAt : ℕ → Finset β := fun m =>
    match C.drop m with
    | [] => ∅
    | g :: gs' => Ω.filter (fun u => approx (g :: gs') u != dagApproxStep evalInput approx g gs' u)
  have hSub :
      Ω.filter (fun u => MonDAG.eval C (evalInput u) != approx C u) ⊆
        (Finset.range C.length).biUnion errAt := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huΩ, hDis⟩
    have hHead : ∀ l : List Bool, l.getD 0 false = l.headD false := fun l => by cases l <;> rfl
    have hGet0 : (MonDAG.evalPrefix (evalInput u) C).getD 0 false != approx (C.drop 0) u := by
      rw [hHead, List.drop_zero]
      exact hDis
    rcases hPrefix C 0 u huΩ hGet0 with ⟨m, hm, g', gs', hDrop, hErr⟩
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, ?_⟩
    dsimp [errAt]
    rw [hDrop]
    exact Finset.mem_filter.mpr ⟨huΩ, hErr⟩
  calc
    (Ω.filter (fun u => MonDAG.eval C (evalInput u) != approx C u)).card
        ≤ ((Finset.range C.length).biUnion errAt).card := Finset.card_le_card hSub
    _ ≤ ∑ m ∈ Finset.range C.length, (errAt m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ Finset.range C.length, Δ := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        dsimp [errAt]
        cases C.drop m with
        | nil => simp
        | cons g gs' => exact hLocalErr g gs'
    _ = C.length * Δ := by simp [Finset.sum_const, smul_eq_mul]

end MonotoneCircuits

end PVsNpLab
