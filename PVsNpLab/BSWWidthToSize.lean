import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import PVsNpLab.BSWWidthLowerBound

/-!
# Ben-Sasson–Wigderson (2001) Width-to-Size Exponential Engine (Theorem 3.5)

Literature: Ben-Sasson & Wigderson, *Short Proofs Are Narrow—Resolution Made Simple*,
ECCC TR99-022 / JACM 48(2) 2001 (Theorem 3.5, Lemma 3.2).

Formalizes the complete BSW Width-to-Size Exponential Lower Bound (zero `sorry`):
1. `bsw_pigeonhole_fat_literal`: Double-counting over `N` variables (`2 * N` literals)
   yields a literal hitting at least `(d + 1) * |fat| / (2 * N)` wide clauses.
2. `cnfRestrict`, `ResProof.restrict`, `ResProof.weakenByLit`, `bsw_combine_restrictions`:
   Restriction combination (BSW Lemma 3.2).
3. `bsw_width_reduction_of_small_fat` & `bsw_exponential_size_lower_bound`:
   Complete inductive BSW Theorem 3.5 proving `p.clauses.card ≥ exp((w_min - w_0)^2 / (16 * N))`,
   plus `lifted_tseitin_exponential_size_lower_bound` over spectral expanders.
-/

namespace PVsNpLab

section BSWPigeonhole

/-- Double counting on `Finset`: if `0 < fat.card`, `0 < vars.card`, every clause `C ∈ fat`
    has width `> d` and variables in `vars`, then some literal `l` (`l.1 ∈ vars`)
    hits `2 * vars.card * (fat.filter (fun C => l ∈ C)).card ≥ (d + 1) * fat.card`. -/
theorem bsw_pigeonhole_fat_literal {α : Type*} [DecidableEq α]
    (vars : Finset α) (hVars : 0 < vars.card)
    (fat : Finset (Clause α)) (hFat : 0 < fat.card) (d : ℕ)
    (hWide : ∀ C ∈ fat, d < C.card)
    (hSub : ∀ C ∈ fat, ∀ l ∈ C, l.1 ∈ vars) :
    ∃ l : Lit α, l.1 ∈ vars ∧
      (d + 1) * fat.card ≤ 2 * vars.card * (fat.filter (fun C => l ∈ C)).card := by
  classical
  let bools : Finset Bool := {false, true}
  let allLits : Finset (Lit α) := vars ×ˢ bools
  have hBoolsCard : bools.card = 2 := by decide
  have hAllCard : allLits.card = 2 * vars.card := by
    simp [allLits, Finset.card_product, hBoolsCard, mul_comm]
  have hAllPos : 0 < allLits.card := by omega
  have hC_sub : ∀ C ∈ fat, C ⊆ allLits := by
    intro C hC l hl
    simp only [allLits, Finset.mem_product, bools, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hSub C hC l hl, by cases l.2 <;> simp⟩
  have hLower : (d + 1) * fat.card ≤ ∑ C ∈ fat, C.card := by
    calc
      (d + 1) * fat.card = ∑ _C ∈ fat, (d + 1) := by
        simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ C ∈ fat, C.card := Finset.sum_le_sum (fun C hC => hWide C hC)
  have hDouble :
      (∑ C ∈ fat, C.card) = ∑ l ∈ allLits, (fat.filter (fun C => l ∈ C)).card := by
    have h1 : ∀ C ∈ fat, C.card = ∑ l ∈ allLits, (if l ∈ C then 1 else 0) := by
      intro C hC
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext l
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨hC_sub C hC h, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  by_contra hNone
  push_neg at hNone
  have hStrict :
      (∑ l ∈ allLits, (fat.filter (fun C => l ∈ C)).card * allLits.card) <
      ∑ _l ∈ allLits, (d + 1) * fat.card := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hAllPos) ?_
    intro l hl
    have hl_var : l.1 ∈ vars := (Finset.mem_product.mp hl).1
    have hlt := hNone l hl_var
    rw [← hAllCard, mul_comm] at hlt
    exact hlt
  rw [← Finset.sum_mul, ← hDouble, Finset.sum_const, nsmul_eq_mul] at hStrict
  have hContra : (∑ C ∈ fat, C.card) * allLits.card < allLits.card * ((d + 1) * fat.card) :=
    hStrict
  rw [mul_comm allLits.card] at hContra
  have hCancel : ∑ C ∈ fat, C.card < (d + 1) * fat.card :=
    Nat.lt_of_mul_lt_mul_right hContra
  omega

end BSWPigeonhole

section BSWRestriction

variable {α : Type*} [DecidableEq α]

/-- Negation of a literal. -/
def litNeg (l : Lit α) : Lit α := (l.1, !l.2)

/-- Restrict a CNF `F` by setting literal `l := true`:
    drop clauses containing `l`, and erase `litNeg l` from remaining clauses. -/
def cnfRestrict (F : CNF α) (l : Lit α) : CNF α :=
  (F.filter (fun C => l ∉ C)).image (fun C => C.erase (litNeg l))

/-- Maximum clause width in a CNF formula `F`. -/
def cnfMaxWidth (F : CNF α) : ℕ :=
  F.sup Finset.card

theorem mem_cnfRestrict {F : CNF α} {l : Lit α} {C' : Clause α} :
    C' ∈ cnfRestrict F l ↔ ∃ C ∈ F, l ∉ C ∧ C.erase (litNeg l) = C' := by
  simp [cnfRestrict, and_assoc]

private lemma litNeg_litNeg (l : Lit α) : litNeg (litNeg l) = l := by
  cases l with | mk v b => cases b <;> rfl

private lemma litNeg_ne_self (l : Lit α) : litNeg l ≠ l := by
  cases l with | mk v b => cases b <;> simp [litNeg]

/-- Cast a `ResProof` across equal clauses without altering proof structure or size. -/
def ResProof.cast {F : CNF α} {C₁ C₂ : Clause α} (h : C₁ = C₂)
    (p : ResProof F C₁) : ResProof F C₂ :=
  h ▸ p

/-- Set of all distinct clauses occurring in a Resolution derivation (DAG proof size = `clauses.card`). -/
def ResProof.clauses {F : CNF α} : {C : Clause α} → ResProof F C → Finset (Clause α)
  | C, .ax _ _ => {C}
  | _, .weaken _ C₂ _ p => insert C₂ p.clauses
  | _, .resolve v C₁ C₂ p₁ p₂ =>
    insert ((C₁.erase (v, true)) ∪ (C₂.erase (v, false))) (p₁.clauses ∪ p₂.clauses)

@[simp] theorem ResProof.clauses_cast {F : CNF α} {C₁ C₂ : Clause α} (h : C₁ = C₂)
    (p : ResProof F C₁) : (p.cast h).clauses = p.clauses := by
  subst h; rfl

@[simp] theorem ResProof.maxWidth_cast {F : CNF α} {C₁ C₂ : Clause α} (h : C₁ = C₂)
    (p : ResProof F C₁) : (p.cast h).maxWidth = p.maxWidth := by
  subst h; rfl

theorem ResProof.root_mem_clauses {F : CNF α} :
    ∀ {C : Clause α} (p : ResProof F C), C ∈ p.clauses
  | C, .ax _ _ => Finset.mem_singleton_self C
  | _, .weaken _ C₂ _ _ => Finset.mem_insert_self C₂ _
  | _, .resolve v C₁ C₂ _ _ => Finset.mem_insert_self _ _

theorem ResProof.maxWidth_le_of_all_le {F : CNF α} (d : ℕ) :
    ∀ {C : Clause α} (p : ResProof F C), (∀ D ∈ p.clauses, D.card ≤ d) → p.maxWidth ≤ d
  | C, .ax _ hC, hAll => by
    dsimp [ResProof.maxWidth]
    exact hAll C (Finset.mem_singleton_self C)
  | _, .weaken C₁ C₂ hsub p, hAll => by
    dsimp [ResProof.maxWidth]
    have hC2 : C₂.card ≤ d := hAll C₂ (Finset.mem_insert_self C₂ _)
    have hp : p.maxWidth ≤ d :=
      ResProof.maxWidth_le_of_all_le d p (fun D hD => hAll D (Finset.mem_insert_of_mem hD))
    exact max_le hC2 hp
  | _, .resolve v C₁ C₂ p₁ p₂, hAll => by
    dsimp [ResProof.maxWidth]
    have hC3 : ((C₁.erase (v, true)) ∪ (C₂.erase (v, false))).card ≤ d :=
      hAll _ (Finset.mem_insert_self _ _)
    have hp1 : p₁.maxWidth ≤ d :=
      ResProof.maxWidth_le_of_all_le d p₁
        (fun D hD => hAll D (Finset.mem_insert_of_mem (Finset.mem_union_left _ hD)))
    have hp2 : p₂.maxWidth ≤ d :=
      ResProof.maxWidth_le_of_all_le d p₂
        (fun D hD => hAll D (Finset.mem_insert_of_mem (Finset.mem_union_right _ hD)))
    exact max_le hC3 (max_le hp1 hp2)

/-- Restricting a Resolution proof `ResProof F C` by setting `l := true` gives either
    `l ∈ C` or a `ResProof (cnfRestrict F l) (C.erase (litNeg l))`. -/
def ResProof.restrict {F : CNF α} (l : Lit α) :
    {C : Clause α} → ResProof F C →
      Sum (PLift (l ∈ C)) (ResProof (cnfRestrict F l) (C.erase (litNeg l)))
  | C, .ax _ hC =>
    if h : l ∈ C then Sum.inl ⟨h⟩
    else Sum.inr (.ax (C.erase (litNeg l)) (mem_cnfRestrict.mpr ⟨C, hC, h, rfl⟩))
  | _, .weaken C₁ C₂ hsub p =>
    match ResProof.restrict l p with
    | Sum.inl ⟨hl₁⟩ => Sum.inl ⟨hsub hl₁⟩
    | Sum.inr p' =>
      if h₂ : l ∈ C₂ then Sum.inl ⟨h₂⟩
      else Sum.inr (.weaken _ _ (Finset.erase_subset_erase (litNeg l) hsub) p')
  | _, .resolve v C₁ C₂ p₁ p₂ =>
    let C₃ := (C₁.erase (v, true)) ∪ (C₂.erase (v, false))
    if h₃ : l ∈ C₃ then Sum.inl ⟨h₃⟩
    else
      match ResProof.restrict l p₁, ResProof.restrict l p₂ with
      | Sum.inl ⟨hl₁⟩, Sum.inl ⟨hl₂⟩ =>
        False.elim (by
          apply h₃
          by_cases hlt : l = (v, true)
          · subst hlt
            refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl₂⟩)
            simp
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlt, hl₁⟩))
      | Sum.inl ⟨hl₁⟩, Sum.inr p₂' =>
        have hlt : l = (v, true) := by
          by_contra hne
          exact h₃ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl₁⟩))
        have hsub : C₂.erase (litNeg l) ⊆ C₃.erase (litNeg l) := by
          rw [hlt]
          intro x hx
          simp only [litNeg, Bool.not_true] at hx ⊢
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_union_right _ hx⟩
        Sum.inr (.weaken _ _ hsub p₂')
      | Sum.inr p₁', Sum.inl ⟨hl₂⟩ =>
        have hlf : l = (v, false) := by
          by_contra hne
          exact h₃ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl₂⟩))
        have hsub : C₁.erase (litNeg l) ⊆ C₃.erase (litNeg l) := by
          rw [hlf]
          intro x hx
          simp only [litNeg, Bool.not_false] at hx ⊢
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_union_left _ hx⟩
        Sum.inr (.weaken _ _ hsub p₁')
      | Sum.inr p₁', Sum.inr p₂' =>
        have heq :
            ((C₁.erase (litNeg l)).erase (v, true)) ∪
              ((C₂.erase (litNeg l)).erase (v, false)) =
            C₃.erase (litNeg l) := by
          ext x
          simp only [C₃, Finset.mem_union, Finset.mem_erase]
          tauto
        Sum.inr ((ResProof.resolve v _ _ p₁' p₂').cast heq)

/-- Lift a proof from `cnfRestrict F l` to `F` by inserting `litNeg l` into every derived clause.
    Proves `ResProof F {litNeg l}` whenever `ResProof (cnfRestrict F l) ∅`, with `maxWidth ≤ p.maxWidth + 1`. -/
noncomputable def ResProof.weakenByLit {F : CNF α} (l : Lit α) :
    {C : Clause α} → ResProof (cnfRestrict F l) C → ResProof F (insert (litNeg l) C)
  | C', .ax _ hC' => by
    have hMem := mem_cnfRestrict.mp hC'
    let C := Classical.choose hMem
    have hSpec := Classical.choose_spec hMem
    have hSub : C ⊆ insert (litNeg l) C' := by
      intro x hx
      rw [← hSpec.2.2]
      simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases hxl : x = litNeg l
      · exact Or.inl hxl
      · exact Or.inr ⟨hxl, hx⟩
    exact .weaken C (insert (litNeg l) C') hSub (.ax C hSpec.1)
  | _, .weaken C₁ C₂ hsub p =>
    .weaken (insert (litNeg l) C₁) (insert (litNeg l) C₂)
      (Finset.insert_subset_insert (litNeg l) hsub) (ResProof.weakenByLit l p)
  | _, .resolve v C₁ C₂ p₁ p₂ =>
    let D₁ := insert (litNeg l) C₁
    let D₂ := insert (litNeg l) C₂
    have hSub :
        (D₁.erase (v, true)) ∪ (D₂.erase (v, false)) ⊆
        insert (litNeg l) ((C₁.erase (v, true)) ∪ (C₂.erase (v, false))) := by
      intro x hx
      simp only [D₁, D₂, Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
      rcases hx with ⟨hxt, rfl | hx1⟩ | ⟨hxf, rfl | hx2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hxt, hx1⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hxf, hx2⟩)
    .weaken _ _ hSub (.resolve v D₁ D₂ (ResProof.weakenByLit l p₁) (ResProof.weakenByLit l p₂))

theorem ResProof.weakenByLit_maxWidth {F : CNF α} (l : Lit α) :
    ∀ {C : Clause α} (p : ResProof (cnfRestrict F l) C),
      (ResProof.weakenByLit l p).maxWidth ≤ max (p.maxWidth + 1) (cnfMaxWidth F) := by
  intro C p
  induction p with
  | ax C' hC' =>
    dsimp [ResProof.weakenByLit, ResProof.maxWidth]
    have h1 : (insert (litNeg l) C').card ≤ C'.card + 1 := Finset.card_insert_le _ _
    have hC_le : (Classical.choose (mem_cnfRestrict.mp hC')).card ≤ cnfMaxWidth F := by
      unfold cnfMaxWidth
      exact Finset.le_sup (f := Finset.card) (Classical.choose_spec (mem_cnfRestrict.mp hC')).1
    exact max_le (le_trans h1 (le_max_left _ _)) (le_trans hC_le (le_max_right _ _))
  | weaken C₁ C₂ hsub p ih =>
    dsimp [ResProof.weakenByLit, ResProof.maxWidth]
    have h2 : (insert (litNeg l) C₂).card ≤ C₂.card + 1 := Finset.card_insert_le _ _
    omega
  | resolve v C₁ C₂ p₁ p₂ ih₁ ih₂ =>
    dsimp [ResProof.weakenByLit, ResProof.maxWidth]
    have hC3 : (insert (litNeg l) (C₁.erase (v, true) ∪ C₂.erase (v, false))).card ≤
        (C₁.erase (v, true) ∪ C₂.erase (v, false)).card + 1 := Finset.card_insert_le _ _
    have hD1 : (insert (litNeg l) C₁).card ≤ C₁.card + 1 := Finset.card_insert_le _ _
    have hD2 : (insert (litNeg l) C₂).card ≤ C₂.card + 1 := Finset.card_insert_le _ _
    have hSubCard :
        ((insert (litNeg l) C₁).erase (v, true) ∪ (insert (litNeg l) C₂).erase (v, false)).card ≤
        (insert (litNeg l) (C₁.erase (v, true) ∪ C₂.erase (v, false))).card := by
      refine Finset.card_le_card ?_
      intro x hx
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert] at hx ⊢
      rcases hx with ⟨hxt, rfl | hx1⟩ | ⟨hxf, rfl | hx2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hxt, hx1⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hxf, hx2⟩)
    have hp1 : C₁.card ≤ p₁.maxWidth := p₁.root_width_le_maxWidth
    have hp2 : C₂.card ≤ p₂.maxWidth := p₂.root_width_le_maxWidth
    omega

private def resolveUnitLit {F : CNF α} :
    (l : Lit α) → (C C' : Clause α) →
    ResProof F {litNeg l} → ResProof F C → C.erase l = C' → ResProof F C'
  | (v, false), C, C', u, pC, hErase =>
    have hSub : (({(v, true)} : Clause α).erase (v, true)) ∪ (C.erase (v, false)) ⊆ C' := by
      rw [← hErase]; simp
    .weaken _ C' hSub (.resolve v {(v, true)} C u pC)
  | (v, true), C, C', u, pC, hErase =>
    have hSub : (C.erase (v, true)) ∪ (({(v, false)} : Clause α).erase (v, false)) ⊆ C' := by
      rw [← hErase]; simp
    .weaken _ C' hSub (.resolve v C {(v, false)} pC u)

private theorem resolveUnitLit_maxWidth {F : CNF α} :
    ∀ (l : Lit α) (C C' : Clause α)
      (u : ResProof F {litNeg l}) (pC : ResProof F C) (hErase : C.erase l = C'),
      (resolveUnitLit l C C' u pC hErase).maxWidth ≤
        max (max C'.card u.maxWidth) pC.maxWidth
  | (v, false), C, C', u, pC, hErase => by
    dsimp [resolveUnitLit, ResProof.maxWidth]
    have hRes : (({(v, true)} : Clause α).erase (v, true) ∪ C.erase (v, false)).card ≤ C'.card := by
      rw [← hErase]; simp
    exact max_le (le_max_of_le_left (le_max_left _ _))
      (max_le (le_trans hRes (le_max_of_le_left (le_max_left _ _)))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  | (v, true), C, C', u, pC, hErase => by
    dsimp [resolveUnitLit, ResProof.maxWidth]
    have hRes : (C.erase (v, true) ∪ ({(v, false)} : Clause α).erase (v, false)).card ≤ C'.card := by
      rw [← hErase]; simp
    exact max_le (le_max_of_le_left (le_max_left _ _))
      (max_le (le_trans hRes (le_max_of_le_left (le_max_left _ _)))
        (max_le (le_max_right _ _) (le_max_of_le_left (le_max_right _ _))))

/-- Replay a proof `p₀ : ResProof (cnfRestrict F (litNeg l)) C` inside `F` using a unit
    derivation `u : ResProof F {litNeg l}` (BSW Lemma 3.2). -/
noncomputable def ResProof.replayWithUnit {F : CNF α} (l : Lit α) (u : ResProof F {litNeg l}) :
    {C : Clause α} → ResProof (cnfRestrict F (litNeg l)) C → ResProof F C
  | C', .ax _ hC' =>
    let hMem := mem_cnfRestrict.mp hC'
    let C := Classical.choose hMem
    let hSpec := Classical.choose_spec hMem
    let hErase : C.erase l = C' := by simpa [C, litNeg_litNeg] using hSpec.2.2
    resolveUnitLit l C C' u (.ax C hSpec.1) hErase
  | _, .weaken C₁ C₂ hsub p =>
    .weaken C₁ C₂ hsub (ResProof.replayWithUnit l u p)
  | _, .resolve v C₁ C₂ p₁ p₂ =>
    .resolve v C₁ C₂ (ResProof.replayWithUnit l u p₁) (ResProof.replayWithUnit l u p₂)

theorem ResProof.replayWithUnit_maxWidth {F : CNF α} (l : Lit α)
    (u : ResProof F {litNeg l}) :
    ∀ {C : Clause α} (p : ResProof (cnfRestrict F (litNeg l)) C),
      (ResProof.replayWithUnit l u p).maxWidth ≤
      max (max p.maxWidth u.maxWidth) (cnfMaxWidth F) := by
  intro C p
  induction p with
  | ax C' hC' =>
    dsimp [ResProof.replayWithUnit]
    have hC_le : (Classical.choose (mem_cnfRestrict.mp hC')).card ≤ cnfMaxWidth F := by
      unfold cnfMaxWidth
      exact Finset.le_sup (f := Finset.card) (Classical.choose_spec (mem_cnfRestrict.mp hC')).1
    have hRes := resolveUnitLit_maxWidth l (Classical.choose (mem_cnfRestrict.mp hC')) C' u
      (.ax (Classical.choose (mem_cnfRestrict.mp hC'))
        (Classical.choose_spec (mem_cnfRestrict.mp hC')).1)
      (by simpa [litNeg_litNeg] using (Classical.choose_spec (mem_cnfRestrict.mp hC')).2.2)
    dsimp [ResProof.maxWidth] at hRes ⊢
    omega
  | weaken C₁ C₂ hsub p ih =>
    dsimp [ResProof.replayWithUnit, ResProof.maxWidth]
    have hC2 : C₂.card ≤ (ResProof.weaken C₁ C₂ hsub p).maxWidth := by
      simp [ResProof.maxWidth]
    omega
  | resolve v C₁ C₂ p₁ p₂ ih₁ ih₂ =>
    dsimp [ResProof.replayWithUnit, ResProof.maxWidth]
    have hC3 : (C₁.erase (v, true) ∪ C₂.erase (v, false)).card ≤
        (ResProof.resolve v C₁ C₂ p₁ p₂).maxWidth := by
      simp [ResProof.maxWidth]
    omega

/-- **BSW Lemma 3.2 (Restriction Combination):**
    Combining `p₁ : ResProof (cnfRestrict F l) ∅` (width `w₁`) and
    `p₀ : ResProof (cnfRestrict F (litNeg l)) ∅` (width `w₀`) gives
    `ResProof F ∅` of width `≤ max (max (p₁.maxWidth + 1) p₀.maxWidth) (cnfMaxWidth F)`. -/
theorem bsw_combine_restrictions {F : CNF α} (l : Lit α)
    (p₁ : ResProof (cnfRestrict F l) ∅)
    (p₀ : ResProof (cnfRestrict F (litNeg l)) ∅) :
    ∃ p : ResProof F ∅,
      p.maxWidth ≤ max (max (p₁.maxWidth + 1) p₀.maxWidth) (cnfMaxWidth F) := by
  let u : ResProof F {litNeg l} := ResProof.weakenByLit l p₁
  have hu : u.maxWidth ≤ max (p₁.maxWidth + 1) (cnfMaxWidth F) :=
    ResProof.weakenByLit_maxWidth l p₁
  refine ⟨ResProof.replayWithUnit l u p₀, ?_⟩
  have hrep := ResProof.replayWithUnit_maxWidth l u p₀
  omega

end BSWRestriction

section BSWExponentialSize

variable {α : Type*} [DecidableEq α]

theorem ResProof.restrict_mem_clauses {F : CNF α} (l : Lit α) :
    ∀ {C : Clause α} (p : ResProof F C) (p' : ResProof (cnfRestrict F l) (C.erase (litNeg l))),
      ResProof.restrict l p = Sum.inr p' →
      ∀ D' ∈ p'.clauses, ∃ D ∈ p.clauses, l ∉ D ∧ D.erase (litNeg l) = D'
  | C, .ax _ hC, p', hEq => by
    dsimp [ResProof.restrict] at hEq
    split_ifs at hEq with hl
    cases hEq
    intro D' hD'
    simp only [ResProof.clauses, Finset.mem_singleton] at hD'
    exact ⟨C, Finset.mem_singleton_self C, hl, hD'.symm⟩
  | _, .weaken C₁ C₂ hsub p, p', hEq => by
    dsimp [ResProof.restrict] at hEq
    rcases hRes : ResProof.restrict l p with ⟨hl₁⟩ | p₀' <;> rw [hRes] at hEq
    · cases hEq
    · split_ifs at hEq with h₂
      cases hEq
      intro D' hD'
      simp only [ResProof.clauses, Finset.mem_insert] at hD'
      rcases hD' with rfl | hD'₀
      · exact ⟨C₂, Finset.mem_insert_self C₂ _, h₂, rfl⟩
      · rcases ResProof.restrict_mem_clauses l p p₀' hRes D' hD'₀ with ⟨D, hDp, hlD, hEr⟩
        exact ⟨D, Finset.mem_insert_of_mem hDp, hlD, hEr⟩
  | _, .resolve v C₁ C₂ p₁ p₂, p', hEq => by
    dsimp [ResProof.restrict] at hEq
    split_ifs at hEq with h₃
    rcases hR1 : ResProof.restrict l p₁ with ⟨hl₁⟩ | p₁' <;>
      rcases hR2 : ResProof.restrict l p₂ with ⟨hl₂⟩ | p₂' <;>
      rw [hR1, hR2] at hEq
    · exfalso
      apply h₃
      by_cases hlt : l = (v, true)
      · subst hlt
        refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl₂.down⟩)
        simp
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlt, hl₁.down⟩)
    · cases hEq
      intro D' hD'
      simp only [ResProof.clauses, Finset.mem_insert] at hD'
      rcases hD' with rfl | hD'₂
      · exact ⟨_, Finset.mem_insert_self _ _, h₃, rfl⟩
      · rcases ResProof.restrict_mem_clauses l p₂ p₂' hR2 D' hD'₂ with ⟨D, hDp, hlD, hEr⟩
        exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_right _ hDp), hlD, hEr⟩
    · cases hEq
      intro D' hD'
      simp only [ResProof.clauses, Finset.mem_insert] at hD'
      rcases hD' with rfl | hD'₁
      · exact ⟨_, Finset.mem_insert_self _ _, h₃, rfl⟩
      · rcases ResProof.restrict_mem_clauses l p₁ p₁' hR1 D' hD'₁ with ⟨D, hDp, hlD, hEr⟩
        exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_left _ hDp), hlD, hEr⟩
    · cases hEq
      intro D' hD'
      rw [ResProof.clauses_cast] at hD'
      simp only [ResProof.clauses, Finset.mem_insert, Finset.mem_union] at hD'
      rcases hD' with hRoot | h1 | h2
      · refine ⟨_, Finset.mem_insert_self _ _, h₃, ?_⟩
        rw [hRoot]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase]
        tauto
      · rcases ResProof.restrict_mem_clauses l p₁ p₁' hR1 D' h1 with ⟨D, hDp, hlD, hEr⟩
        exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_left _ hDp), hlD, hEr⟩
      · rcases ResProof.restrict_mem_clauses l p₂ p₂' hR2 D' h2 with ⟨D, hDp, hlD, hEr⟩
        exact ⟨D, Finset.mem_insert_of_mem (Finset.mem_union_right _ hDp), hlD, hEr⟩

theorem ResProof.restrict_wide_card_le {F : CNF α} (l : Lit α) (d : ℕ)
    {C : Clause α} (p : ResProof F C) (p' : ResProof (cnfRestrict F l) (C.erase (litNeg l)))
    (hEq : ResProof.restrict l p = Sum.inr p') :
    (p'.clauses.filter (fun D => d < D.card)).card ≤
      ((p.clauses.filter (fun D => d < D.card)).filter (fun D => l ∉ D)).card := by
  classical
  have hSub :
      p'.clauses.filter (fun D => d < D.card) ⊆
        ((p.clauses.filter (fun D => d < D.card)).filter (fun D => l ∉ D)).image
          (fun D => D.erase (litNeg l)) := by
    intro D' hD'
    simp only [Finset.mem_filter, Finset.mem_image] at hD' ⊢
    rcases ResProof.restrict_mem_clauses l p p' hEq D' hD'.1 with ⟨D, hDp, hlD, rfl⟩
    have hCard : d < D.card := lt_of_lt_of_le hD'.2 Finset.card_erase_le
    exact ⟨D, ⟨⟨hDp, hCard⟩, hlD⟩, rfl⟩
  exact le_trans (Finset.card_le_card hSub) Finset.card_image_le

theorem ResProof.restrict_vars {F : CNF α} (l : Lit α) (vars : Finset α)
    {C : Clause α} (p : ResProof F C) (p' : ResProof (cnfRestrict F l) (C.erase (litNeg l)))
    (hEq : ResProof.restrict l p = Sum.inr p')
    (hVars : ∀ D ∈ p.clauses, ∀ x ∈ D, x.1 ∈ vars) :
    ∀ D' ∈ p'.clauses, ∀ x ∈ D', x.1 ∈ vars.erase l.1 := by
  intro D' hD' x hx
  rcases ResProof.restrict_mem_clauses l p p' hEq D' hD' with ⟨D, hDp, hlD, rfl⟩
  have hxe := Finset.mem_erase.mp hx
  have hxVar : x.1 ∈ vars := hVars D hDp x hxe.2
  have hxNeVar : x.1 ≠ l.1 := by
    intro heq
    rcases x with ⟨xv, xb⟩
    rcases l with ⟨lv, lb⟩
    dsimp at heq
    subst heq
    cases lb <;> cases xb
    · exact hlD hxe.2
    · exact hxe.1 (by simp [litNeg])
    · exact hxe.1 (by simp [litNeg])
    · exact hlD hxe.2
  exact Finset.mem_erase.mpr ⟨hxNeVar, hxVar⟩

theorem cnfMaxWidth_restrict_le {F : CNF α} (l : Lit α) :
    cnfMaxWidth (cnfRestrict F l) ≤ cnfMaxWidth F := by
  unfold cnfMaxWidth
  refine Finset.sup_le (fun C' hC' => ?_)
  rcases mem_cnfRestrict.mp hC' with ⟨C, hCF, _, rfl⟩
  exact le_trans Finset.card_erase_le (Finset.le_sup (f := Finset.card) hCF)

private theorem clause_card_le_two_mul_vars {vars : Finset α} {D : Clause α}
    (hVars : ∀ x ∈ D, x.1 ∈ vars) : D.card ≤ 2 * vars.card := by
  let bools : Finset Bool := {false, true}
  have hB : bools.card = 2 := by decide
  have hSub : D ⊆ vars ×ˢ bools := by
    intro x hx
    exact Finset.mem_product.mpr ⟨hVars x hx, by cases x.2 <;> simp [bools]⟩
  calc
    D.card ≤ (vars ×ˢ bools).card := Finset.card_le_card hSub
    _ = 2 * vars.card := by simp [Finset.card_product, hB, mul_comm]

/-- Helper extracting `Sum.inr` from `ResProof.restrict l p` whenever root is `∅`. -/
private def restrictEmpty {F : CNF α} (l : Lit α) (p : ResProof F ∅) :
    { p' : ResProof (cnfRestrict F l) ((∅ : Clause α).erase (litNeg l)) //
      ResProof.restrict l p = Sum.inr p' } :=
  let res := ResProof.restrict l p
  have hRes : ∀ r, ResProof.restrict l p = r →
      { p' : ResProof (cnfRestrict F l) ((∅ : Clause α).erase (litNeg l)) //
        ResProof.restrict l p = Sum.inr p' } := by
    intro r hr
    cases r with
    | inl h => exact False.elim (Finset.notMem_empty l h.down)
    | inr p' => exact ⟨p', hr⟩
  hRes res rfl

/-- **BSW Inductive Width-Reduction Lemma (Ben-Sasson–Wigderson 2001, Theorem 3.5):**
    If `p : ResProof F ∅` uses variables in `vars` (`cnfMaxWidth F ≤ d`) and
    `(1 - (d + 1)/(2 * |vars|))^a * |fat(p, d)| < 1`, then `∃ q : ResProof F ∅` with
    `q.maxWidth ≤ d + a`. -/
theorem bsw_width_reduction_of_small_fat :
    ∀ (n : ℕ) (vars : Finset α) (F : CNF α) (d a : ℕ) (p : ResProof F ∅),
      vars.card = n →
      cnfMaxWidth F ≤ d →
      (∀ D ∈ p.clauses, ∀ x ∈ D, x.1 ∈ vars) →
      ((1 : ℝ) - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a *
        ((p.clauses.filter (fun D => d < D.card)).card : ℝ) < 1 →
      ∃ q : ResProof F ∅, q.maxWidth ≤ d + a := by
  intro n
  induction n with
  | zero =>
    intro vars F d a p hn hMaxW hVars _
    have hAll : ∀ D ∈ p.clauses, D.card ≤ d + a := by
      intro D hD
      have hc := clause_card_le_two_mul_vars (hVars D hD)
      omega
    exact ⟨p, ResProof.maxWidth_le_of_all_le (d + a) p hAll⟩
  | succ m ih =>
    intro vars F d a p hn hMaxW hVars hBound
    let fat := p.clauses.filter (fun D => d < D.card)
    by_cases hFat0 : fat.card = 0
    · have hEmpty : fat = ∅ := Finset.card_eq_zero.mp hFat0
      have hAll : ∀ D ∈ p.clauses, D.card ≤ d + a := by
        intro D hD
        have hNotFat : ¬ d < D.card := by
          intro hlt
          have hmem : D ∈ fat := Finset.mem_filter.mpr ⟨hD, hlt⟩
          rw [hEmpty] at hmem
          exact Finset.notMem_empty D hmem
        omega
      exact ⟨p, ResProof.maxWidth_le_of_all_le (d + a) p hAll⟩
    · have hFatPos : 0 < fat.card := Nat.pos_of_ne_zero hFat0
      have hVarsPos : 0 < vars.card := by omega
      have hWide : ∀ D ∈ fat, d < D.card := fun D hD => (Finset.mem_filter.mp hD).2
      have hSubVars : ∀ D ∈ fat, ∀ x ∈ D, x.1 ∈ vars :=
        fun D hD => hVars D (Finset.mem_filter.mp hD).1
      -- Every `D ∈ fat` satisfies `d < D.card ≤ 2 * vars.card`, so `d + 1 ≤ 2 * vars.card`.
      have hd_le_2N : d + 1 ≤ 2 * vars.card := by
        obtain ⟨D₀, hD₀⟩ := Finset.card_pos.mp hFatPos
        have h1 := hWide D₀ hD₀
        have h2 := clause_card_le_two_mul_vars (hSubVars D₀ hD₀)
        omega
      by_cases ha0 : a = 0
      · subst ha0
        simp only [pow_zero, one_mul] at hBound
        have hlt1 : fat.card < 1 := by exact_mod_cast hBound
        omega
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        by_cases hdEq : d + 1 = 2 * vars.card
        · have hAll : ∀ D ∈ p.clauses, D.card ≤ d + a := by
            intro D hD
            have hc := clause_card_le_two_mul_vars (hVars D hD)
            omega
          exact ⟨p, ResProof.maxWidth_le_of_all_le (d + a) p hAll⟩
        · have hdLt : d + 1 < 2 * vars.card := by omega
          have hNpos : (0 : ℝ) < (vars.card : ℝ) := by exact_mod_cast hVarsPos
          have hDeltaPos : (0 : ℝ) < 1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ)) := by
            have hdLtR : (d : ℝ) + 1 < 2 * (vars.card : ℝ) := by exact_mod_cast hdLt
            rw [sub_pos, div_lt_one (by linarith)]
            exact hdLtR
          obtain ⟨l, hlVar, hPigeon⟩ :=
            bsw_pigeonhole_fat_literal vars hVarsPos fat hFatPos d hWide hSubVars
          let vars' := vars.erase l.1
          have hn' : vars'.card = m := by
            dsimp only [vars']
            rw [Finset.card_erase_of_mem hlVar]
            omega
          -- Restrict by `l` (width budget `a - 1`) and `litNeg l` (width budget `a`).
          rcases restrictEmpty l p with ⟨p₁, hp₁Eq⟩
          rcases restrictEmpty (litNeg l) p with ⟨p₀, hp₀Eq⟩
          have hVars₁ : ∀ D' ∈ p₁.clauses, ∀ x ∈ D', x.1 ∈ vars' :=
            ResProof.restrict_vars l vars p p₁ hp₁Eq hVars
          have hVars₀ : ∀ D' ∈ p₀.clauses, ∀ x ∈ D', x.1 ∈ vars' :=
            ResProof.restrict_vars (litNeg l) vars p p₀ hp₀Eq hVars
          have hMax₁ : cnfMaxWidth (cnfRestrict F l) ≤ d :=
            le_trans (cnfMaxWidth_restrict_le l) hMaxW
          have hMax₀ : cnfMaxWidth (cnfRestrict F (litNeg l)) ≤ d :=
            le_trans (cnfMaxWidth_restrict_le (litNeg l)) hMaxW
          have hFat₁_le :
              (p₁.clauses.filter (fun D => d < D.card)).card ≤
                (fat.filter (fun D => l ∉ D)).card :=
            ResProof.restrict_wide_card_le l d p p₁ hp₁Eq
          have hFat₀_le : (p₀.clauses.filter (fun D => d < D.card)).card ≤ fat.card := by
            have h1 := ResProof.restrict_wide_card_le (litNeg l) d p p₀ hp₀Eq
            exact le_trans h1 (Finset.card_filter_le _ _)
          have hCompl :
              (fat.filter (fun D => l ∈ D)).card + (fat.filter (fun D => l ∉ D)).card =
                fat.card :=
            Finset.card_filter_add_card_filter_not (fun D => l ∈ D)
          have hFat₁_nat :
              2 * vars.card * (p₁.clauses.filter (fun D => d < D.card)).card +
                (d + 1) * fat.card ≤
              2 * vars.card * fat.card := by
            have h1 : (p₁.clauses.filter (fun D => d < D.card)).card +
                (fat.filter (fun D => l ∈ D)).card ≤ fat.card := by omega
            have h2 := Nat.mul_le_mul_left (2 * vars.card) h1
            rw [Nat.mul_add] at h2
            omega
          have hFat₁_real :
              ((p₁.clauses.filter (fun D => d < D.card)).card : ℝ) ≤
                (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) * (fat.card : ℝ) := by
            have hNatR :
                2 * (vars.card : ℝ) *
                    ((p₁.clauses.filter (fun D => d < D.card)).card : ℝ) +
                  ((d : ℝ) + 1) * (fat.card : ℝ) ≤
                2 * (vars.card : ℝ) * (fat.card : ℝ) := by
              exact_mod_cast hFat₁_nat
            have h2N : (0 : ℝ) < 2 * (vars.card : ℝ) := by linarith
            have hMul :
                2 * (vars.card : ℝ) *
                    ((p₁.clauses.filter (fun D => d < D.card)).card : ℝ) ≤
                  (2 * (vars.card : ℝ) - ((d : ℝ) + 1)) * (fat.card : ℝ) := by linarith
            calc
              ((p₁.clauses.filter (fun D => d < D.card)).card : ℝ)
                  ≤ ((2 * (vars.card : ℝ) - ((d : ℝ) + 1)) * (fat.card : ℝ)) /
                      (2 * (vars.card : ℝ)) := (le_div_iff₀ h2N).mpr (by linarith)
              _ = (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) * (fat.card : ℝ) := by
                  field_simp
          -- Obtain reduced proof `q₁` on `cnfRestrict F l` of width `≤ d + (a - 1)`.
          let p₁E : ResProof (cnfRestrict F l) ∅ := p₁.cast (Finset.erase_empty _)
          have hp₁E_clauses : p₁E.clauses = p₁.clauses := ResProof.clauses_cast _ _
          have hq₁ : ∃ q₁ : ResProof (cnfRestrict F l) ∅, q₁.maxWidth ≤ d + (a - 1) := by
            by_cases ha_eq1 : a = 1
            · rw [ha_eq1, pow_one] at hBound
              have hFat₁_lt1 :
                  ((p₁.clauses.filter (fun D => d < D.card)).card : ℝ) < 1 :=
                lt_of_le_of_lt hFat₁_real hBound
              have hFat₁_ltNat : (p₁.clauses.filter (fun D => d < D.card)).card < 1 := by
                exact_mod_cast hFat₁_lt1
              have hFat₁_zero : (p₁.clauses.filter (fun D => d < D.card)).card = 0 := by omega
              have hEmpty₁ : p₁.clauses.filter (fun D => d < D.card) = ∅ :=
                Finset.card_eq_zero.mp hFat₁_zero
              have hAll₁ : ∀ D ∈ p₁E.clauses, D.card ≤ d + (a - 1) := by
                intro D hD
                rw [hp₁E_clauses] at hD
                have hNotFat : ¬ d < D.card := by
                  intro hlt
                  have hmem : D ∈ p₁.clauses.filter (fun D => d < D.card) :=
                    Finset.mem_filter.mpr ⟨hD, hlt⟩
                  rw [hEmpty₁] at hmem
                  exact Finset.notMem_empty D hmem
                omega
              exact ⟨p₁E, ResProof.maxWidth_le_of_all_le _ p₁E hAll₁⟩
            · have ha2 : 2 ≤ a := by omega
              by_cases hdN' : 2 * vars'.card ≤ d + 1
              · have hAll₁ : ∀ D ∈ p₁E.clauses, D.card ≤ d + (a - 1) := by
                  intro D hD
                  rw [hp₁E_clauses] at hD
                  have hc := clause_card_le_two_mul_vars (hVars₁ D hD)
                  omega
                exact ⟨p₁E, ResProof.maxWidth_le_of_all_le _ p₁E hAll₁⟩
              · have hLtN' : d + 1 < 2 * vars'.card := by omega
                have hN'pos : (0 : ℝ) < (vars'.card : ℝ) := by
                  have : 0 < vars'.card := by omega
                  exact_mod_cast this
                have hN'_le_N : (vars'.card : ℝ) ≤ (vars.card : ℝ) := by
                  have : vars'.card ≤ vars.card := Finset.card_erase_le
                  exact_mod_cast this
                have hDelta'Pos : (0 : ℝ) < 1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ)) := by
                  have hLtR : (d : ℝ) + 1 < 2 * (vars'.card : ℝ) := by exact_mod_cast hLtN'
                  rw [sub_pos, div_lt_one (by linarith)]
                  exact hLtR
                have hDelta'_le :
                    1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ)) ≤
                      1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ)) := by
                  have hDiv : ((d : ℝ) + 1) / (2 * (vars.card : ℝ)) ≤
                      ((d : ℝ) + 1) / (2 * (vars'.card : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
                  linarith
                have hPow :
                    (1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ))) ^ (a - 1) ≤
                      (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ (a - 1) :=
                  pow_le_pow_left₀ (le_of_lt hDelta'Pos) hDelta'_le (a - 1)
                have hB₁ :
                    (1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ))) ^ (a - 1) *
                        ((p₁E.clauses.filter (fun D => d < D.card)).card : ℝ) < 1 := by
                  rw [hp₁E_clauses]
                  have hNonneg : 0 ≤ (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ (a - 1) :=
                    pow_nonneg (le_of_lt hDeltaPos) (a - 1)
                  calc
                    (1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ))) ^ (a - 1) *
                        ((p₁.clauses.filter (fun D => d < D.card)).card : ℝ)
                        ≤ (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ (a - 1) *
                            ((1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) * (fat.card : ℝ)) := by
                          refine mul_le_mul hPow hFat₁_real (Nat.cast_nonneg _) hNonneg
                    _ = (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a * (fat.card : ℝ) := by
                          have hSplit : a = (a - 1) + 1 := by omega
                          conv_rhs => rw [hSplit, pow_succ]
                          ring
                    _ < 1 := hBound
                exact ih vars' (cnfRestrict F l) d (a - 1) p₁E hn' hMax₁
                  (fun D hD => hVars₁ D (hp₁E_clauses ▸ hD)) hB₁
          -- Obtain reduced proof `q₀` on `cnfRestrict F (litNeg l)` of width `≤ d + a`.
          let p₀E : ResProof (cnfRestrict F (litNeg l)) ∅ := p₀.cast (Finset.erase_empty _)
          have hp₀E_clauses : p₀E.clauses = p₀.clauses := ResProof.clauses_cast _ _
          have hq₀ : ∃ q₀ : ResProof (cnfRestrict F (litNeg l)) ∅, q₀.maxWidth ≤ d + a := by
            by_cases hdN' : 2 * vars'.card ≤ d + 1
            · have hAll₀ : ∀ D ∈ p₀E.clauses, D.card ≤ d + a := by
                intro D hD
                rw [hp₀E_clauses] at hD
                have hc := clause_card_le_two_mul_vars (hVars₀ D hD)
                omega
              exact ⟨p₀E, ResProof.maxWidth_le_of_all_le _ p₀E hAll₀⟩
            · have hLtN' : d + 1 < 2 * vars'.card := by omega
              have hN'pos : (0 : ℝ) < (vars'.card : ℝ) := by
                have : 0 < vars'.card := by omega
                exact_mod_cast this
              have hN'_le_N : (vars'.card : ℝ) ≤ (vars.card : ℝ) := by
                have : vars'.card ≤ vars.card := Finset.card_erase_le
                exact_mod_cast this
              have hDelta'Pos : (0 : ℝ) < 1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ)) := by
                have hLtR : (d : ℝ) + 1 < 2 * (vars'.card : ℝ) := by exact_mod_cast hLtN'
                rw [sub_pos, div_lt_one (by linarith)]
                exact hLtR
              have hDelta'_le :
                  1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ)) ≤
                    1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ)) := by
                have hDiv : ((d : ℝ) + 1) / (2 * (vars.card : ℝ)) ≤
                    ((d : ℝ) + 1) / (2 * (vars'.card : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
                linarith
              have hPow :
                  (1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ))) ^ a ≤
                    (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a :=
                pow_le_pow_left₀ (le_of_lt hDelta'Pos) hDelta'_le a
              have hB₀ :
                  (1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ))) ^ a *
                      ((p₀E.clauses.filter (fun D => d < D.card)).card : ℝ) < 1 := by
                rw [hp₀E_clauses]
                have hFat₀_R :
                    ((p₀.clauses.filter (fun D => d < D.card)).card : ℝ) ≤ (fat.card : ℝ) := by
                  exact_mod_cast hFat₀_le
                have hNonneg : 0 ≤ (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a :=
                  pow_nonneg (le_of_lt hDeltaPos) a
                calc
                  (1 - ((d : ℝ) + 1) / (2 * (vars'.card : ℝ))) ^ a *
                      ((p₀.clauses.filter (fun D => d < D.card)).card : ℝ)
                      ≤ (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a * (fat.card : ℝ) :=
                        mul_le_mul hPow hFat₀_R (Nat.cast_nonneg _) hNonneg
                  _ < 1 := hBound
              exact ih vars' (cnfRestrict F (litNeg l)) d a p₀E hn' hMax₀
                (fun D hD => hVars₀ D (hp₀E_clauses ▸ hD)) hB₀
          rcases hq₁ with ⟨q₁, hq₁W⟩
          rcases hq₀ with ⟨q₀, hq₀W⟩
          rcases bsw_combine_restrictions l q₁ q₀ with ⟨q, hqW⟩
          exact ⟨q, le_trans hqW (max_le (max_le (by omega) hq₀W) (le_trans hMaxW (Nat.le_add_right d a)))⟩

/-- **Main Pillar A Exponential Size Lower Bound (Ben-Sasson–Wigderson 2001, Theorem 3.5):**
    If every Resolution refutation `q : ResProof F ∅` has width `wMin ≤ q.maxWidth`
    (`w₀ + 2 ≤ wMin` and `cnfMaxWidth F ≤ w₀`), then any refutation `p : ResProof F ∅`
    over `vars` satisfies:
      `Real.exp (((wMin - w₀ : ℕ) : ℝ) ^ 2 / (16 * (vars.card : ℝ))) ≤ (p.clauses.card : ℝ)`. -/
theorem bsw_exponential_size_lower_bound {vars : Finset α} {F : CNF α} {w₀ wMin : ℕ}
    (hw₀ : cnfMaxWidth F ≤ w₀)
    (hwMin : w₀ + 2 ≤ wMin)
    (hAllWide : ∀ q : ResProof F ∅, wMin ≤ q.maxWidth)
    (p : ResProof F ∅)
    (hVars : ∀ D ∈ p.clauses, ∀ x ∈ D, x.1 ∈ vars) :
    Real.exp (((wMin - w₀ : ℕ) : ℝ) ^ 2 / (16 * (vars.card : ℝ))) ≤ (p.clauses.card : ℝ) := by
  let Δ := wMin - w₀
  have hΔ2 : 2 ≤ Δ := by omega
  let a := Δ / 2
  have ha1 : 1 ≤ a := by omega
  let d := wMin - a - 1
  have hd_ge_w0 : w₀ ≤ d := by omega
  have hd_max : cnfMaxWidth F ≤ d := le_trans hw₀ hd_ge_w0
  have hda_lt : d + a < wMin := by omega
  have hVarsPos : 0 < vars.card := by
    by_contra hZero
    have hV0 : vars.card = 0 := by omega
    have hAll0 : ∀ D ∈ p.clauses, D.card ≤ 0 := fun D hD => by
      have := clause_card_le_two_mul_vars (hVars D hD)
      omega
    have hp0 : p.maxWidth ≤ 0 := ResProof.maxWidth_le_of_all_le 0 p hAll0
    have hwMinP := hAllWide p
    omega
  -- Since `d + 1 < wMin ≤ p.maxWidth ≤ 2 * vars.card`, `0 < 1 - (d + 1)/(2N)`.
  have hdLt2N : d + 1 < 2 * vars.card := by
    have hPMax : p.maxWidth ≤ 2 * vars.card :=
      ResProof.maxWidth_le_of_all_le (2 * vars.card) p
        (fun D hD => clause_card_le_two_mul_vars (hVars D hD))
    have hwMinP := hAllWide p
    omega
  have hNpos : (0 : ℝ) < (vars.card : ℝ) := by exact_mod_cast hVarsPos
  have hDelta : (0 : ℝ) < 1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ)) := by
    have hdLtR : (d : ℝ) + 1 < 2 * (vars.card : ℝ) := by exact_mod_cast hdLt2N
    rw [sub_pos, div_lt_one (by linarith)]
    exact hdLtR
  -- Cannot have `(1 - δ)^a * |fat| < 1`, otherwise `bsw_width_reduction_of_small_fat`
  -- produces `q` with `q.maxWidth ≤ d + a < wMin`.
  have hNotSmall :
      1 ≤ (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a *
        ((p.clauses.filter (fun D => d < D.card)).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hqW⟩ :=
      bsw_width_reduction_of_small_fat vars.card vars F d a p rfl hd_max hVars hlt
    have hqMin := hAllWide q
    omega
  have hFatLeSize :
      ((p.clauses.filter (fun D => d < D.card)).card : ℝ) ≤ (p.clauses.card : ℝ) := by
    exact_mod_cast Finset.card_filter_le p.clauses (fun D => d < D.card)
  have hPowNonneg : 0 ≤ (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a :=
    pow_nonneg (le_of_lt hDelta) a
  have hOneLe :
      1 ≤ (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a * (p.clauses.card : ℝ) :=
    le_trans hNotSmall (mul_le_mul_of_nonneg_left hFatLeSize hPowNonneg)
  -- `1 - δ ≤ exp(-δ)` gives `(1 - δ)^a ≤ exp(-a * δ)`.
  have hExpStep :
      1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ)) ≤
        Real.exp (-(((d : ℝ) + 1) / (2 * (vars.card : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(((d : ℝ) + 1) / (2 * (vars.card : ℝ))))]
  have hPowExp :
      (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a ≤
        Real.exp (-((a : ℝ) * (((d : ℝ) + 1) / (2 * (vars.card : ℝ))))) := by
    calc
      (1 - ((d : ℝ) + 1) / (2 * (vars.card : ℝ))) ^ a
          ≤ (Real.exp (-(((d : ℝ) + 1) / (2 * (vars.card : ℝ))))) ^ a :=
            pow_le_pow_left₀ (le_of_lt hDelta) hExpStep a
      _ = Real.exp ((a : ℝ) * (-(((d : ℝ) + 1) / (2 * (vars.card : ℝ))))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (-((a : ℝ) * (((d : ℝ) + 1) / (2 * (vars.card : ℝ))))) := by ring_nf
  have hExpProd :
      1 ≤ Real.exp (-((a : ℝ) * (((d : ℝ) + 1) / (2 * (vars.card : ℝ))))) *
        (p.clauses.card : ℝ) :=
    le_trans hOneLe (mul_le_mul_of_nonneg_right hPowExp (Nat.cast_nonneg _))
  have hLowerExp :
      Real.exp ((a : ℝ) * (((d : ℝ) + 1) / (2 * (vars.card : ℝ)))) ≤ (p.clauses.card : ℝ) := by
    have hPos : 0 < Real.exp ((a : ℝ) * (((d : ℝ) + 1) / (2 * (vars.card : ℝ)))) := Real.exp_pos _
    have hMul := mul_le_mul_of_nonneg_left hExpProd (le_of_lt hPos)
    rw [mul_one, ← mul_assoc, ← Real.exp_add] at hMul
    simpa [add_neg_cancel, Real.exp_zero] using hMul
  -- Compare exponents: `a * (d + 1) / (2N) ≥ Δ^2 / (16N)` since `a ≥ Δ / 3` and `d + 1 ≥ Δ / 2`.
  have hQuadNat : Δ * Δ ≤ 8 * (a * (d + 1)) := by
    have ha3 : Δ ≤ 3 * a := by omega
    have hd2 : Δ ≤ 2 * (d + 1) := by omega
    have hMul := Nat.mul_le_mul ha3 hd2
    calc
      Δ * Δ ≤ (3 * a) * (2 * (d + 1)) := hMul
      _ = 6 * (a * (d + 1)) := by ring
      _ ≤ 8 * (a * (d + 1)) := by omega
  have hQuadReal :
      (Δ : ℝ) ^ 2 / (16 * (vars.card : ℝ)) ≤
        (a : ℝ) * (((d : ℝ) + 1) / (2 * (vars.card : ℝ))) := by
    have hQR : ((Δ : ℝ) * (Δ : ℝ)) ≤ 8 * ((a : ℝ) * ((d : ℝ) + 1)) := by
      exact_mod_cast hQuadNat
    have h16 : (0 : ℝ) < 16 * (vars.card : ℝ) := by linarith
    rw [sq]
    calc
      (Δ : ℝ) * (Δ : ℝ) / (16 * (vars.card : ℝ))
          ≤ (8 * ((a : ℝ) * ((d : ℝ) + 1))) / (16 * (vars.card : ℝ)) :=
            div_le_div_of_nonneg_right hQR (le_of_lt h16)
      _ = (a : ℝ) * (((d : ℝ) + 1) / (2 * (vars.card : ℝ))) := by field_simp; ring
  exact le_trans (Real.exp_le_exp.mpr hQuadReal) hLowerExp

/-- **End-to-End Spectral Expander Tseitin Exponential Resolution Size Theorem:**
    Connects `lifted_tseitin_width_lower_bound` (`BSWWidthLowerBound.lean`) with
    `bsw_exponential_size_lower_bound` to prove exponential DAG Resolution size for any
    plain or gadget-lifted Tseitin formula on a spectral expander (`0 sorry`). -/
theorem lifted_tseitin_exponential_size_lower_bound
    {V : Type*} [Fintype V] [DecidableEq V]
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
    (vars : Finset α) (w₀ wMin : ℕ)
    (hw₀ : cnfMaxWidth (Finset.univ.biUnion Ax) ≤ w₀)
    (hwMin : w₀ + 2 ≤ wMin)
    (hwMinSpectral : (wMin : ℝ) ≤ 2 * γ * (Fintype.card V : ℝ) / 9)
    (p : ResProof (Finset.univ.biUnion Ax) ∅)
    (hVars : ∀ D ∈ p.clauses, ∀ x ∈ D, x.1 ∈ vars) :
    Real.exp (((wMin - w₀ : ℕ) : ℝ) ^ 2 / (16 * (vars.card : ℝ))) ≤ (p.clauses.card : ℝ) := by
  have hAllWide : ∀ q : ResProof (Finset.univ.biUnion Ax) ∅, wMin ≤ q.maxWidth := by
    intro q
    have hW := lifted_tseitin_width_lower_bound G γ hγ hGap hn3 Ax block
      hDisj hNoSmallEmpty hFlip q
    have hqReal : (wMin : ℝ) ≤ (q.maxWidth : ℝ) := by linarith
    exact_mod_cast hqReal
  exact bsw_exponential_size_lower_bound hw₀ hwMin hAllWide p hVars

end BSWExponentialSize

end PVsNpLab
