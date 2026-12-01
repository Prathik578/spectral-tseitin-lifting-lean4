import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import PVsNpLab.TseitinObstruction
import PVsNpLab.SpectralExpansion
import PVsNpLab.TseitinCutBridge
import PVsNpLab.LiftedTseitin

/-!
# Ben-Sasson–Wigderson (2001) Resolution Width Lower Bound on Lifted Expanders

Pillar A Machine-Verified Core (zero `sorry`):
1. Propositional Resolution (`Lit`, `Clause`, `CNF`, `ResProof`) with soundness.
2. Semantic BSW measure & balanced-clause theorem (`resProof_balanced_clause_exists`).
3. `lifted_tseitin_width_lower_bound`: For ANY graph `G` with Laplacian gap `γ ≥ 0`
   (`3 ≤ Fintype.card V`) and ANY disjoint surjective edge-gadget family
   (plain Tseitin, OR-lift `a_e ∨ b_e`, IND₂-lift), every Resolution refutation has
   maximum clause width satisfying `9 * p.maxWidth ≥ 2 * γ * n`.
4. Concrete instantiation (`tseitin_gadget_boundary_flip`) proving the boundary-flip
   property from raw `SimpleGraph V` + `ZMod 2` vertex parities + surjective edge gadgets.
-/

namespace PVsNpLab

section ResolutionCore

/-- A propositional literal over variable type `α`. -/
abbrev Lit (α : Type*) := α × Bool

/-- A propositional clause is a finite set of literals. -/
abbrev Clause (α : Type*) := Finset (Lit α)

/-- A CNF formula is a finite set of clauses. -/
abbrev CNF (α : Type*) := Finset (Clause α)

/-- Clause satisfaction under Boolean assignment `ρ`. -/
def Clause.Eval {α : Type*} (ρ : α → Bool) (C : Clause α) : Prop :=
  ∃ l ∈ C, ρ l.1 = l.2

/-- CNF satisfaction under Boolean assignment `ρ`. -/
def CNF.Sat {α : Type*} (ρ : α → Bool) (F : CNF α) : Prop :=
  ∀ C ∈ F, C.Eval ρ

universe u

/-- Inductive propositional Resolution proof (with weakening). -/
inductive ResProof {α : Type u} [DecidableEq α] (F : CNF α) : Clause α → Type u where
  | ax (C : Clause α) (h : C ∈ F) : ResProof F C
  | resolve (v : α) (C₁ C₂ : Clause α)
      (p₁ : ResProof F C₁) (p₂ : ResProof F C₂) :
      ResProof F ((C₁.erase (v, true)) ∪ (C₂.erase (v, false)))
  | weaken (C₁ C₂ : Clause α) (hsub : C₁ ⊆ C₂) (p : ResProof F C₁) :
      ResProof F C₂

/-- Soundness of Resolution: every derivable clause is satisfied by any model of `F`. -/
theorem ResProof.sound {α : Type*} [DecidableEq α] {F : CNF α} {C : Clause α}
    (p : ResProof F C) {ρ : α → Bool} (hSat : F.Sat ρ) : C.Eval ρ := by
  induction p with
  | ax C hC => exact hSat C hC
  | resolve v C₁ C₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨l₁, hl₁, heval₁⟩
    rcases ih₂ with ⟨l₂, hl₂, heval₂⟩
    by_cases hpos : l₁ = (v, true)
    · subst hpos
      by_cases hneg : l₂ = (v, false)
      · subst hneg
        simp only at heval₁ heval₂
        rw [heval₁] at heval₂
        cases heval₂
      · exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hneg, hl₂⟩), heval₂⟩
    · exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hpos, hl₁⟩), heval₁⟩
  | weaken C₁ C₂ hsub _ ih =>
    rcases ih with ⟨l, hl, heval⟩
    exact ⟨l, hsub hl, heval⟩

/-- Maximum clause width across all clauses in a `ResProof`. -/
def ResProof.maxWidth {α : Type*} [DecidableEq α] {F : CNF α}
    {C : Clause α} : ResProof F C → ℕ
  | .ax C _ => C.card
  | .resolve v C₁ C₂ p₁ p₂ =>
    max ((C₁.erase (v, true)) ∪ (C₂.erase (v, false))).card (max p₁.maxWidth p₂.maxWidth)
  | .weaken _ C₂ _ p => max C₂.card p.maxWidth

/-- Root clause width is bounded by `maxWidth`. -/
theorem ResProof.root_width_le_maxWidth {α : Type*} [DecidableEq α] {F : CNF α}
    {C : Clause α} (p : ResProof F C) : C.card ≤ p.maxWidth := by
  cases p <;> simp [ResProof.maxWidth]

end ResolutionCore

section SemanticBSWMeasure

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

/-- Semantic implication: every assignment satisfying all vertex axioms in `S`
    satisfies clause `C`. -/
def SemImplies (Ax : V → CNF α) (S : Finset V) (C : Clause α) : Prop :=
  ∀ ρ : α → Bool, (∀ v ∈ S, (Ax v).Sat ρ) → C.Eval ρ

/-- Resolution preserves `SemImplies` with union of axiom supports. -/
theorem semImplies_resolve (Ax : V → CNF α) {v : α} {C₁ C₂ : Clause α}
    {S₁ S₂ : Finset V}
    (h₁ : SemImplies Ax S₁ C₁) (h₂ : SemImplies Ax S₂ C₂) :
    SemImplies Ax (S₁ ∪ S₂) ((C₁.erase (v, true)) ∪ (C₂.erase (v, false))) := by
  intro ρ hSat
  have hS₁ : ∀ u ∈ S₁, (Ax u).Sat ρ := fun u hu => hSat u (Finset.mem_union_left _ hu)
  have hS₂ : ∀ u ∈ S₂, (Ax u).Sat ρ := fun u hu => hSat u (Finset.mem_union_right _ hu)
  rcases h₁ ρ hS₁ with ⟨l₁, hl₁, he₁⟩
  rcases h₂ ρ hS₂ with ⟨l₂, hl₂, he₂⟩
  by_cases hpos : l₁ = (v, true)
  · subst hpos
    by_cases hneg : l₂ = (v, false)
    · subst hneg
      simp only at he₁ he₂
      rw [he₁] at he₂
      cases he₂
    · exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hneg, hl₂⟩), he₂⟩
  · exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hpos, hl₁⟩), he₁⟩

/-- Weakening preserves `SemImplies` with identical support. -/
theorem semImplies_weaken (Ax : V → CNF α) {C₁ C₂ : Clause α} {S : Finset V}
    (hsub : C₁ ⊆ C₂) (h : SemImplies Ax S C₁) : SemImplies Ax S C₂ := by
  intro ρ hSat
  rcases h ρ hSat with ⟨l, hl, he⟩
  exact ⟨l, hsub hl, he⟩

/-- Minimum-cardinality support `S` for `C` below a given witness `S₀`. -/
theorem exists_minimal_support_le (Ax : V → CNF α) (C : Clause α)
    (S₀ : Finset V) (hS₀ : SemImplies Ax S₀ C) :
    ∃ S : Finset V,
      SemImplies Ax S C ∧
      (∀ u ∈ S, ¬ SemImplies Ax (S.erase u) C) ∧
      S.card ≤ S₀.card := by
  classical
  let P : ℕ → Prop := fun m => ∃ S : Finset V, S.card = m ∧ SemImplies Ax S C
  have hP : ∃ m, P m := ⟨S₀.card, S₀, rfl, hS₀⟩
  let m₀ := Nat.find hP
  rcases Nat.find_spec hP with ⟨S, hcard, hS⟩
  refine ⟨S, hS, fun u hu hErase => ?_, ?_⟩
  · have hlt : (S.erase u).card < Nat.find hP := by
      rw [← hcard]
      exact Finset.card_erase_lt_of_mem hu
    exact Nat.find_min hP hlt ⟨S.erase u, rfl, hErase⟩
  · rw [hcard]
    exact Nat.find_min' hP ⟨S₀, rfl, hS₀⟩

/-- BSW Balanced Intermediate Clause Theorem:
    for any `k ≥ 1`, if no subset of size `≤ k` implies `∅`, every Resolution
    refutation `p` contains a derived clause `C` of width `≤ p.maxWidth` with a
    minimal semantic support `S` satisfying `k < S.card ≤ 2 * k`. -/
theorem resProof_balanced_clause_exists (Ax : V → CNF α)
    (k : ℕ) (hk : 1 ≤ k)
    (hNoSmallEmpty : ∀ S : Finset V, S.card ≤ k → ¬ SemImplies Ax S ∅)
    (p : ResProof (Finset.univ.biUnion Ax) ∅) :
    ∃ (C : Clause α) (S : Finset V),
      C.card ≤ p.maxWidth ∧
      SemImplies Ax S C ∧
      (∀ u ∈ S, ¬ SemImplies Ax (S.erase u) C) ∧
      k < S.card ∧ S.card ≤ 2 * k := by
  have hMain :
      ∀ {C : Clause α} (q : ResProof (Finset.univ.biUnion Ax) C),
        (∃ S : Finset V, SemImplies Ax S C ∧
          (∀ u ∈ S, ¬ SemImplies Ax (S.erase u) C) ∧ S.card ≤ k) ∨
        (∃ (C' : Clause α) (S' : Finset V),
          C'.card ≤ q.maxWidth ∧
          SemImplies Ax S' C' ∧
          (∀ u ∈ S', ¬ SemImplies Ax (S'.erase u) C') ∧
          k < S'.card ∧ S'.card ≤ 2 * k) := by
    intro C q
    induction q with
    | ax C hC =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
      rcases hC with ⟨v, hv⟩
      have hImp : SemImplies Ax {v} C := fun ρ hSat => hSat v (Finset.mem_singleton_self v) C hv
      rcases exists_minimal_support_le Ax C {v} hImp with ⟨S, hS, hmin, hcard⟩
      left
      refine ⟨S, hS, hmin, le_trans hcard ?_⟩
      simpa using hk
    | resolve v C₁ C₂ p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, hS₁, _, hle₁⟩ | ⟨C', S', hW, hS', hmin, h1, h2⟩
      · rcases ih₂ with ⟨S₂, hS₂, _, hle₂⟩ | ⟨C', S', hW, hS', hmin, h1, h2⟩
        · have hImp : SemImplies Ax (S₁ ∪ S₂) ((C₁.erase (v, true)) ∪ (C₂.erase (v, false))) :=
            semImplies_resolve Ax hS₁ hS₂
          rcases exists_minimal_support_le Ax _ (S₁ ∪ S₂) hImp with ⟨S, hS, hmin, hcard⟩
          have h2k : S.card ≤ 2 * k := by
            have hUnion : (S₁ ∪ S₂).card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
            omega
          by_cases hkS : S.card ≤ k
          · exact Or.inl ⟨S, hS, hmin, hkS⟩
          · refine Or.inr ⟨_, S, ?_, hS, hmin, Nat.lt_of_not_le hkS, h2k⟩
            exact (ResProof.resolve v C₁ C₂ p₁ p₂).root_width_le_maxWidth
        · refine Or.inr ⟨C', S', le_trans hW ?_, hS', hmin, h1, h2⟩
          exact le_max_of_le_right (le_max_right _ _)
      · refine Or.inr ⟨C', S', le_trans hW ?_, hS', hmin, h1, h2⟩
        exact le_max_of_le_right (le_max_left _ _)
    | weaken C₁ C₂ hsub p ih =>
      rcases ih with ⟨S₁, hS₁, _, hle₁⟩ | ⟨C', S', hW, hS', hmin, h1, h2⟩
      · rcases exists_minimal_support_le Ax C₂ S₁ (semImplies_weaken Ax hsub hS₁) with
          ⟨S, hS, hmin, hcard⟩
        exact Or.inl ⟨S, hS, hmin, le_trans hcard hle₁⟩
      · refine Or.inr ⟨C', S', le_trans hW ?_, hS', hmin, h1, h2⟩
        exact le_max_of_le_right (le_refl _)
  rcases hMain p with ⟨S, hS, _, hle⟩ | hRes
  · exact absurd hS (hNoSmallEmpty S hle)
  · exact hRes

end SemanticBSWMeasure

section LiftedTseitinWidth

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

/-- A clause `C` hits every boundary edge block `block (s(u, v))` whenever `S` is minimal
    and satisfies the single-boundary-edge repair property. -/
theorem minimal_clause_hits_every_cut_block
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ax : V → CNF α) (block : Sym2 V → Finset α)
    (C : Clause α) (S : Finset V)
    (hImp : SemImplies Ax S C)
    (hMin : ∀ u ∈ S, ¬ SemImplies Ax (S.erase u) C)
    (hFlip : ∀ (u : V) (hu : u ∈ S) (v : V) (hv : v ∉ S) (hadj : G.Adj u v)
      (ρ : α → Bool),
      (∀ w ∈ S.erase u, (Ax w).Sat ρ) → ¬ (Ax u).Sat ρ →
      ∃ ρ' : α → Bool,
        (∀ x, x ∉ block s(u, v) → ρ' x = ρ x) ∧
        (∀ w ∈ S, (Ax w).Sat ρ')) :
    ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → ∃ l ∈ C, l.1 ∈ block s(u, v) := by
  intro u hu v hv hadj
  have hNot : ¬ SemImplies Ax (S.erase u) C := hMin u hu
  unfold SemImplies at hNot
  push_neg at hNot
  rcases hNot with ⟨ρ, hSatErase, hNotC⟩
  have hNotU : ¬ (Ax u).Sat ρ := by
    intro hSatU
    apply hNotC
    apply hImp ρ
    intro w hw
    by_cases hwu : w = u
    · subst hwu; exact hSatU
    · exact hSatErase w (Finset.mem_erase.mpr ⟨hwu, hw⟩)
  rcases hFlip u hu v hv hadj ρ hSatErase hNotU with ⟨ρ', hAgree, hSatS⟩
  rcases hImp ρ' hSatS with ⟨l, hlC, hlVal⟩
  refine ⟨l, hlC, ?_⟩
  by_contra hNotBlk
  apply hNotC
  refine ⟨l, hlC, ?_⟩
  rw [← hAgree l.1 hNotBlk]
  exact hlVal

/-- Every boundary edge `e ∈ cutEdges G S` contributes at least one distinct literal to `C`,
    so `cutSize G S ≤ C.card` whenever the gadget blocks `block e` are pairwise disjoint. -/
theorem cutSize_le_clause_card
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ax : V → CNF α) (block : Sym2 V → Finset α)
    (hDisj : ∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (block s(u₁, v₁)) (block s(u₂, v₂)))
    (C : Clause α) (S : Finset V)
    (hHits : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → ∃ l ∈ C, l.1 ∈ block s(u, v)) :
    cutSize G S ≤ C.card := by
  classical
  let cutPairs := (Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S
  change cutPairs.card ≤ C.card
  -- Map each boundary pair `(u, v)` to a chosen literal `l ∈ C` with `l.1 ∈ block s(u, v)`.
  have hChoose : ∀ p : V × V, p ∈ cutPairs → ∃ l ∈ C, l.1 ∈ block s(p.1, p.2) := by
    intro p hp
    simp only [cutPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hHits p.1 hp.2.1 p.2 hp.2.2 hp.1
  choose f hfC hfBlk using hChoose
  by_cases hEmpty : cutPairs = ∅
  · simp [hEmpty]
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    refine Finset.card_le_card_of_injOn (fun p => if hp : p ∈ cutPairs then f p hp else f p₀ hp₀) ?_ ?_
    · intro p hp
      dsimp only
      split_ifs <;> [exact hfC p ‹_›; contradiction]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁m : p₁ ∈ cutPairs := Finset.mem_coe.mp hp₁
      have hp₂m : p₂ ∈ cutPairs := Finset.mem_coe.mp hp₂
      dsimp only at heq
      split_ifs at heq <;> try contradiction
      have hp₁' : G.Adj p₁.1 p₁.2 ∧ p₁.1 ∈ S ∧ p₁.2 ∉ S := by
        simpa [cutPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hp₁m
      have hp₂' : G.Adj p₂.1 p₂.2 ∧ p₂.1 ∈ S ∧ p₂.2 ∉ S := by
        simpa [cutPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hp₂m
      have hvar : (f p₁ ‹_›).1 = (f p₂ ‹_›).1 := congrArg Prod.fst heq
      have hIn1 : (f p₁ ‹_›).1 ∈ block s(p₁.1, p₁.2) := hfBlk p₁ ‹_›
      have hIn2 : (f p₁ ‹_›).1 ∈ block s(p₂.1, p₂.2) := hvar ▸ hfBlk p₂ ‹_›
      have hNotDisj : ¬ Disjoint (block s(p₁.1, p₁.2)) (block s(p₂.1, p₂.2)) :=
        Finset.not_disjoint_iff.mpr ⟨_, hIn1, hIn2⟩
      have hSymEq : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) := by
        by_contra hne
        exact hNotDisj (hDisj p₁.1 p₁.2 p₂.1 p₂.2 hp₁'.1 hp₂'.1 hne)
      rw [Sym2.eq_iff] at hSymEq
      rcases hSymEq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exfalso
        exact hp₂'.2.2 (h1 ▸ hp₁'.2.1)

/-- Main Pillar A Theorem: **Ben-Sasson–Wigderson Spectral Width Lower Bound on Lifted Tseitin**.
    For ANY finite simple graph `G` (`3 ≤ |V|`) with Laplacian gap `γ ≥ 0` and ANY disjoint
    edge-gadget family satisfying the boundary-flip repair property (plain, OR-lift, IND₂-lift),
    every Resolution refutation `p` has `9 * p.maxWidth ≥ 2 * γ * |V|`. -/
theorem lifted_tseitin_width_lower_bound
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
    (p : ResProof (Finset.univ.biUnion Ax) ∅) :
    (9 : ℝ) * (p.maxWidth : ℝ) ≥ 2 * γ * (Fintype.card V : ℝ) := by
  have hk : 1 ≤ Fintype.card V / 3 := by omega
  rcases resProof_balanced_clause_exists Ax (Fintype.card V / 3) hk hNoSmallEmpty p with
    ⟨C, S, hCW, hImp, hMin, hLow, hHigh⟩
  have hHits := minimal_clause_hits_every_cut_block G Ax block C S hImp hMin (hFlip S)
  have hCut : cutSize G S ≤ C.card := cutSize_le_clause_card G Ax block hDisj C S hHits
  have hLow' : Fintype.card V ≤ 3 * S.card := by omega
  have hHigh' : 3 * S.card ≤ 2 * Fintype.card V := by omega
  have hMid := middle_cut_expansion_bound G γ hγ hGap S (by omega) hLow' hHigh'
  have hWidth : (cutSize G S : ℝ) ≤ (p.maxWidth : ℝ) := by
    exact_mod_cast le_trans hCut hCW
  nlinarith

/-- Concrete instantiation of the boundary-flip property `hFlip` for ANY gadget-lifted
    Tseitin vertex-parity CNF (`Ax v` satisfied iff `∑ u ∈ N(v), gadget s(v,u) ρ = charge v`),
    provided each edge gadget `gadget s(u, v)` is locally flippable on `block s(u, v)`. -/
theorem tseitin_gadget_boundary_flip
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (Ax : V → CNF α) (block : Sym2 V → Finset α)
    (gadget : Sym2 V → (α → Bool) → ZMod 2)
    (charge : V → ZMod 2)
    (hAxSpec : ∀ v ρ, (Ax v).Sat ρ ↔ (∑ u ∈ G.neighborFinset v, gadget s(v, u) ρ) = charge v)
    (hLocal : ∀ e ρ₁ ρ₂, (∀ x ∈ block e, ρ₁ x = ρ₂ x) → gadget e ρ₁ = gadget e ρ₂)
    (hDisj : ∀ u₁ v₁ u₂ v₂, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (block s(u₁, v₁)) (block s(u₂, v₂)))
    (hFlipGadget : ∀ (e : Sym2 V) (ρ : α → Bool),
      ∃ ρ' : α → Bool,
        (∀ x, x ∉ block e → ρ' x = ρ x) ∧
        gadget e ρ' = gadget e ρ + 1) :
    ∀ (S : Finset V) (u : V) (hu : u ∈ S) (v : V) (hv : v ∉ S) (hadj : G.Adj u v)
      (ρ : α → Bool),
      (∀ w ∈ S.erase u, (Ax w).Sat ρ) → ¬ (Ax u).Sat ρ →
      ∃ ρ' : α → Bool,
        (∀ x, x ∉ block s(u, v) → ρ' x = ρ x) ∧
        (∀ w ∈ S, (Ax w).Sat ρ') := by
  intro S u hu v hv hadj ρ hSatErase hNotU
  rcases hFlipGadget s(u, v) ρ with ⟨ρ', hAgree, hFlipVal⟩
  refine ⟨ρ', hAgree, ?_⟩
  intro w hw
  rw [hAxSpec w ρ']
  by_cases hwu : w = u
  · subst hwu
    -- Sum over `neighborFinset w` splits off `v`, which flips by `+1`, while all `u' ≠ v` are unchanged.
    have hvMem : v ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w v).mpr hadj
    have hOther : ∀ u' ∈ (G.neighborFinset w).erase v,
        gadget s(w, u') ρ' = gadget s(w, u') ρ := by
      intro u' hu'
      have hne : u' ≠ v := (Finset.mem_erase.mp hu').1
      have hadj' : G.Adj w u' := (SimpleGraph.mem_neighborFinset G w u').mp (Finset.mem_erase.mp hu').2
      have hSymNe : s(w, u') ≠ s(w, v) := by
        intro hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hne rfl
        · exact G.ne_of_adj hadj h1
      refine hLocal s(w, u') ρ' ρ (fun x hx => hAgree x ?_)
      exact Finset.disjoint_left.mp (hDisj w u' w v hadj' hadj hSymNe) hx
    have hOldNe : (∑ x ∈ G.neighborFinset w, gadget s(w, x) ρ) ≠ charge w := by
      intro hEq
      exact hNotU ((hAxSpec w ρ).mpr hEq)
    -- Since `ZMod 2` only has `0` and `1`, `a ≠ c` implies `a + 1 = c`!
    have hSum :
        (∑ x ∈ G.neighborFinset w, gadget s(w, x) ρ') =
        (∑ x ∈ G.neighborFinset w, gadget s(w, x) ρ) + 1 := by
      rw [← Finset.add_sum_erase (G.neighborFinset w) (fun x => gadget s(w, x) ρ') hvMem]
      rw [← Finset.add_sum_erase (G.neighborFinset w) (fun x => gadget s(w, x) ρ) hvMem]
      rw [Finset.sum_congr rfl hOther, hFlipVal]
      ring
    rw [hSum]
    -- In `ZMod 2`, any `a ≠ c` satisfies `a + 1 = c`.
    have hz2 : ∀ x y : ZMod 2, x ≠ y → x + 1 = y := by decide
    exact hz2 _ _ hOldNe
  · -- For `w ∈ S` with `w ≠ u`, `w` has no neighbor `u'` with `s(w, u') = s(u, v)` since `v ∉ S`.
    have hSatW : (∑ x ∈ G.neighborFinset w, gadget s(w, x) ρ) = charge w :=
      (hAxSpec w ρ).mp (hSatErase w (Finset.mem_erase.mpr ⟨hwu, hw⟩))
    rw [← hSatW]
    refine Finset.sum_congr rfl (fun u' hu' => ?_)
    have hadj' : G.Adj w u' := (SimpleGraph.mem_neighborFinset G w u').mp hu'
    have hSymNe : s(w, u') ≠ s(u, v) := by
      intro hEq
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hwu h1
      · exact hv (h1 ▸ hw)
    refine hLocal s(w, u') ρ' ρ (fun x hx => hAgree x ?_)
    exact Finset.disjoint_left.mp (hDisj w u' u v hadj' hadj hSymNe) hx

end LiftedTseitinWidth

end PVsNpLab
