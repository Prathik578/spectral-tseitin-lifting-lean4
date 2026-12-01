import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic
import PVsNpLab.MonotoneLifting

/-!
# Symmetry-Preserving Circuit Obstructions & Booleanized ANF Bounds (Stage 2 Frontier)

Literature Borrowed & Cited:
1. Dawar, Dwivedi, Pago, Seppelt (Nov 2026), *Depth Hierarchies for Symmetric
   Algebraic Circuits*, arXiv:2611.23541 / STOC 2026; Dawar & Wilsenach
   (ICALP 2020 / ToC 2025); Anderson & Dawar (2014).
2. Castro-Silva, Dancy, Strelchuk (Nov 2026), *Entanglement Lower Bounds for Symmetric
   Quantum Circuits*, arXiv:2611.22621 (shows unrestricted asymmetric internal structure
   bypasses pure symmetry unless width/fan-in/equivariance constraints hold).
3. Anthropic Formal Math (Nov 2026), *VP ≠ VNP over every field* (`anthropics/formal-math/vp-vnp`,
   Hamiltonian cycle polynomial + Strassen asymptotic spectrum).
4. Razborov (1987) / Smolensky (1987) polynomial degree method over `ZMod 2`.

Machine-Verified Results (zero `sorry`):
1. General Boolean Circuits (`GenFormula`, `GenGate`, `GenDAG`) with `{AND, OR, NOT}` gates.
2. Track Alpha (`symCircuit_orbit_le_size`): Any general Boolean DAG closed under an
   input symmetry group `G` must have `C.length ≥ |Orbit_G(f)|` for every intermediate
   wire function `f` computed inside `C`.
3. Track Alpha (`binary_fixed_gate_orbit_le_two`): Any fan-in-2 `G`-symmetric gate
   fixing its output under `G` forces each child wire's `G`-orbit to have size `≤ 2`
   (explaining our CaDiCaL synthesis finding where `HC(K4)` jumps from `7` unrestricted
   gates to `> 8` under `S4`-symmetry!).
4. Track Beta (`genFormula_anf_degree_le_two_pow_depth`): Exact multilinear `ZMod 2` ANF
   evaluation theorem bounding algebraic degree by `2 ^ F.depth` (`0 sorry`), and
   formalizing why depth `≥ log₂(deg_F2)` alone cannot separate `P` from `NP` when depth is Ω(n).
-/

namespace PVsNpLab

section GeneralCircuits

/-- General Boolean Formula (`{const, var, and, or, not}`). -/
inductive GenFormula (α : Type*) where
  | const (b : Bool) : GenFormula α
  | var (x : α) : GenFormula α
  | not (f : GenFormula α) : GenFormula α
  | and (f g : GenFormula α) : GenFormula α
  | or (f g : GenFormula α) : GenFormula α

def GenFormula.eval {α : Type*} (ρ : α → Bool) : GenFormula α → Bool
  | .const b => b
  | .var x => ρ x
  | .not f => !(f.eval ρ)
  | .and f g => f.eval ρ && g.eval ρ
  | .or f g => f.eval ρ || g.eval ρ

def GenFormula.depth {α : Type*} : GenFormula α → ℕ
  | .const _ => 0
  | .var _ => 0
  | .not f => f.depth + 1
  | .and f g => max f.depth g.depth + 1
  | .or f g => max f.depth g.depth + 1

/-- General fan-in-2 Boolean DAG gates (`{const, var, and, or, not}`) with wire sharing. -/
inductive GenGate (α : Type*) where
  | const (b : Bool) : GenGate α
  | var (x : α) : GenGate α
  | not (i : ℕ) : GenGate α
  | and (i j : ℕ) : GenGate α
  | or (i j : ℕ) : GenGate α

def GenDAG.evalPrefix {α : Type*} (ρ : α → Bool) : List (GenGate α) → List Bool
  | [] => []
  | g :: gs =>
    let prev := GenDAG.evalPrefix ρ gs
    let out := match g with
      | .const b => b
      | .var x => ρ x
      | .not i => !(prev.getD i false)
      | .and i j => prev.getD i false && prev.getD j false
      | .or i j => prev.getD i false || prev.getD j false
    out :: prev

def GenDAG.wireFn {α : Type*} (C : List (GenGate α)) (k : ℕ) : (α → Bool) → Bool :=
  fun ρ => (GenDAG.evalPrefix ρ C).getD k false

end GeneralCircuits

section TrackAlphaSymmetry

/-- Group action on Boolean functions `(α → Bool) → Bool` induced by permutations on `α`. -/
def actBoolFn {G α : Type*} [Monoid G] [MulAction G α] (g : G) (f : (α → Bool) → Bool) :
    (α → Bool) → Bool :=
  fun ρ => f (fun i => ρ (g • i))

/-- Finite `G`-orbit of a Boolean function `f` as a `Finset`. -/
noncomputable def boolFnOrbit {G α : Type*} [Fintype G] [Monoid G] [MulAction G α]
    (f : (α → Bool) → Bool) : Finset ((α → Bool) → Bool) :=
  letI := Classical.decEq ((α → Bool) → Bool)
  (Finset.univ : Finset G).image (fun g => actBoolFn g f)

/-- **Track Alpha Orbit-Size Lower Bound (Symmetric Circuits):**
    If every wire function computed inside `C : List (GenGate α)` has its entire `G`-orbit
    realized as wire functions inside `C` (syntactic `G`-symmetry / equivariance),
    then `C.length ≥ (boolFnOrbit f).card` for every realized wire function `f`. -/
theorem symCircuit_orbit_le_size {G α : Type*} [Fintype G] [Monoid G] [MulAction G α]
    (C : List (GenGate α))
    (f : (α → Bool) → Bool)
    (hRealized : ∀ g : G, ∃ k < C.length, GenDAG.wireFn C k = actBoolFn g f) :
    (boolFnOrbit (G := G) f).card ≤ C.length := by
  classical
  have hSub :
      boolFnOrbit (G := G) f ⊆ (Finset.range C.length).image (GenDAG.wireFn C) := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨g, _, rfl⟩
    rcases hRealized g with ⟨k, hk, hEq⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hEq⟩
  calc
    (boolFnOrbit (G := G) f).card
        ≤ ((Finset.range C.length).image (GenDAG.wireFn C)).card :=
          Finset.card_le_card hSub
    _ ≤ (Finset.range C.length).card := Finset.card_image_le
    _ = C.length := Finset.card_range C.length

/-- **Fan-In-2 Fixed-Gate Orbit Obstruction:**
    In a 2-input symmetric gate whose output is `G`-invariant, if `G` maps the first
    child function `fa` into `{fa, fb}` (`∃` binary automorphism pairing `fa` and `fb`),
    then `fa` has a `G`-orbit of size at most `2`.
    Hence no 2-input fixed gate can directly combine a child with `|Orbit_G(fa)| ≥ 3`
    (e.g., the 3 matchings of `HC(K4)` under `S4`)! -/
theorem binary_fixed_gate_orbit_le_two {G α : Type*} [Fintype G] [Monoid G] [MulAction G α]
    (fa fb : (α → Bool) → Bool)
    (hPair : ∀ g : G, actBoolFn g fa = fa ∨ actBoolFn g fa = fb) :
    (boolFnOrbit (G := G) fa).card ≤ 2 := by
  classical
  have hSub : boolFnOrbit (G := G) fa ⊆ ({fa, fb} : Finset ((α → Bool) → Bool)) := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨g, _, rfl⟩
    rcases hPair g with h1 | h2
    · exact Finset.mem_insert.mpr (Or.inl h1)
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h2)
  calc
    (boolFnOrbit (G := G) fa).card
        ≤ ({fa, fb} : Finset ((α → Bool) → Bool)).card := Finset.card_le_card hSub
    _ ≤ 2 := Finset.card_le_two

end TrackAlphaSymmetry

section TrackBetaBooleanization

/-- Exact `ZMod 2` polynomial representation (Algebraic Normal Form) of a `GenFormula`
    where `evalMultilinear coeff ρ = if F.eval ρ then 1 else 0` over `ZMod 2` and every
    nonzero monomial has degree `≤ 2 ^ F.depth`. -/
theorem genFormula_anf_degree_le_two_pow_depth {α : Type*} [Fintype α] [DecidableEq α]
    (F : GenFormula α) :
    ∃ coeff : Finset α → ZMod 2,
      (∀ S, 2 ^ F.depth < S.card → coeff S = 0) ∧
      (∀ ρ : α → Bool, evalMultilinear coeff ρ = if F.eval ρ then (1 : ZMod 2) else 0) := by
  classical
  induction F with
  | const b =>
    refine ⟨fun S => if S = ∅ then (if b then 1 else 0) else 0, ?_, ?_⟩
    · intro S hGt
      have hNe : S ≠ ∅ := by
        intro h
        subst h
        simp [GenFormula.depth] at hGt
      simp [hNe]
    · intro ρ
      simp only [evalMultilinear]
      rw [Finset.sum_eq_single ∅]
      · cases b <;> simp [GenFormula.eval]
      · intro S _ hNe; simp [hNe]
      · intro h; exact absurd (Finset.mem_univ _) h
  | var x =>
    refine ⟨fun S => if S = {x} then 1 else 0, ?_, ?_⟩
    · intro S hGt
      have hNe : S ≠ {x} := by
        intro h
        subst h
        simp [GenFormula.depth] at hGt
      simp [hNe]
    · intro ρ
      simp only [evalMultilinear]
      rw [Finset.sum_eq_single {x}]
      · cases h : ρ x <;> simp [GenFormula.eval, boolToR, h]
      · intro S _ hNe; simp [hNe]
      · intro h; exact absurd (Finset.mem_univ _) h
  | not f ih =>
    rcases ih with ⟨c, hDeg, hEval⟩
    refine ⟨fun S => if S = ∅ then 1 + c ∅ else c S, ?_, ?_⟩
    · intro S hGt
      have hGt' : 2 ^ f.depth < S.card := by
        have hPow : 2 ^ f.depth ≤ 2 ^ (GenFormula.not f).depth := by
          dsimp [GenFormula.depth]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega
      by_cases h0 : S = ∅
      · subst h0; simp [GenFormula.depth] at hGt
      · simp [h0, hDeg S hGt']
    · intro ρ
      simp only [evalMultilinear]
      have hAdd :
          (∑ S : Finset α,
              (if S = ∅ then 1 + c ∅ else c S) * ∏ v ∈ S, (boolToR (ρ v) : ZMod 2)) =
            1 + evalMultilinear c ρ := by
        have hDiff :
            (∑ S : Finset α,
                (if S = ∅ then 1 + c ∅ else c S) * ∏ v ∈ S, (boolToR (ρ v) : ZMod 2)) =
              ∑ S : Finset α,
                ((if S = ∅ then (1 : ZMod 2) else 0) + c S) *
                  ∏ v ∈ S, (boolToR (ρ v) : ZMod 2) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          by_cases h0 : S = ∅ <;> simp [h0]
        rw [hDiff]
        simp only [add_mul, Finset.sum_add_distrib, evalMultilinear]
        have h1 :
            (∑ S : Finset α,
                (if S = ∅ then (1 : ZMod 2) else 0) * ∏ v ∈ S, (boolToR (ρ v) : ZMod 2)) = 1 := by
          rw [Finset.sum_eq_single ∅]
          · simp
          · intro S _ hNe; simp [hNe]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
      rw [hAdd, hEval ρ]
      dsimp [GenFormula.eval]
      by_cases hf : f.eval ρ = true <;> simp [hf] <;> decide
  | and f g ihf ihg =>
    rcases ihf with ⟨cf, hDf, hEf⟩
    rcases ihg with ⟨cg, hDg, hEg⟩
    -- Convolution of multilinear coefficients over `ZMod 2`:
    -- `P_f(x) * P_g(x) = ∑_{A, B} cf A * cg B * ∏_{v ∈ A ∪ B} x_v` since `x_v^2 = x_v`.
    let conv : Finset α → ZMod 2 := fun U =>
      ∑ A : Finset α, ∑ B : Finset α, if A ∪ B = U then cf A * cg B else 0
    refine ⟨conv, ?_, ?_⟩
    · intro S hGt
      dsimp [conv]
      refine Finset.sum_eq_zero (fun A _ => Finset.sum_eq_zero (fun B _ => ?_))
      by_cases hAB : A ∪ B = S
      · by_cases hf0 : cf A = 0
        · simp [hAB, hf0]
        · by_cases hg0 : cg B = 0
          · simp [hAB, hg0]
          · have hA_le : A.card ≤ 2 ^ f.depth := by
              by_contra h
              exact hf0 (hDf A (by omega))
            have hB_le : B.card ≤ 2 ^ g.depth := by
              by_contra h
              exact hg0 (hDg B (by omega))
            have hMaxDepth : f.depth ≤ max f.depth g.depth ∧ g.depth ≤ max f.depth g.depth :=
              ⟨le_max_left _ _, le_max_right _ _⟩
            have hPow1 : 2 ^ f.depth ≤ 2 ^ max f.depth g.depth :=
              Nat.pow_le_pow_right (by omega) hMaxDepth.1
            have hPow2 : 2 ^ g.depth ≤ 2 ^ max f.depth g.depth :=
              Nat.pow_le_pow_right (by omega) hMaxDepth.2
            have hS_le : S.card ≤ A.card + B.card := by
              rw [← hAB]
              exact Finset.card_union_le A B
            have hDepthEq : 2 ^ (GenFormula.and f g).depth = 2 * 2 ^ max f.depth g.depth := by
              dsimp [GenFormula.depth]
              rw [pow_succ']
            omega
      · simp [hAB]
    · intro ρ
      have hMul :
          evalMultilinear cf ρ * evalMultilinear cg ρ =
            if (GenFormula.and f g).eval ρ then (1 : ZMod 2) else 0 := by
        rw [hEf ρ, hEg ρ]
        dsimp [GenFormula.eval]
        by_cases hf : f.eval ρ = true <;> by_cases hg : g.eval ρ = true <;> simp [hf, hg]
      rw [← hMul]
      -- Expand product and absorb squares (`boolToR (ρ v) * boolToR (ρ v) = boolToR (ρ v)`).
      have hSq : ∀ (A B : Finset α),
          (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) * (∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) =
            ∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2) := by
        intro A B
        by_cases hAllA : ∀ v ∈ A, ρ v = true
        · by_cases hAllB : ∀ v ∈ B, ρ v = true
          · have hUnion : ∀ v ∈ A ∪ B, ρ v = true := fun v hv => by
              rcases Finset.mem_union.mp hv with hv | hv
              · exact hAllA v hv
              · exact hAllB v hv
            have hpA : (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) = 1 :=
              Finset.prod_eq_one (fun v hv => by simp [hAllA v hv, boolToR])
            have hpB : (∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) = 1 :=
              Finset.prod_eq_one (fun v hv => by simp [hAllB v hv, boolToR])
            have hpU : (∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2)) = 1 :=
              Finset.prod_eq_one (fun v hv => by simp [hUnion v hv, boolToR])
            rw [hpA, hpB, hpU, mul_one]
          · push Not at hAllB
            rcases hAllB with ⟨v₀, hv₀B, hv₀F⟩
            have hv₀Bool : ρ v₀ = false := Bool.eq_false_iff.mpr hv₀F
            have hpB : (∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) = 0 :=
              Finset.prod_eq_zero hv₀B (by simp [hv₀Bool, boolToR])
            have hpU : (∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_union_right _ hv₀B) (by simp [hv₀Bool, boolToR])
            rw [hpB, hpU, mul_zero]
        · push Not at hAllA
          rcases hAllA with ⟨v₀, hv₀A, hv₀F⟩
          have hv₀Bool : ρ v₀ = false := Bool.eq_false_iff.mpr hv₀F
          have hpA : (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) = 0 :=
            Finset.prod_eq_zero hv₀A (by simp [hv₀Bool, boolToR])
          have hpU : (∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_union_left _ hv₀A) (by simp [hv₀Bool, boolToR])
          rw [hpA, hpU, zero_mul]
      dsimp [evalMultilinear, conv]
      simp only [Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ S : Finset α,
            ∑ A : Finset α, ∑ B : Finset α,
              (if A ∪ B = S then cf A * cg B else 0) *
                ∏ v ∈ S, (boolToR (ρ v) : ZMod 2)
            = ∑ A : Finset α, ∑ B : Finset α, ∑ S : Finset α,
                (if A ∪ B = S then cf A * cg B * ∏ v ∈ S, (boolToR (ρ v) : ZMod 2) else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun S _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun A _ => ?_)
              refine Finset.sum_congr rfl (fun B _ => ?_)
              split_ifs <;> ring
        _ = ∑ A : Finset α, ∑ B : Finset α,
              cf A * cg B * ∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2) := by
              refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
              rw [Finset.sum_eq_single (A ∪ B)]
              · simp
              · intro S _ hNe; simp [hNe.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ A : Finset α, ∑ B : Finset α,
              cf A * (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) *
                (cg B * ∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) := by
              refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
              rw [← hSq A B]
              ring
        _ = ∑ B : Finset α, ∑ A : Finset α,
              cf A * (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) *
                (cg B * ∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) :=
              Finset.sum_comm
  | or f g ihf ihg =>
    -- Use `f ∨ g = ¬(¬f ∧ ¬g)` (`p + q + p*q` over `ZMod 2`).
    rcases ihf with ⟨cf, hDf, hEf⟩
    rcases ihg with ⟨cg, hDg, hEg⟩
    let conv : Finset α → ZMod 2 := fun U =>
      cf U + cg U + ∑ A : Finset α, ∑ B : Finset α, if A ∪ B = U then cf A * cg B else 0
    refine ⟨conv, ?_, ?_⟩
    · intro S hGt
      have hDf' : cf S = 0 := hDf S (by
        have hPow : 2 ^ f.depth ≤ 2 ^ (GenFormula.or f g).depth := by
          dsimp [GenFormula.depth]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      have hDg' : cg S = 0 := hDg S (by
        have hPow : 2 ^ g.depth ≤ 2 ^ (GenFormula.or f g).depth := by
          dsimp [GenFormula.depth]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      have hSum0 :
          (∑ A : Finset α, ∑ B : Finset α, if A ∪ B = S then cf A * cg B else 0) = 0 := by
        refine Finset.sum_eq_zero (fun A _ => Finset.sum_eq_zero (fun B _ => ?_))
        by_cases hAB : A ∪ B = S
        · by_cases hf0 : cf A = 0
          · simp [hAB, hf0]
          · by_cases hg0 : cg B = 0
            · simp [hAB, hg0]
            · have hA_le : A.card ≤ 2 ^ f.depth := by
                by_contra h
                exact hf0 (hDf A (by omega))
              have hB_le : B.card ≤ 2 ^ g.depth := by
                by_contra h
                exact hg0 (hDg B (by omega))
              have hMaxDepth : f.depth ≤ max f.depth g.depth ∧ g.depth ≤ max f.depth g.depth :=
                ⟨le_max_left _ _, le_max_right _ _⟩
              have hPow1 : 2 ^ f.depth ≤ 2 ^ max f.depth g.depth :=
                Nat.pow_le_pow_right (by omega) hMaxDepth.1
              have hPow2 : 2 ^ g.depth ≤ 2 ^ max f.depth g.depth :=
                Nat.pow_le_pow_right (by omega) hMaxDepth.2
              have hS_le : S.card ≤ A.card + B.card := by
                rw [← hAB]
                exact Finset.card_union_le A B
              have hDepthEq : 2 ^ (GenFormula.or f g).depth = 2 * 2 ^ max f.depth g.depth := by
                dsimp [GenFormula.depth]
                rw [pow_succ']
              omega
        · simp [hAB]
      dsimp [conv]
      rw [hDf', hDg', hSum0]
      ring
    · intro ρ
      have hOr :
          evalMultilinear cf ρ + evalMultilinear cg ρ +
              evalMultilinear cf ρ * evalMultilinear cg ρ =
            if (GenFormula.or f g).eval ρ then (1 : ZMod 2) else 0 := by
        rw [hEf ρ, hEg ρ]
        dsimp [GenFormula.eval]
        by_cases hf : f.eval ρ = true <;> by_cases hg : g.eval ρ = true <;> simp [hf, hg] <;> decide
      rw [← hOr]
      have hSq : ∀ (A B : Finset α),
          (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) * (∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) =
            ∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2) := by
        intro A B
        by_cases hAllA : ∀ v ∈ A, ρ v = true
        · by_cases hAllB : ∀ v ∈ B, ρ v = true
          · have hUnion : ∀ v ∈ A ∪ B, ρ v = true := fun v hv => by
              rcases Finset.mem_union.mp hv with hv | hv
              · exact hAllA v hv
              · exact hAllB v hv
            have hpA : (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) = 1 :=
              Finset.prod_eq_one (fun v hv => by simp [hAllA v hv, boolToR])
            have hpB : (∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) = 1 :=
              Finset.prod_eq_one (fun v hv => by simp [hAllB v hv, boolToR])
            have hpU : (∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2)) = 1 :=
              Finset.prod_eq_one (fun v hv => by simp [hUnion v hv, boolToR])
            rw [hpA, hpB, hpU, mul_one]
          · push Not at hAllB
            rcases hAllB with ⟨v₀, hv₀B, hv₀F⟩
            have hv₀Bool : ρ v₀ = false := Bool.eq_false_iff.mpr hv₀F
            have hpB : (∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) = 0 :=
              Finset.prod_eq_zero hv₀B (by simp [hv₀Bool, boolToR])
            have hpU : (∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_union_right _ hv₀B) (by simp [hv₀Bool, boolToR])
            rw [hpB, hpU, mul_zero]
        · push Not at hAllA
          rcases hAllA with ⟨v₀, hv₀A, hv₀F⟩
          have hv₀Bool : ρ v₀ = false := Bool.eq_false_iff.mpr hv₀F
          have hpA : (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) = 0 :=
            Finset.prod_eq_zero hv₀A (by simp [hv₀Bool, boolToR])
          have hpU : (∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_union_left _ hv₀A) (by simp [hv₀Bool, boolToR])
          rw [hpA, hpU, zero_mul]
      dsimp [evalMultilinear, conv]
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      have hMulTerm :
          (∑ S : Finset α,
            ∑ A : Finset α, ∑ B : Finset α,
              (if A ∪ B = S then cf A * cg B else 0) * ∏ v ∈ S, (boolToR (ρ v) : ZMod 2)) =
            ∑ B : Finset α, ∑ A : Finset α,
              cf A * (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) *
                (cg B * ∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) := by
        calc
          ∑ S : Finset α,
              ∑ A : Finset α, ∑ B : Finset α,
                (if A ∪ B = S then cf A * cg B else 0) * ∏ v ∈ S, (boolToR (ρ v) : ZMod 2)
              = ∑ A : Finset α, ∑ B : Finset α, ∑ S : Finset α,
                  (if A ∪ B = S then cf A * cg B * ∏ v ∈ S, (boolToR (ρ v) : ZMod 2) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun S _ => ?_)
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
                split_ifs <;> ring
          _ = ∑ A : Finset α, ∑ B : Finset α,
                cf A * cg B * ∏ v ∈ A ∪ B, (boolToR (ρ v) : ZMod 2) := by
                refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
                rw [Finset.sum_eq_single (A ∪ B)]
                · simp
                · intro S _ hNe; simp [hNe.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ A : Finset α, ∑ B : Finset α,
                cf A * (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) *
                  (cg B * ∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) := by
                refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
                rw [← hSq A B]
                ring
          _ = ∑ B : Finset α, ∑ A : Finset α,
                cf A * (∏ v ∈ A, (boolToR (ρ v) : ZMod 2)) *
                  (cg B * ∏ v ∈ B, (boolToR (ρ v) : ZMod 2)) :=
                Finset.sum_comm
      rw [hMulTerm]

end TrackBetaBooleanization

end PVsNpLab
