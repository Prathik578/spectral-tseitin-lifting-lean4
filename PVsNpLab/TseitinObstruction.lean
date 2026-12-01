import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Tseitin UNSAT Parity Obstruction

General Mathlib formalization of Tseitin's UNSAT parity theorem on any finite
`SimpleGraph V`: if the total vertex charge in `ZMod 2` is nonzero, there is no
symmetric edge assignment matching every vertex's parity.
-/

namespace PVsNpLab

section Tseitin

variable {V : Type*} [Fintype V]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

/-- Double sum of a symmetric `ZMod 2`-valued function over all adjacent pairs
    `G.Adj v u` cancels to `0` in `ZMod 2` via the `Prod.swap` involution. -/
theorem sum_adj_zmod2_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ZMod 2) (hw : ∀ u v, w u v = w v u) :
    (∑ v : V, ∑ u ∈ G.neighborFinset v, w v u) = 0 := by
  have hfilter :
      ∀ v : V,
        (∑ u ∈ G.neighborFinset v, w v u) =
        ∑ u : V, if G.Adj v u then w v u else 0 := by
    intro v
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hfilter]
  have hprod :
      (∑ v : V, ∑ u : V, if G.Adj v u then w v u else 0) =
      ∑ p : V × V, if G.Adj p.1 p.2 then w p.1 p.2 else 0 := by
    rw [← Finset.sum_product']
    rfl
  rw [hprod]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p _
    by_cases hadj : G.Adj p.1 p.2
    · have hadj' : G.Adj p.2 p.1 := (G.adj_comm p.1 p.2).mp hadj
      simp [hadj, hadj', hw p.1 p.2, zmod2_add_self]
    · have hadj' : ¬ G.Adj p.2 p.1 := fun h => hadj ((G.adj_comm p.2 p.1).mp h)
      simp [hadj, hadj']
  · intro p _ hne
    by_cases hadj : G.Adj p.1 p.2
    · intro hswap
      have heq : p.2 = p.1 := congrArg Prod.fst hswap
      exact G.ne_of_adj hadj heq.symm
    · exfalso
      apply hne
      simp [hadj]
  · intro _ _
    exact Finset.mem_univ _
  · intro _ _
    rfl

/-- Tseitin Unsatisfiability Theorem on any finite simple graph `G`:
    if the total vertex charge in `ZMod 2` is nonzero (`∑ v, charge v ≠ 0`),
    there is no symmetric edge assignment matching every vertex's parity. -/
theorem tseitin_unsat_of_odd_charge (G : SimpleGraph V) [DecidableRel G.Adj]
    (charge : V → ZMod 2) (hOdd : (∑ v : V, charge v) ≠ 0) :
    ¬ ∃ w : V → V → ZMod 2,
        (∀ u v, w u v = w v u) ∧
        (∀ v : V, (∑ u ∈ G.neighborFinset v, w v u) = charge v) := by
  rintro ⟨w, hw, hsat⟩
  apply hOdd
  calc
    (∑ v : V, charge v)
        = ∑ v : V, ∑ u ∈ G.neighborFinset v, w v u := by
          refine Finset.sum_congr rfl (fun v _ => (hsat v).symm)
    _ = 0 := sum_adj_zmod2_eq_zero G w hw

end Tseitin

end PVsNpLab
