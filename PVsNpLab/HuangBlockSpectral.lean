import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Huang Block-Matrix Spectral Squaring

General `n`-dimensional Mathlib formalization of Huang's (2019) signed-block
matrix squaring and symmetry preservation over any `[CommRing R]`.
-/

namespace PVsNpLab

open Matrix

section HuangBlock

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Huang's recursive signed block-matrix lift `[[A, I], [I, -A]]` on `α ⊕ α`. -/
def huangLift (A : Matrix α α R) : Matrix (α ⊕ α) (α ⊕ α) R :=
  Matrix.fromBlocks A (1 : Matrix α α R) (1 : Matrix α α R) (-A)

/-- General inductive spectral-squaring step (Huang 2019):
    if `A * A = c • 1`, then `(huangLift A) * (huangLift A) = (c + 1) • 1`. -/
theorem huangLift_sq [Fintype α] {A : Matrix α α R} {c : R}
    (hA : A * A = c • (1 : Matrix α α R)) :
    huangLift A * huangLift A = (c + 1) • (1 : Matrix (α ⊕ α) (α ⊕ α) R) := by
  unfold huangLift
  rw [Matrix.fromBlocks_multiply]
  have h11 : A * A + (1 : Matrix α α R) * 1 = (c + 1) • (1 : Matrix α α R) := by
    rw [hA, Matrix.one_mul, add_smul, one_smul]
  have h12 : A * (1 : Matrix α α R) + (1 : Matrix α α R) * (-A) = 0 := by simp
  have h21 : (1 : Matrix α α R) * A + (-A) * (1 : Matrix α α R) = 0 := by simp
  have h22 : (1 : Matrix α α R) * 1 + (-A) * (-A) = (c + 1) • (1 : Matrix α α R) := by
    rw [Matrix.one_mul, neg_mul_neg, hA, add_comm, add_smul, one_smul]
  rw [h11, h12, h21, h22]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- Symmetry preservation under Huang's recursive block lift. -/
theorem huangLift_transpose {A : Matrix α α R} (hSymm : Aᵀ = A) :
    (huangLift A)ᵀ = huangLift A := by
  unfold huangLift
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg, hSymm]

end HuangBlock

end PVsNpLab
