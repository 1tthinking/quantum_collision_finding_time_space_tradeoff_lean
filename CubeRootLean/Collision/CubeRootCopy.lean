module

public import Collision.CubeRootPinching
public import QuantumInfo.ForMathlib.Matrix
import Mathlib.Analysis.Matrix.Order

/-! # Coherently copying a sector label

The map on amplitudes sends each row `i` to `(i, g i)`. The copy preserves
the column Gram matrix, hence also entropy. Tracing out the copy deletes
exactly the entries connecting distinct sectors.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
noncomputable section

variable {R J I : Type} [DecidableEq J] (g : R → J)

def sectorCopy (P : Matrix R R ℂ) : Matrix (R × J) (R × J) ℂ :=
  Matrix.of fun a b => if g a.1 = a.2 ∧ g b.1 = b.2 then P a.1 b.1 else 0

theorem sectorCopy_expect [Fintype I] (A : I → Matrix R R ℂ) :
    (𝔼 i, sectorCopy g (A i)) = sectorCopy g (𝔼 i, A i) := by
  ext a b
  have h := map_expect ((Matrix.entryLinearMap ℂ ℂ a b).restrictScalars ℚ≥0)
    (fun i => sectorCopy g (A i)) univ
  refine h.trans ?_
  change (𝔼 i, sectorCopy g (A i) a b) = sectorCopy g (𝔼 i, A i) a b
  simp only [sectorCopy, Matrix.of_apply]
  by_cases hab : g a.1 = a.2 ∧ g b.1 = b.2
  · simp only [hab]
    exact (map_expect ((Matrix.entryLinearMap ℂ ℂ a.1 b.1).restrictScalars ℚ≥0)
      A univ).symm
  · simp [hab]

variable [Fintype J]

theorem sectorCopy_traceRight (P : Matrix R R ℂ) :
    (sectorCopy g P).traceRight = pinch g P := by
  ext i k
  simp only [traceRight, sectorCopy, Matrix.of_apply, pinch]
  rw [sum_eq_single (g i)]
  · simp [eq_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

variable [Fintype R]

theorem sectorCopy_trace (P : Matrix R R ℂ) : (sectorCopy g P).trace = P.trace := by
  rw [← Matrix.traceRight_trace, sectorCopy_traceRight, pinch_trace]

private def copyRows (M : Matrix R R ℂ) : Matrix (R × J) R ℂ :=
  Matrix.of fun a i => if g a.1 = a.2 then M a.1 i else 0

omit [Fintype J] in
private theorem copyRows_left (M : Matrix R R ℂ) :
    copyRows g M * (copyRows g M)ᴴ = sectorCopy g (M * Mᴴ) := by
  ext a b
  by_cases ha : g a.1 = a.2 <;> by_cases hb : g b.1 = b.2 <;>
    simp [Matrix.mul_apply, copyRows, sectorCopy, ha, hb]

private theorem copyRows_right (M : Matrix R R ℂ) :
    (copyRows g M)ᴴ * copyRows g M = Mᴴ * M := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (g a)]
  · simp [copyRows]
  · intro j _ hj
    simp [copyRows, Ne.symm hj]
  · simp

variable [DecidableEq R] {P : Matrix R R ℂ}

omit [Fintype J] in
theorem sectorCopy_pos (hP : P.PosSemidef) : (sectorCopy g P).PosSemidef := by
  obtain ⟨M, he⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hP.nonneg
  change P = M * Mᴴ at he
  rw [he, ← copyRows_left]
  exact posSemidef_self_mul_conjTranspose _

theorem sectorCopy_entropy (hP : P.PosSemidef) :
    entropy (sectorCopy g P) = entropy P := by
  obtain ⟨M, he⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hP.nonneg
  change P = M * Mᴴ at he
  rw [he, ← copyRows_left, entropy_gram, copyRows_right, ← entropy_gram]

end
end Collision.CubeRoot
