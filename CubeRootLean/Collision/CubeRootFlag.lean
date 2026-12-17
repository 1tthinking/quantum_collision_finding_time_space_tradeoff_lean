module

public import Collision.CubeRootEntropy

/-! # An explicit failure outcome

Put the missing mass of a work state in a one-dimensional block.
The resulting state has trace one, commutes with uniform mixing and
has entropy increased by exactly the failure term in the scalar entropy.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Matrix
open scoped ComplexOrder BigOperators
noncomputable section

variable {R I : Type} [Fintype R]

/-- The extra coordinate records unreported failure. -/
def withFailure (P : Matrix R R ℂ) : Matrix (Option R) (Option R) ℂ :=
  Matrix.of fun i k => match i, k with
    | none, none => 1 - P.trace
    | some j, some l => P j l
    | _, _ => 0

theorem withFailure_trace (P : Matrix R R ℂ) : (withFailure P).trace = 1 := by
  rw [trace, Fintype.sum_option]
  change 1 - P.trace + P.trace = 1
  exact sub_add_cancel ..

variable {P : Matrix R R ℂ}

theorem withFailure_pos (hp : P.PosSemidef) (ht : P.trace.re ≤ 1) :
    (withFailure P).PosSemidef := by
  have hf : 0 ≤ 1 - P.trace := sub_nonneg.mpr (Complex.le_def.mpr
    ⟨ht, (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm⟩)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · refine Matrix.IsHermitian.ext fun i k => ?_
    cases i <;> cases k
    · exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hf).2.symm
    · exact star_zero _
    · exact star_zero _
    · exact hp.isHermitian.apply _ _
  intro x
  have he : star x ⬝ᵥ (withFailure P) *ᵥ x =
      (star (x none) * x none) * (1 - P.trace) +
      star (fun i => x (some i)) ⬝ᵥ P *ᵥ (fun i => x (some i)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_option, withFailure,
      Matrix.of_apply, zero_mul, sum_const_zero, add_zero, zero_add]
    rw [mul_comm (1 - P.trace), ← mul_assoc]
  rw [he]
  exact add_nonneg (mul_nonneg (star_mul_self_nonneg _) hf)
    (hp.dotProduct_mulVec_nonneg _)

theorem withFailure_expect [Fintype I] [Nonempty I] (A : I → Matrix R R ℂ) :
    (𝔼 i, withFailure (A i)) = withFailure (𝔼 i, A i) := by
  have he {K : Type} (M : I → Matrix K K ℂ) (u v : K) :
      (𝔼 i, M i) u v = 𝔼 i, M i u v :=
    map_expect (Matrix.entryLinearMap ℚ≥0 ℂ u v) M univ
  have ht : (𝔼 i, A i).trace = 𝔼 i, (A i).trace :=
    map_expect (Matrix.traceLinearMap R ℚ≥0 ℂ) A univ
  ext u v
  rw [he]
  cases u <;> cases v <;> simp [withFailure, he, ht, expect_sub_distrib]

variable [DecidableEq R]

private theorem failure_charpoly (P : Matrix R R ℂ) :
    (withFailure P).charpoly = P.charpoly * (Polynomial.X - Polynomial.C (1 - P.trace)) := by
  let e : (R ⊕ Unit) ≃ Option R := (Equiv.optionEquivSumPUnit R).symm
  let A := Matrix.diagonal fun _ : Unit => 1 - P.trace
  have he : withFailure P = Matrix.reindex e e (Matrix.fromBlocks P 0 0 A) := by
    ext i j
    cases i <;> cases j <;> simp [withFailure, e, Matrix.reindex_apply, A]
  rw [he, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  simp [A, Matrix.charpoly_diagonal]

private theorem entropy_of_roots (hP : P.IsHermitian) :
    entropy P = (P.charpoly.roots.map fun z : ℂ => negMulLog z.re).sum := by
  rw [entropy_spectrum hP, hP.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map]

theorem withFailure_entropy_eq (hp : P.PosSemidef) (ht : P.trace.re ≤ 1) :
    entropy (withFailure P) = entropy P + negMulLog (1 - P.trace.re) := by
  rw [entropy_of_roots (withFailure_pos hp ht).isHermitian, failure_charpoly,
    Polynomial.roots_mul (mul_ne_zero P.charpoly_monic.ne_zero (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add, ← entropy_of_roots hp.isHermitian]
  simp

theorem withFailure_entropy (hp : P.PosSemidef) (ht : P.trace.re ≤ 1) :
    entropy (withFailure P) ≤ entropy P + 1 := by
  rw [withFailure_entropy_eq hp ht]
  have h := sub_nonneg.mpr ht
  exact add_le_add le_rfl ((negMulLog_le_one_sub_self h).trans (sub_le_self _ h))

end
end Collision.CubeRoot
