module

public import Collision.CubeRootHellinger
public import Collision.CubeRootResolvent
public import Collision.CubeRootSupport
import Mathlib.Tactic

/-! # Changing one partner through a midpoint

We use an inverse on the support of the square root of the midpoint.
Both summands vanish on the complementary subspace, so the construction
also applies to singular matrices and to summands with different supports.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
variable {P Q M W : Matrix I I ℂ}

/-- The same fair-coin average used in the definition of `coinInfo`. -/
def coinMiddle (P Q : Matrix I I ℂ) : Matrix I I ℂ :=
  𝔼 b : Bool, if b then P else Q

omit [Fintype I] [DecidableEq I] in
theorem coinMiddle_twice (P Q : Matrix I I ℂ) : coinMiddle P Q + coinMiddle P Q = P + Q := by
  rw [coinMiddle, Finset.expect, Fintype.sum_bool, card_univ, Fintype.card_bool, ← add_smul]
  norm_num

omit [Fintype I] [DecidableEq I] in
theorem coinMiddle_psd (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    (coinMiddle P Q).PosSemidef :=
  pos_expect _ fun b => by cases b <;> simp [hP, hQ]

omit [DecidableEq I] in
private theorem mul_order (h : P ≤ Q) (D : Matrix I I ℂ) :
    D * P * Dᴴ ≤ D * Q * Dᴴ := by
  have he := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same D
  rwa [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] at he

/-- Every summand of a positive decomposition is supported on the support
of its sum. Here the projection is expressed using a support inverse. -/
theorem midpoint_support (hP : P.PosSemidef) (hM : M.PosSemidef) (h : P ≤ M + M)
    (hinv : CFC.sqrt M * W * CFC.sqrt M = CFC.sqrt M) :
    CFC.sqrt M * W * CFC.sqrt P = CFC.sqrt P := by
  let D := CFC.sqrt M * W - 1
  have hD : D * M = 0 := by
    have hd : D * CFC.sqrt M = 0 := by
      unfold D
      rw [Matrix.sub_mul, Matrix.one_mul, hinv, sub_self]
    calc
      _ = D * (CFC.sqrt M * CFC.sqrt M) := by rw [CFC.sqrt_mul_sqrt_self _ hM.nonneg]
      _ = 0 := by rw [← Matrix.mul_assoc, hd, Matrix.zero_mul]
  have hz := mul_order h D
  rw [Matrix.mul_add, hD, add_zero, Matrix.zero_mul] at hz
  have hC : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg _).isSelfAdjoint
  have he : D * CFC.sqrt P * (D * CFC.sqrt P)ᴴ = 0 := by
    rw [conjTranspose_mul, hC, ← Matrix.mul_assoc, Matrix.mul_assoc D,
      CFC.sqrt_mul_sqrt_self _ hP.nonneg]
    exact le_antisymm hz (hP.mul_mul_conjTranspose_same _).nonneg
  have he' : D * CFC.sqrt P = 0 :=
    trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [he, Matrix.trace_zero])
  unfold D at he'
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at he'

omit [DecidableEq I] in
private theorem real_sq (x : I → ℂ) : (star x ⬝ᵥ x).re = mass x := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, mass]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem two_bound (A : Matrix I I ℂ) (h : Aᴴ * A ≤ 1 + 1) (x : I → ℂ) :
    mass (A *ᵥ x) ≤ 2 * mass x := by
  have hz := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x)).1
  have he : star x ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [dotProduct_mulVec, star_mulVec]
  rw [sub_mulVec, add_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_add,
    he, Complex.sub_re, Complex.add_re, real_sq, real_sq] at hz
  rwa [two_mul, ← sub_nonneg]

/-- Either summand gives a squared operator bound of two. -/
theorem midpoint_mass (hP : P.PosSemidef) (h : P ≤ M + M)
    (hW : Wᴴ = W) (hle : W * M * Wᴴ ≤ 1) (x : I → ℂ) :
    mass ((CFC.sqrt P * W) *ᵥ x) ≤ 2 * mass x := by
  apply two_bound
  have hC : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hz := mul_order h W
  rw [Matrix.mul_add, Matrix.add_mul] at hz
  have he := hz.trans (add_le_add hle hle)
  rw [conjTranspose_mul, hC, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ,
    CFC.sqrt_mul_sqrt_self _ hP.nonneg, hW]
  rwa [hW] at he

private theorem subtract_one (Z : Matrix I I ℂ) (x : I → ℂ)
    (h : mass (Z *ᵥ x) ≤ 2 * mass x) : mass ((Z - 1) *ᵥ x) ≤ 9 * mass x := by
  rw [sub_mulVec, one_mulVec]
  calc
    _ ≤ 2 * mass (Z *ᵥ x) + 2 * mass x := by
      simp only [mass, Pi.sub_apply, Finset.mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ((Z *ᵥ x) i) (x i)) 2
      nlinarith only [he, sq_nonneg (‖(Z *ᵥ x) i‖ - ‖x i‖)]
    _ ≤ _ := by linarith only [h, Resolvent.mass_nonneg x]

/-- The map in (maps) for the summand `Q`, using a support inverse `W` of
the square root of the midpoint. -/
def midpointChange (Q W : Matrix I I ℂ) := CFC.sqrt Q * W - 1

/-- Operator norm, energy, and the exact factorization of the change.
The hypotheses hold for the spectral reciprocal, also at eigenvalue zero. -/
theorem midpoint_explicit (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (hW : Wᴴ = W) (hcomm : CFC.sqrt (coinMiddle P Q) * W = W * CFC.sqrt (coinMiddle P Q))
    (hinv : CFC.sqrt (coinMiddle P Q) * W * CFC.sqrt (coinMiddle P Q) =
      CFC.sqrt (coinMiddle P Q)) :
    let C := CFC.sqrt P
    let U := midpointChange Q W
    (∀ x, mass (U *ᵥ x) ≤ 9 * mass x) ∧ hs (U * C) ≤ 4 * coinInfo P Q ∧
      U * C = (CFC.sqrt Q - CFC.sqrt (coinMiddle P Q)) * (W * C) := by
  let M := coinMiddle P Q
  have hM : M.PosSemidef := coinMiddle_psd hP hQ
  have hC : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hle := support_le_one hC hW hcomm hinv
  rw [CFC.sqrt_mul_sqrt_self _ hM.nonneg] at hle
  have hp : P ≤ M + M := (le_add_of_nonneg_right hQ.nonneg).trans_eq (coinMiddle_twice P Q).symm
  have hq : Q ≤ M + M := (le_add_of_nonneg_left hP.nonneg).trans_eq (coinMiddle_twice P Q).symm
  have he : midpointChange Q W * CFC.sqrt P =
      (CFC.sqrt Q - CFC.sqrt M) * (W * CFC.sqrt P) := by
    rw [midpointChange, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.sub_mul,
      midpoint_support hP hM hp hinv]
  refine ⟨fun x => subtract_one _ x (midpoint_mass hQ hq hW hle x), ?_, he⟩
  have hA : (CFC.sqrt P)ᴴ = CFC.sqrt P := (CFC.sqrt_nonneg _).isSelfAdjoint
  have ha (x : I → ℂ) : mass ((W * CFC.sqrt P)ᴴ *ᵥ x) ≤ 2 * mass x := by
    rw [conjTranspose_mul, hA, hW]
    exact midpoint_mass hP hp hW hle x
  have hh : hs (CFC.sqrt P - CFC.sqrt M) + hs (CFC.sqrt Q - CFC.sqrt M) ≤
      2 * coinInfo P Q := hellinger_pair hP hQ
  have hn : 0 ≤ hs (CFC.sqrt P - CFC.sqrt M) :=
    sum_nonneg fun _ _ => Resolvent.mass_nonneg _
  rw [he]
  exact (Resolvent.hs_right ha _).trans (by linarith only [hh, hn])

/-- One feasible change of the work state. The right factor acts on the
columns of the changed message `Y`, which can be rectangular. -/
theorem midpoint_map (hP : P.PosSemidef) (Y : Matrix I L ℂ) :
    let C := CFC.sqrt P
    ∃ U : Matrix I I ℂ, (∀ x, mass (U *ᵥ x) ≤ 9 * mass x) ∧
      hs (U * C) ≤ 4 * coinInfo P (Y * Yᴴ) ∧ (∃ D, (1 + U) * C = Y * D) := by
  let Q := Y * Yᴴ
  have hQ : Q.PosSemidef := posSemidef_self_mul_conjTranspose Y
  have hC : (CFC.sqrt (coinMiddle P Q))ᴴ = CFC.sqrt (coinMiddle P Q) :=
    (CFC.sqrt_nonneg _).isSelfAdjoint
  obtain ⟨W, hW, hcomm, hinv⟩ := support_inverse hC
  obtain ⟨hcap, henergy, _⟩ := midpoint_explicit hP hQ hW hcomm hinv
  obtain ⟨V, _, hV, _⟩ := polar_factor Y
  refine ⟨midpointChange Q W, hcap, henergy, Vᴴ * W * CFC.sqrt P, ?_⟩
  change CFC.sqrt Q = Y * Vᴴ at hV
  rw [midpointChange, add_sub_cancel, hV, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

end
end Collision.CubeRoot
