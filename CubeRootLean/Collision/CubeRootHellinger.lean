module

public import Collision.CubeRootChanges
public import Collision.CubeRootInformation
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! # Squared distance between square roots and the entropy gain

Work in the eigenbasis of the mixture on the left and each summand's
eigenbasis on the right. The squared overlaps give scalar probability
weights. When a mixture eigenvalue is zero, every summand eigenvalue
of positive weight is zero. No inverse of the mixture is needed.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

/-- The scalar entropy tangent at `y` leaves at least the squared distance
between the square roots. -/
theorem hellinger_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (√x - √y)^2 + negMulLog x ≤ y - x * (1 + log y) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp [sq_sqrt hy.le]
  have hp := sqrt_pos.mpr h
  have hq := sqrt_pos.mpr hy
  have hn := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hq hp)) h.le
  have he : x * (√y / √x) = √x * √y := by
    rw [← mul_div_assoc, div_eq_iff hp.ne', mul_right_comm, mul_self_sqrt hx]
  rw [log_div hq.ne' hp.ne', log_sqrt hy.le, log_sqrt hx, mul_sub x (√y / √x), he] at hn
  unfold negMulLog
  linarith only [hn, sq_sqrt hx, sq_sqrt hy.le]

variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq R]

/-- Jensen's inequality for entropy with an explicit square-root remainder,
including distributions whose mean is zero. -/
theorem hellinger_jensen (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i) {y : ℝ} (hy : ∑ i, w i * x i = y) :
    (∑ i, w i * ((√(x i) - √y)^2 + negMulLog (x i))) ≤ negMulLog y := by
  have hp (i) (_ : i ∈ univ) : 0 ≤ w i * x i := mul_nonneg (hw i) (hx i)
  rcases ((sum_nonneg hp).trans_eq hy).eq_or_lt with h|h
  · rw [← h] at hy ⊢
    rw [negMulLog_zero]
    apply le_of_eq
    refine sum_eq_zero fun i hi => ?_
    rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hp).mp hy i hi) with hz | hz <;> simp [hz]
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hellinger_scalar (hx i) h) (hw i)).trans
  simp only [mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, hy, h1, one_mul, negMulLog]
  exact le_of_eq (by ring)

section Basis

omit [DecidableEq R] in
theorem hs_trace (A : Matrix R I ℂ) : hs A = (A * Aᴴ).trace.re := by
  simp only [hs, mass, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

/-- Hilbert–Schmidt mass is unchanged by independent row and column basis changes. -/
theorem hs_invariant (P : Matrix R R ℂ) (U V : unitaryGroup R ℂ) :
    hs (U.val * P * V.val) = hs P := by
  have hv : V.val * V.valᴴ = 1 := Unitary.coe_mul_star_self V
  have hu : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  rw [hs_trace, hs_trace, conjTranspose_mul, conjTranspose_mul,
    Matrix.mul_assoc (U.val * P), ← Matrix.mul_assoc V.val,
    hv, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc, hu, Matrix.one_mul]

variable {P M : Matrix R R ℂ}

private theorem sqrt_spec (hp : P.PosSemidef) :
    CFC.sqrt P = Unitary.conjStarAlgAut ℂ _ hp.isHermitian.eigenvectorUnitary
      (diagonal (fun j => (↑(√(hp.isHermitian.eigenvalues j)) : ℂ))) := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ P hp.nonneg, hp.isHermitian.cfc_eq,
    IsHermitian.cfc]
  congr 2
  funext j
  simp [Real.coe_sqrt, max_eq_left (hp.eigenvalues_nonneg j)]

private theorem sqrt_right (hp : P.PosSemidef) :
    CFC.sqrt P * hp.isHermitian.eigenvectorUnitary.val =
      hp.isHermitian.eigenvectorUnitary.val *
      diagonal (fun j => (↑(√(hp.isHermitian.eigenvalues j)) : ℂ)) := by
  rw [sqrt_spec hp, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
    Unitary.coe_star_mul_self, Matrix.mul_one]

private theorem sqrt_left (hp : P.PosSemidef) :
    star hp.isHermitian.eigenvectorUnitary.val * CFC.sqrt P =
      diagonal (fun j => (↑(√(hp.isHermitian.eigenvalues j)) : ℂ)) *
      star hp.isHermitian.eigenvectorUnitary.val := by
  rw [sqrt_spec hp, Unitary.conjStarAlgAut_apply, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

private def overlap (hm : M.PosSemidef) (hp : P.PosSemidef) : unitaryGroup R ℂ :=
  star hm.isHermitian.eigenvectorUnitary * hp.isHermitian.eigenvectorUnitary

/-- In the two eigenbases the matrix entries are the overlap times the
difference of the square roots of the two eigenvalues. -/
private theorem hs_eigenbases (hm : M.PosSemidef) (hp : P.PosSemidef) :
    hs (CFC.sqrt P - CFC.sqrt M) = ∑ i, ∑ j, ‖overlap hm hp i j‖^2 *
      (√(hp.isHermitian.eigenvalues j) - √(hm.isHermitian.eigenvalues i))^2 := by
  rw [← hs_invariant _ (star hm.isHermitian.eigenvectorUnitary) hp.isHermitian.eigenvectorUnitary,
    Unitary.coe_star, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (CFC.sqrt P),
    sqrt_right hp, sqrt_left hm, ← Matrix.mul_assoc, Matrix.mul_assoc (diagonal _)]
  unfold hs mass
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    mul_comm (↑(√(hm.isHermitian.eigenvalues i)) : ℂ),
    ← mul_sub, norm_mul, mul_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  rfl

private theorem row_one (U : unitaryGroup R ℂ) (i : R) :
    ∑ j, ‖U i j‖^2 = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_apply, norm_star] using cols_sum (star U) i

private theorem overlap_entropy (hm : M.PosSemidef) (hp : P.PosSemidef) :
    entropy P = ∑ i, ∑ j, ‖overlap hm hp i j‖^2 * negMulLog (hp.isHermitian.eigenvalues j) := by
  rw [sum_comm, entropy_spectrum hp.isHermitian]
  simp only [← sum_mul, cols_sum, one_mul]

private def read (U : unitaryGroup R ℂ) (i : R) : Matrix R R ℂ →ₗ[ℝ] ℝ :=
  (Complex.reLm.comp (Matrix.entryLinearMap ℝ ℂ i i)).comp
    ((Unitary.conjStarAlgAut ℂ _ U).toAlgEquiv.toLinearMap.restrictScalars ℝ)

private theorem overlap_mean (hm : M.PosSemidef) (hp : P.PosSemidef) (i : R) :
    (∑ j, ‖overlap hm hp i j‖^2 * hp.isHermitian.eigenvalues j) =
      read (star hm.isHermitian.eigenvectorUnitary) i P := by
  change _ = ((Unitary.conjStarAlgAut ℂ _ (star hm.isHermitian.eigenvectorUnitary) P) i i).re
  conv_rhs => rw [hp.isHermitian.spectral_theorem, ← Unitary.conjStarAlgAut_mul_apply]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def, mul_right_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

private theorem overlap_mixture (A : I → Matrix R R ℂ) (ha : ∀ k, (A k).PosSemidef)
    (hm : (𝔼 k, A k).PosSemidef) (i : R) :
    (𝔼 k, ∑ j, ‖overlap hm (ha k) i j‖^2 * (ha k).isHermitian.eigenvalues j) =
      hm.isHermitian.eigenvalues i := by
  simp_rw [overlap_mean]
  let U := star hm.isHermitian.eigenvectorUnitary
  have h := map_expect ((read U i).restrictScalars ℚ≥0) A univ
  refine h.symm.trans ?_
  change ((Unitary.conjStarAlgAut ℂ _ (star hm.isHermitian.eigenvectorUnitary)
    (𝔼 k, A k)) i i).re = _
  rw [hm.isHermitian.conjStarAlgAut_star_eigenvectorUnitary, Matrix.diagonal_apply_eq,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]

omit [DecidableEq R] in
private theorem row_jensen [Nonempty I] (w x : I → R → ℝ) (hw : ∀ k j, 0 ≤ w k j)
    (h1 : ∀ k, ∑ j, w k j = 1) (hx : ∀ k j, 0 ≤ x k j) {y : ℝ}
    (hy : (𝔼 k, ∑ j, w k j * x k j) = y) :
    (𝔼 k, ∑ j, w k j * ((√(x k j) - √y)^2 + negMulLog (x k j))) ≤ negMulLog y := by
  let W (p : I × R) := (Fintype.card I : ℝ)⁻¹ * w p.1 p.2
  have hn (p : I × R) : 0 ≤ W p := mul_nonneg (by positivity) (hw _ _)
  have he (f : I → R → ℝ) :
      (∑ p, W p * f p.1 p.2) = (𝔼 k, ∑ j, w k j * f k j) := by
    simp only [Fintype.sum_prod_type, W, mul_assoc, ← mul_sum, Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
  have ht : ∑ p, W p = 1 := by
    simpa only [mul_one, h1, Fintype.expect_const] using he (fun _ _ => 1)
  rw [← he (fun k j => (√(x k j) - √y)^2 + negMulLog (x k j))]
  exact hellinger_jensen W (fun p => x p.1 p.2) hn ht (fun p => hx _ _) ((he x).trans hy)

end Basis

/-- For a finite uniform mixture the entropy increase dominates the
average squared distance between the square roots of the work states
and the square root of their mixture. -/
theorem hellinger_mixture [Nonempty I] (A : I → Matrix R R ℂ) (ha : ∀ k, (A k).PosSemidef) :
    (𝔼 k, hs (CFC.sqrt (A k) - CFC.sqrt (𝔼 l, A l))) ≤
      entropy (𝔼 k, A k) - (𝔼 k, entropy (A k)) := by
  have hm := pos_expect A ha
  rw [le_sub_iff_add_le, ← expect_add_distrib, entropy_spectrum hm.isHermitian]
  simp_rw [fun k => hs_eigenbases hm (ha k), fun k => overlap_entropy hm (ha k),
    ← sum_add_distrib, ← mul_add]
  rw [expect_sum_comm]
  refine sum_le_sum fun i _ => ?_
  exact row_jensen (fun k j => ‖overlap hm (ha k) i j‖^2)
    (fun k j => (ha k).isHermitian.eigenvalues j) (fun _ _ => sq_nonneg _)
    (fun k => row_one (overlap hm (ha k)) i) (fun k => (ha k).eigenvalues_nonneg)
    (overlap_mixture A ha hm i)

/-- Both partners' contributions to the energy estimate fit in the
information of the fair coin, with its factor of two restored. -/
theorem hellinger_pair {A B : Matrix R R ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let M := 𝔼 b : Bool, if b then A else B
    hs (CFC.sqrt A - CFC.sqrt M) + hs (CFC.sqrt B - CFC.sqrt M) ≤ 2 * coinInfo A B := by
  let P (b : Bool) := if b then A else B
  have h := hellinger_mixture P (fun b => by cases b <;> simp [P, ha, hb])
  change (𝔼 b, hs (CFC.sqrt (P b) - CFC.sqrt (𝔼 k, P k))) ≤ coinInfo A B at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool] at h
  push_cast at h
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp h

theorem hellinger_coin {A B : Matrix R R ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    hs (CFC.sqrt A - CFC.sqrt (𝔼 b : Bool, if b then A else B)) ≤ 2 * coinInfo A B :=
  le_trans (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)) (hellinger_pair ha hb)

end
end Collision.CubeRoot
