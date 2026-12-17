module

public import Collision.CubeRootEnsemble
public import Collision.CubeRootRelative
public import Collision.CubeRootConvex
public import Collision.CubeRootMidpoint
import Mathlib.Tactic

/-! # Relative entropy of the members of a mixture

Pairing each summand with the negative logarithm of the mixture is
linear. Summing these pairings recovers the entropy of the mixture.
We retain the trace corrections in the unnormalized case, then cancel
them when computing the information lost by pinching.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real
open scoped BigOperators ComplexOrder
noncomputable section

variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I]
  {Q A : Matrix R R ℂ} {P : I → Matrix R R ℂ}
  (hq : Q.PosSemidef) (hp : ∀ i, (P i).PosSemidef)

/-- Pairing with the spectral negative logarithm of Q, using log 0 = 0.
Only its values on matrices supported on Q have an information meaning. -/
private def crossTerm : Matrix R R ℂ →ₗ[ℝ] ℝ where
  toFun M := ∑ i, ((star (basis hq).val * M * (basis hq).val) i i).re * (-log (eigen hq i))
  map_add' := by
    intro M N
    simp only [Matrix.mul_add, Matrix.add_apply, Complex.add_re, add_mul,
      sum_add_distrib]
  map_smul' := by
    intro c M
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Complex.smul_re,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem crossTerm_self : crossTerm hq Q = entropy Q := by
  have he : star (basis hq).val * Q * (basis hq).val =
      diagonal (fun i => (eigen hq i : ℂ)) := by
    rw [eigen_left hq, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  rw [entropy_spectrum hq.isHermitian]
  simp [crossTerm, he, negMulLog, eigen]

private theorem diagonal_overlap (ha : A.PosSemidef) (i : R) :
    ((star (basis hq).val * A * (basis hq).val) i i).re =
      ∑ j, ‖overlap hq ha i j‖ ^ 2 * eigen ha j := by
  have hv : (basis ha).val * star (basis ha).val = 1 := Unitary.coe_mul_star_self _
  have he : star (basis hq).val * A * (basis hq).val =
      overlap hq ha * diagonal (fun j => (eigen ha j : ℂ)) * (overlap hq ha)ᴴ := by
    rw [overlap, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      star_star, Matrix.mul_assoc _ (basis ha).val, ← eigen_right ha,
      ← Matrix.mul_assoc _ A, Matrix.mul_assoc _ (basis ha).val, ← Matrix.mul_assoc (basis ha).val,
      hv, Matrix.one_mul]
  rw [he, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem relative_split (ha : A.PosSemidef) :
    relative hq ha = crossTerm hq A - entropy A + Q.trace.re - A.trace.re := by
  have hcross : crossTerm hq A = ∑ i, ∑ j, ‖overlap hq ha i j‖ ^ 2 *
      (eigen ha j * (-log (eigen hq i))) := by
    change (∑ i, ((star (basis hq).val * A * (basis hq).val) i i).re *
      (-log (eigen hq i))) = _
    simp_rw [diagonal_overlap hq ha]
    simp only [sum_mul, mul_assoc]
  have hent : entropy A = ∑ j, ∑ i, ‖overlap hq ha i j‖ ^ 2 * negMulLog (eigen ha j) := by
    rw [entropy_spectrum ha.isHermitian]
    simp only [← sum_mul, overlap_sum, one_mul, eigen]
  rw [relative, hcross, sum_comm (f := fun i j => ‖overlap hq ha i j‖ ^ 2 *
    (eigen ha j * (-log (eigen hq i)))), hent, ← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold negMulLog
  ring

/-- Weighted entropy identity, retaining the trace correction for weights
that do not sum to one. -/
theorem relative_weighted_sum (w : I → ℝ) (hsum : ∑ i, w i • P i = Q) :
    (∑ i, w i * relative hq (hp i)) = entropy Q - (∑ i, w i * entropy (P i)) +
      ((∑ i, w i) - 1) * Q.trace.re := by
  have hc : ∑ i, w i * crossTerm hq (P i) = entropy Q := by
    rw [← crossTerm_self hq]
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (crossTerm hq) hsum
  have ht : ∑ i, w i * (P i).trace.re = Q.trace.re := by
    simpa only [trace_sum, trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul] using
      congrArg (fun M => M.trace.re) hsum
  simp only [relative_split, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, hc, ht,
    ← sum_mul]
  ring

/-- Entropy identity for unnormalized positive summands of Q. -/
theorem relative_sum (hsum : ∑ i, P i = Q) :
    (∑ i, relative hq (hp i)) = entropy Q - (∑ i, entropy (P i)) +
      ((Fintype.card I : ℝ) - 1) * Q.trace.re := by
  simpa using relative_weighted_sum hq hp (fun _ => 1) (by simpa using hsum)

/-- The mean relative entropy against the mean state is the Holevo
information, without a normalization condition on the states. -/
theorem relative_expect [Nonempty I] (hmean : (𝔼 i, P i) = Q) :
    (𝔼 i, relative hq (hp i)) = entropy Q - (𝔼 i, entropy (P i)) := by
  have hc : (𝔼 i, crossTerm hq (P i)) = entropy Q := by
    have h := map_expect ((crossTerm hq).restrictScalars ℚ≥0) P univ
    exact h.symm.trans ((congrArg (crossTerm hq) hmean).trans (crossTerm_self hq))
  have ht : (𝔼 i, (P i).trace.re) = Q.trace.re := by
    have h : (𝔼 i, P i).trace = (𝔼 i, (P i).trace) := by
      simp only [expect, trace_smul, trace_sum]
    exact (map_expect (Complex.reLm.restrictScalars ℚ≥0) (fun i => (P i).trace) univ).symm.trans
      (congrArg Complex.re (h.symm.trans (congrArg Matrix.trace hmean)))
  simp only [relative_split, expect_sub_distrib, expect_add_distrib, hc, ht, Fintype.expect_const,
    add_sub_cancel_right]

variable [Fintype J] [DecidableEq J]

/-- The trace corrections cancel in the difference between the full
relative entropies and their pinched counterparts. -/
theorem relative_pinch_weighted_sum (w : I → ℝ) (hsum : ∑ i, w i • P i = Q) (g : R → J) :
    (∑ i, w i * (relative hq (hp i) - relative (pinch_pos g hq) (pinch_pos g (hp i)))) =
      (∑ i, w i * pinchCost g (P i)) - pinchCost g Q := by
  have hh : (∑ i, w i • pinch g (P i)) = pinch g Q := by
    rw [← hsum]
    ext a b
    by_cases h : g a = g b <;> simp [pinch, h, Matrix.sum_apply]
  simp only [pinchCost, mul_sub, sum_sub_distrib, relative_weighted_sum hq hp w hsum,
    relative_weighted_sum (pinch_pos g hq) (fun i => pinch_pos g (hp i)) w hh, pinch_trace]
  ring

theorem relative_pinch_sum (hsum : ∑ i, P i = Q) (g : R → J) :
    (∑ i, (relative hq (hp i) - relative (pinch_pos g hq) (pinch_pos g (hp i)))) =
      (∑ i, pinchCost g (P i)) - pinchCost g Q := by
  simpa using relative_pinch_weighted_sum hq hp (fun _ => 1) (by simpa using hsum) g

/-- For a uniform ensemble, the relative entropy lost by pinching equals
the Jensen gap of the entropy cost of reading the sector. -/
theorem relative_pinch_expect [Nonempty I] (hmean : (𝔼 i, P i) = Q) (g : R → J) :
    (𝔼 i, (relative hq (hp i) - relative (pinch_pos g hq) (pinch_pos g (hp i)))) =
      (𝔼 i, pinchCost g (P i)) - pinchCost g Q := by
  have hh : (𝔼 i, pinch g (P i)) = pinch g Q := by rw [← pinch_expect, hmean]
  rw [expect_sub_distrib, relative_expect hq hp hmean,
    relative_expect (pinch_pos g hq) (fun i => pinch_pos g (hp i)) hh]
  simp only [pinchCost, expect_sub_distrib]
  ring

variable {B : Matrix R R ℂ}

/-- The two partner contributions have sum twice the information of the
fair coin that picked the partner. -/
theorem relative_coin (ha : A.PosSemidef) (hb : B.PosSemidef) :
    relative (coinMiddle_psd ha hb) ha + relative (coinMiddle_psd ha hb) hb =
      2 * coinInfo A B := by
  let V (b : Bool) := if b then A else B
  have hv (b) : (V b).PosSemidef := by cases b <;> simp [V, ha, hb]
  have h := relative_expect (coinMiddle_psd ha hb) hv rfl
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool] at h
  push_cast at h
  exact ((div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp h).trans (mul_comm _ _)

/-- The sum of the two relative entropy drops is twice the loss of coin
information. This is the form needed after integrating the two fits. -/
theorem relative_pinch_coin (ha : A.PosSemidef) (hb : B.PosSemidef) (g : R → J) :
    let hm := coinMiddle_psd ha hb
    (relative hm ha - relative (pinch_pos g hm) (pinch_pos g ha)) +
      (relative hm hb - relative (pinch_pos g hm) (pinch_pos g hb)) =
      2 * coinLoss g A B := by
  let V (b : Bool) := if b then A else B
  have hv (b) : (V b).PosSemidef := by cases b <;> simp [V, ha, hb]
  have h := relative_pinch_expect (coinMiddle_psd ha hb) hv rfl g
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool] at h
  push_cast at h
  rw [coinLoss_eq]
  exact ((div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp h).trans (mul_comm _ _)

end
end Collision.CubeRoot.LocalFit
