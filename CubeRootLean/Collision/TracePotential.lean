module

public import Qatlib.Concepts.MatrixWeights.WeightsCore
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! The matrix log-trace-exponential increment in Lemma 5.5. -/

@[expose] public section
namespace Collision.HiddenDatabase

open Matrix NormedSpace
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d : Type*} [Fintype d] [DecidableEq d]
private abbrev Mat (d : Type*) := Matrix d d ℂ

private theorem expSecant (F : Mat d) (h₀ : 0 ≤ F) (h₁ : F ≤ 1) :
    exp F ≤ 1 + (Real.exp 1 - 1) • F := by
  have hF : IsSelfAdjoint F := IsSelfAdjoint.of_nonneg h₀
  rw [← CFC.real_exp_eq_normedSpace_exp hF, ← cfc_const_mul_id (Real.exp 1 - 1) F hF,
    ← cfc_const_one ℝ F, ← cfc_add F (fun _ : ℝ => 1) (fun x : ℝ => (Real.exp 1 - 1)*x)]
  apply (cfc_le_iff ..).mpr
  intro x hx
  have hx₀ : 0 ≤ x := spectrum_nonneg_of_nonneg h₀ hx
  have hx₁ : x ≤ 1 := (CFC.le_one_iff (R := ℝ) F).mp h₁ x hx
  change Real.exp x ≤ 1 + (Real.exp 1 - 1) * x
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx₁) hx₀ (show 1-x+x=1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  linarith

private theorem expNegLeOne (F : Mat d) (h₀ : 0 ≤ F) : exp (-F) ≤ 1 := by
  have hF := (IsSelfAdjoint.of_nonneg h₀).neg
  rw [← CFC.real_exp_eq_normedSpace_exp hF, ← cfc_const_one ℝ (-F)]
  apply (cfc_le_iff ..).mpr
  intro x hx
  apply Real.exp_le_one_iff.mpr
  exact (le_algebraMap_iff_spectrum_le (R := ℝ) (r := 0) hF).mp (by simpa) x hx

private theorem traceMono (W X Z : Mat d) (hp : 0 ≤ W) (h : X ≤ Z) :
    (W * X).trace.re ≤ (W * Z).trace.re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  have hb := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, ← hB, Matrix.mul_sub, Matrix.trace_sub] at hb
  exact sub_nonneg.mp ((Complex.nonneg_iff.mp hb).1)

private theorem traceExpPos [Nonempty d] (W : Mat d) (hW : IsSelfAdjoint W) :
    0 < (exp W).trace.re := by
  let _ : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  have hpd := hW.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (NormedSpace.isUnit_exp W)
  exact (Complex.pos_iff.mp hpd.trace_pos).1

/-- The common normalized partition-function increment. The normalization by
matrix dimension cancels when taking the difference of two log potentials. -/
noncomputable def logTraceIncrement (W F : Matrix d d ℂ) : ℝ :=
  Real.log ((exp (W + F)).trace.re / (exp W).trace.re)

/-- Golden–Thompson in the precise real-trace form used for the effect bound. -/
def GoldenThompson (d : Type*) [Fintype d] [DecidableEq d] : Prop :=
  ∀ A B : Matrix d d ℂ, A.IsHermitian → B.IsHermitian →
    (exp (A + B)).trace.re ≤ (exp A * exp B).trace.re

/-- Adding a positive effect can only increase the trace potential. Golden–Thompson
applied to `W + F` and `−F` gives the required scalar monotonicity. -/
theorem logTraceIncrement_nonneg {D : ℕ} [Nonempty (Fin D)] (W F : Matrix (Fin D) (Fin D) ℂ)
    (hW : W.IsHermitian) (hF : 0 ≤ F) : 0 ≤ logTraceIncrement W F := by
  apply Real.log_nonneg
  apply (le_div_iff₀ (traceExpPos W hW.isSelfAdjoint)).mpr
  have hsa := (IsSelfAdjoint.of_nonneg hF).isHermitian
  have hA := hW.add hsa
  have h := Qatlib.Concepts.MatrixWeights.WeightsCore.matrix_mw_golden_thompson_trace_potential
    D (W+F) (-F) hA hsa.neg
  rw [show (W+F) + -F = W by abel] at h
  simpa using h.trans (traceMono _ _ _ hA.isSelfAdjoint.exp_nonneg (expNegLeOne _ hF))

/-- If the average effect is at most `uI`, the mean square of the log-potential
increment is at most `(e−1)u`. No commutativity between the effects is needed. -/
theorem logTraceIncrementMoment [Nonempty d] {Y : Type*} [Fintype Y]
    (gt : GoldenThompson d) (W : Matrix d d ℂ) (hW : W.IsHermitian)
    (F : Y → Matrix d d ℂ) (h₀ : ∀ y, 0 ≤ F y) (h₁ : ∀ y, F y ≤ 1)
    (u : ℝ) (avg : ∑ y, F y ≤ (Fintype.card Y * u : ℝ) • 1) :
    ∑ y, logTraceIncrement W (F y) ^ 2 ≤ (Fintype.card Y : ℝ) * ((Real.exp 1 - 1) * u) := by
  let Z := exp W
  have hp := traceExpPos W hW.isSelfAdjoint
  have hZ : 0 ≤ Z := hW.isSelfAdjoint.exp_nonneg
  let α := Real.exp 1 - 1
  have ha : 0 ≤ α := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  have drift (y : Y) : logTraceIncrement W (F y) ^ 2 ≤ α * ((Z * F y).trace.re / Z.trace.re) := by
    let A := W + F y
    have hF := (IsSelfAdjoint.of_nonneg (h₀ y)).isHermitian
    have hA : A.IsHermitian := hW.add hF
    let ratio := (exp A).trace.re / Z.trace.re
    let q := (Z * F y).trace.re / Z.trace.re
    have hlow : 1 ≤ ratio := by
      apply (le_div_iff₀ hp).mpr
      have h := gt A (-F y) hA hF.neg
      have heq : A + -F y = W := by dsimp [A]; abel
      rw [heq] at h
      simpa [Z] using h.trans (traceMono _ _ _ hA.isSelfAdjoint.exp_nonneg (expNegLeOne _ (h₀ y)))
    have hq : q ≤ 1 := (div_le_one hp).mpr (by simpa using traceMono Z _ _ hZ (h₁ y))
    have hupp : ratio ≤ 1 + α * q := by
      apply (div_le_iff₀ hp).mpr
      have h := (gt W (F y) hW hF).trans (traceMono Z _ _ hZ (expSecant _ (h₀ y) (h₁ y)))
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      calc (exp A).trace.re ≤ Z.trace.re + α * (Z * F y).trace.re := h
           _ = (1 + α * q) * Z.trace.re := by dsimp [q]; field_simp [show Z.trace.re ≠ 0 from ne_of_gt hp]
    have hlog₀ := Real.log_nonneg hlow
    have hlog1 : Real.log ratio ≤ 1 := by
      apply (Real.log_le_iff_le_exp (by linarith : 0 < ratio)).mpr
      apply hupp.trans
      change 1 + α * q ≤ Real.exp 1
      nlinarith [mul_le_mul_of_nonneg_left hq ha, show α = Real.exp 1 - 1 from rfl]
    change Real.log ratio ^ 2 ≤ α * q
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < ratio), mul_nonneg hlog₀ (sub_nonneg.mpr hlog1)]
  have htotal := traceMono Z _ _ hZ avg
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at htotal
  calc ∑ y, logTraceIncrement W (F y) ^ 2 ≤ ∑ y, α * ((Z * F y).trace.re / Z.trace.re) :=
         Finset.sum_le_sum fun y _ => drift y
       _ = α * ((∑ y, (Z * F y).trace.re) / Z.trace.re) := by rw [← Finset.mul_sum, Finset.sum_div]
       _ ≤ α * (Fintype.card Y * u) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr htotal) ha
       _ = _ := by dsimp [α]; ring

/-- The log partition function normalized by the dimension of the accessible
register. An empty database has potential zero. -/
noncomputable def matrixPotential (W : Matrix d d ℂ) : ℝ :=
  Real.log ((exp W).trace.re / Fintype.card d)

@[simp] theorem matrixPotential_zero [Nonempty d] : matrixPotential (0 : Matrix d d ℂ) = 0 := by
  simp [matrixPotential, Fintype.card_ne_zero]

/-- The normalized potential changes by exactly the increment in the drift bound. -/
theorem increment_eq_sub [Nonempty d] (W F : Matrix d d ℂ) (hW : W.IsHermitian)
    (hF : F.IsHermitian) : logTraceIncrement W F = matrixPotential (W+F) - matrixPotential W := by
  have hd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h₁ := (traceExpPos W hW.isSelfAdjoint).ne'
  have h₂ := (traceExpPos _ (hW.add hF).isSelfAdjoint).ne'
  simp only [logTraceIncrement, matrixPotential, Real.log_div h₁ hd, Real.log_div h₂ hd, Real.log_div h₂ h₁]
  ring

theorem matrixPotential_nonneg {D : ℕ} [Nonempty (Fin D)] (W : Matrix (Fin D) (Fin D) ℂ)
    (hW : 0 ≤ W) : 0 ≤ matrixPotential W := by
  have h := logTraceIncrement_nonneg 0 W (Matrix.isHermitian_zero) hW
  simpa [increment_eq_sub _ _ Matrix.isHermitian_zero (IsSelfAdjoint.of_nonneg hW).isHermitian] using h

/-- For a positive matrix, the trace of its exponential includes the exponential
of its largest eigenvalue. This gives the additive logarithmic memory cost. -/
theorem norm_le_log_card_add_potential [Nonempty d] (W : Matrix d d ℂ) (hW : 0 ≤ W) :
    ‖W‖ ≤ Real.log (Fintype.card d) + matrixPotential W := by
  have hsa := IsSelfAdjoint.of_nonneg hW
  have he : 0 ≤ exp W := hsa.exp_nonneg
  have hs : Real.exp ‖W‖ ∈ spectrum ℝ (exp W) := by
    rw [← CFC.real_exp_eq_normedSpace_exp hsa, cfc_map_spectrum ..]
    exact ⟨‖W‖, CStarAlgebra.norm_mem_spectrum_of_nonneg W hW, rfl⟩
  have hh := he.posSemidef.isHermitian
  obtain ⟨i, hi⟩ := hh.spectrum_real_eq_range_eigenvalues ▸ hs
  have htrace : Real.exp ‖W‖ ≤ (exp W).trace.re := by
    rw [hh.trace_eq_sum_eigenvalues, Complex.re_sum, ← hi]
    exact Finset.single_le_sum (fun j _ => he.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hp := traceExpPos W hsa
  have hd : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [matrixPotential, Real.log_div hp.ne' hd]
  linarith [Real.log_le_log (Real.exp_pos _) htrace, Real.log_exp ‖W‖]

/-- The squared log-trace increment for a `D`-dimensional register. The matrix
inequality is furnished by the axiom-checked Qatlib proof of Golden–Thompson. -/
theorem effectIncrementMoment {D : ℕ} [Nonempty (Fin D)] {Y : Type*} [Fintype Y]
    (W : Matrix (Fin D) (Fin D) ℂ) (hW : W.IsHermitian)
    (F : Y → Matrix (Fin D) (Fin D) ℂ) (h₀ : ∀ y, 0 ≤ F y) (h₁ : ∀ y, F y ≤ 1)
    (u : ℝ) (avg : ∑ y, F y ≤ (Fintype.card Y * u : ℝ) • 1) :
    ∑ y, logTraceIncrement W (F y) ^ 2 ≤ (Fintype.card Y : ℝ) * ((Real.exp 1 - 1) * u) :=
  logTraceIncrementMoment
    (Qatlib.Concepts.MatrixWeights.WeightsCore.matrix_mw_golden_thompson_trace_potential D)
    W hW F h₀ h₁ u avg

end Collision.HiddenDatabase
