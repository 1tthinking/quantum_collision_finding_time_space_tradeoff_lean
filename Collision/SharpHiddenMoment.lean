module

public import Collision.SharpHiddenCell
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! # Matrix potential with a second-moment bound for each input state -/

@[expose] public section
namespace Collision.HiddenDatabase

open Matrix NormedSpace Finset
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
noncomputable section

variable {d : ℕ} [Nonempty (Fin d)] {Y : Type*} [Fintype Y]

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The second moment over the uniformly replaced word, for every density
matrix on the accessible register. -/
def TestMoment (F : Y → Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) : Prop :=
  ∀ σ : Matrix (Fin d) (Fin d) ℂ, 0 ≤ σ → σ.trace.re = 1 →
    ∑ y, (σ * F y).trace.re ^ 2 ≤ (Fintype.card Y : ℝ) * ε ^ 2

omit [Nonempty (Fin d)] in
private theorem scaledExpSecant (β : ℝ) (F : Mat d) (h₀ : 0 ≤ F) (h₁ : F ≤ 1) :
    exp (β • F) ≤ 1 + (Real.exp β - 1) • F := by
  have hF : IsSelfAdjoint F := IsSelfAdjoint.of_nonneg h₀
  have hG : IsSelfAdjoint (β • F) := by simp [IsSelfAdjoint, star_smul, hF.star_eq]
  rw [← CFC.real_exp_eq_normedSpace_exp hG, ← cfc_comp_const_mul β Real.exp F,
    ← cfc_const_mul_id (Real.exp β - 1) F hF, ← cfc_const_one ℝ F,
    ← cfc_add F (fun _ : ℝ => 1) (fun x : ℝ => (Real.exp β - 1)*x)]
  apply (cfc_le_iff ..).mpr
  intro x hx
  have hx₀ : 0 ≤ x := spectrum_nonneg_of_nonneg h₀ hx
  have hx₁ : x ≤ 1 := (CFC.le_one_iff (R := ℝ) F).mp h₁ x hx
  change Real.exp (β*x) ≤ 1 + (Real.exp β - 1) * x
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ β)
    (sub_nonneg.mpr hx₁) hx₀ (show 1-x+x=1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm x β] at h
  linarith

omit [Nonempty (Fin d)] in
private theorem traceComparison (W X Z : Mat d) (hp : 0 ≤ W) (h : X ≤ Z) :
    (W * X).trace.re ≤ (W * Z).trace.re := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  have hb := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, ← hB, Matrix.mul_sub, Matrix.trace_sub] at hb
  exact sub_nonneg.mp ((Complex.nonneg_iff.mp hb).1)

private theorem positivePartition (W : Mat d) (hW : IsSelfAdjoint W) :
    0 < (exp W).trace.re := by
  let _ : NormedAlgebra ℚ (Mat d) := NormedAlgebra.restrictScalars ℚ ℝ (Mat d)
  have hpd := hW.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (NormedSpace.isUnit_exp W)
  exact (Complex.pos_iff.mp hpd.trace_pos).1

/-- The scaled Golden–Thompson increment inherits the actual test second moment. -/
theorem sharpEffectMoment {β ε : ℝ} (hb : 0 < β)
    (W : Matrix (Fin d) (Fin d) ℂ) (hW : W.IsHermitian)
    (F : Y → Matrix (Fin d) (Fin d) ℂ) (h₀ : ∀ y, 0 ≤ F y) (h₁ : ∀ y, F y ≤ 1)
    (h : TestMoment F ε) :
    ∑ y, logTraceIncrement W (β • F y) ^ 2 ≤
      (Fintype.card Y : ℝ) * ((Real.exp β - 1) * ε) ^ 2 := by
  let Z := exp W
  let α := Real.exp β - 1
  let σ := Z.trace.re⁻¹ • Z
  have hp : 0 < Z.trace.re := positivePartition W hW.isSelfAdjoint
  have hZ : 0 ≤ Z := hW.isSelfAdjoint.exp_nonneg
  have hs : 0 ≤ σ := smul_nonneg (inv_nonneg.mpr hp.le) hZ
  have ht : σ.trace.re = 1 := by
    simp only [σ, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inv_mul_cancel₀ hp.ne']
  have drift (y : Y) : logTraceIncrement W (β • F y) ≤ α * (σ * F y).trace.re := by
    have hG := smul_nonneg hb.le (h₀ y)
    have hF := (IsSelfAdjoint.of_nonneg hG).isHermitian
    have hpos := positivePartition _ (hW.add hF).isSelfAdjoint
    have ht₁ := Qatlib.Concepts.MatrixWeights.WeightsCore.matrix_mw_golden_thompson_trace_potential
      d W (β • F y) hW hF
    have ht₂ := ht₁.trans (traceComparison _ _ _ hZ (scaledExpSecant β _ (h₀ y) (h₁ y)))
    simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at ht₂
    apply (Real.log_le_sub_one_of_pos (div_pos hpos hp)).trans
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hp).mpr
    calc _ ≤ Z.trace.re + α * (Z * F y).trace.re := ht₂
         _ = _ := by
           simp only [σ, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
             Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
           field_simp
           ring
  calc
    _ ≤ ∑ y, (α * (σ * F y).trace.re)^2 := sum_le_sum fun y _ =>
      pow_le_pow_left₀ (logTraceIncrement_nonneg W _ hW (smul_nonneg hb.le (h₀ y))) (drift y) _
    _ = α ^ 2 * ∑ y, (σ * F y).trace.re ^ 2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ α ^ 2 * ((Fintype.card Y : ℝ) * ε ^ 2) := mul_le_mul_of_nonneg_left (h σ hs ht) (sq_nonneg _)
    _ = _ := by dsimp [α]; ring

end
end Collision.HiddenDatabase
