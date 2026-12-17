module

public import Collision.CubeRootLocalPinch
public import Collision.CubeRootAverage
import Mathlib.Tactic

/-! # From one resolvent to a stable fit

Average on a fixed interval in the scale parameter. The change of
variables has a constant Jacobian that cancels the scale in the
pointwise score deficit.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

theorem charge {e g : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (he : ∀ s, 0 < s → 0 ≤ e s)
    (hb : ∀ s, 0 < s → e s ≤ s * g s)
    (hi : IntegrableOn g (Set.Ioi 0)) :
    (∫ a in (1:ℝ)..2, ((1+a)/a)^2 * e (a * u^2)) ≤ 8 * ∫ s in Set.Ioi 0, g s := by
  have hp : 0 < u^2 := by positivity
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  have hle := mul_le_mul_of_nonneg_right h12 hp.le
  have hn (s) (hs : 0 < s) : 0 ≤ g s :=
    nonneg_of_mul_nonneg_right ((he s hs).trans (hb s hs)) hs
  have hsub : Set.Ioc (1*u^2) (2*u^2) ⊆ Set.Ioi 0 := fun _ ht =>
    (show 0 < 1*u^2 by positivity).trans ht.1
  have ii := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hi.mono_set hsub)
  have jj : IntervalIntegrable (fun a => g (a * u^2)) volume 1 2 := by
    have aux := ii.comp_mul_right (c := u^2)
    rw [show 1*u^2/u^2 = 1 by field_simp, show 2*u^2/u^2 = 2 by field_simp] at aux
    exact aux
  calc
    _ ≤ ∫ a in (1:ℝ)..2, (8*u^2) * g (a * u^2) := by
      rw [intervalIntegral.integral_of_le h12, intervalIntegral.integral_of_le h12]
      refine integral_mono_of_nonneg ?_ (jj.1.const_mul _) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        exact mul_nonneg (sq_nonneg _) (he _ (mul_pos (zero_lt_one.trans ha.1) hp))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        have ha0 := zero_lt_one.trans ha.1
        have hpos := mul_pos ha0 hp
        apply (mul_le_mul_of_nonneg_left (hb _ hpos) (sq_nonneg ((1+a)/a))).trans
        rw [← mul_assoc, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (hn _ hpos)
        apply mul_le_mul_of_nonneg_right _ hp.le
        have hr : (1+a)/a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith [ha.1])
        exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hr 2) ha.2 ha0.le
          (by norm_num)).trans_eq (by norm_num)
    _ = 8 * ∫ s in Set.Ioc (1*u^2) (2*u^2), g s := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right g hp.ne',
        intervalIntegral.integral_of_le hle, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel_right₀ hp.ne']
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi ?_ ?_) (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hn s hs
      · exact Filter.Eventually.of_forall fun _ h => hsub h

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (X : Matrix I J ℂ) (Y : Matrix I K ℂ) (Z : ℝ → Matrix I I ℂ)
    {a u : ℝ}

def produced (a u : ℝ) := ((1+a)/a) • (Y - Z (a*u^2) * Y)

omit [DecidableEq I] [DecidableEq K] in
theorem hs_scale (A : Matrix I K ℂ) (c : ℝ) : hs (c • A) = c^2 * hs A := by
  simp only [hs, mass, Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]

omit [DecidableEq J] [DecidableEq K] in
theorem output_err (ha : 0 < a) (hu : 0 < u) :
    hs (X * multiplier X Y a u - produced Y Z a u) =
      ((1+a)/a)^2 * err (gram Y) (fit (gram_pos X) (gram_pos Y) (a*u^2) - Z (a*u^2)) := by
  rw [multiplier_output X Y ha hu, produced, ← smul_sub, hs_scale, err_gram, Matrix.sub_mul,
    sub_sub_sub_cancel_left, ← neg_sub (fit _ _ _ * Y)]
  simp only [hs, mass, Matrix.neg_apply, norm_neg]

omit [DecidableEq J] in
theorem mul_average (hu : 0 < u) :
    X * average X Y u = ∫ a in (1:ℝ)..2, X * multiplier X Y a u := by
  let L : Matrix J K ℂ →ₗ[ℝ] Matrix I K ℂ :=
    { toFun := fun A => X * A
      map_add' := Matrix.mul_add X
      map_smul' := fun c A => Matrix.mul_smul _ _ _ }
  have hi := (continuousOn_multiplier X Y hu).intervalIntegrable_of_Icc
    (by norm_num : (1:ℝ) ≤ 2) (μ := volume)
  exact (L.toContinuousLinearMap.intervalIntegral_comp_comm hi).symm

def averageOutput (u : ℝ) := ∫ a in (1:ℝ)..2, produced Y Z a u

omit [DecidableEq I] [DecidableEq K] [Fintype K] in
theorem continuousOn_produced (hu : 0 < u) (hz : ContinuousOn Z (Set.Ioi 0)) :
    ContinuousOn (fun a => produced Y Z a u) (Set.Icc 1 2) := by
  have hc : ContinuousOn (fun a : ℝ => (1+a)/a) (Set.Icc 1 2) :=
    ContinuousOn.div (by fun_prop) continuousOn_id (fun _ h => (zero_lt_one.trans_le h.1).ne')
  apply hc.smul
  apply continuousOn_const.sub
  apply (continuous_id.matrix_mul (continuous_const (y := Y))).comp_continuousOn
  exact hz.comp (by fun_prop : ContinuousOn (fun a : ℝ => a*u^2) _)
    fun _ h => mul_pos (zero_lt_one.trans_le h.1) (by positivity)

omit [DecidableEq J] in
theorem output_le (hu : 0 < u) (hz : ContinuousOn Z (Set.Ioi 0)) :
    hs (X * average X Y u - averageOutput Y Z u) ≤ ∫ a in (1:ℝ)..2,
      ((1+a)/a)^2 * err (gram Y) (fit (gram_pos X) (gram_pos Y) (a*u^2) - Z (a*u^2)) := by
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  have h1 : ContinuousOn (fun a => X * multiplier X Y a u) (Set.Icc 1 2) :=
    ((continuous_const (y := X)).matrix_mul continuous_id).comp_continuousOn (continuousOn_multiplier X Y hu)
  have h2 := continuousOn_produced Y Z hu hz
  rw [mul_average X Y hu, averageOutput, ← intervalIntegral.integral_sub
    (h1.intervalIntegrable_of_Icc h12) (h2.intervalIntegrable_of_Icc h12)]
  apply (hs_average_le (h1.sub h2)).trans_eq
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le h12] at ha
  exact output_err X Y Z (zero_lt_one.trans_le ha.1) hu

omit [DecidableEq J] in
theorem average_error {g : ℝ → ℝ} (hu : 0 < u) (hz : ContinuousOn Z (Set.Ioi 0))
    (hb : ∀ s, 0 < s → err (gram Y) (fit (gram_pos X) (gram_pos Y) s - Z s) ≤ s * g s)
    (hi : IntegrableOn g (Set.Ioi 0)) :
    hs (X * average X Y u - averageOutput Y Z u) ≤ 8 * ∫ s in Set.Ioi 0, g s :=
  (output_le X Y Z hu hz).trans
    (charge (g := g) (e := fun s => err (gram Y) (fit (gram_pos X) (gram_pos Y) s - Z s))
      hu (fun _ _ => err_nonneg (gram_pos Y) _) hb hi)


end
end Collision.CubeRoot.LocalFit
