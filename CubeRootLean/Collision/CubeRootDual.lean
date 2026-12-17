module

public import Collision.CubeRootAveragePinch
public import Collision.CubeRootEnsembleRelative
import Mathlib.Tactic

/-! # An adjoint fit for the change at a partner

The adjoint of the optimizer is a left multiple of the adjoint
resolvent by P. Thus the changed columns are feasible exactly.
The other term of the quadratic score controls the error on the
original state. The scale here is always one.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {Q P : Matrix I I ℂ} {Z W : ℝ → Matrix I I ℂ}

def dualTerm (Z : ℝ → Matrix I I ℂ) (s : ℝ) := (1+s) • (Z s)ᴴ
def dual (Z : ℝ → Matrix I I ℂ) := ∫ s in (1:ℝ)..2, dualTerm Z s

omit [Fintype I] [DecidableEq I] in
private theorem dual_cont (hz : ContinuousOn Z (Set.Ioi 0)) :
    ContinuousOn (dualTerm Z) (Set.Icc 1 2) := by
  have h := hz.mono (show Set.Icc (1:ℝ) 2 ⊆ Set.Ioi 0 from fun _ h => zero_lt_one.trans_le h.1)
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  exact (continuous_const.add continuous_subtype_val).smul h.matrix_conjTranspose

theorem dual_scalar :
    dual (fun s => (1/(1+s)) • (1 : Matrix I I ℂ)) = 1 := by
  have hc : (∫ _s in (1:ℝ)..2, (1 : Matrix I I ℂ)) = 1 := by norm_num
  refine Eq.trans (intervalIntegral.integral_congr ?_) hc
  intro s hs
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hs
  have ht := zero_lt_one.trans_le hs.1
  simp only [dualTerm, conjTranspose_smul, star_trivial, conjTranspose_one, smul_smul,
    mul_div_cancel₀ _ (by positivity : (1+s) ≠ 0), one_smul]

theorem dual_fixed (g : I → B) (hq : Q.PosSemidef) (hp : P.PosSemidef) :
    pinch g (dual (blockFit g hq hp)) = dual (blockFit g hq hp) := by
  let L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ :=
    { toFun := pinch g
      map_add' := fun A B => by ext i j; by_cases h : g i = g j <;> simp [pinch,h]
      map_smul' := fun c A => by ext i j; by_cases h : g i = g j <;> simp [pinch,h] }
  have hi := (dual_cont (continuousOn_blockFit g hq hp)).intervalIntegrable_of_Icc
    (by norm_num : (1:ℝ) ≤ 2) (μ := volume)
  refine (L.toContinuousLinearMap.intervalIntegral_comp_comm hi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  change pinch g (dualTerm (blockFit g hq hp) s) = dualTerm (blockFit g hq hp) s
  ext i j
  by_cases h : g i = g j
  · simp [pinch,h]
  · simp [pinch,h,dualTerm,blockFit,conjTranspose_apply,Ne.symm h]

theorem dual_factor (hq : Q.PosSemidef) (hp : P.PosSemidef) :
    dual (fit hq hp) = P * dual (solve hq hp) := by
  let L : Matrix I I ℂ →ₗ[ℝ] Matrix I I ℂ :=
    { toFun := fun A => P * A
      map_add' := Matrix.mul_add P
      map_smul' := fun c A => Matrix.mul_smul _ _ _ }
  have hi := (dual_cont (continuousOn_solve hq hp)).intervalIntegrable_of_Icc
    (by norm_num : (1:ℝ) ≤ 2) (μ := volume)
  refine Eq.trans ?_ (L.toContinuousLinearMap.intervalIntegral_comp_comm hi)
  apply intervalIntegral.integral_congr
  intro s _
  change dualTerm (fit hq hp) s = P * dualTerm (solve hq hp) s
  rw [dualTerm, fit, conjTranspose_mul, hp.isHermitian.eq, dualTerm, Matrix.mul_smul]

omit [DecidableEq I] [DecidableEq J] in
theorem err_mono_double (X : Matrix I J ℂ) (h : (Q + Q - gram X).PosSemidef)
    (A : Matrix I I ℂ) : hs (A * X) ≤ 2 * err Q A := by
  have hh := err_nonneg h A
  rw [err, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, trace_sub,
    trace_add, Complex.sub_re, Complex.add_re] at hh
  rw [← err_gram, err, err]
  linarith only [hh]

theorem dual_le (X : Matrix I J ℂ) (h : (Q + Q - gram X).PosSemidef)
    (hz : ContinuousOn Z (Set.Ioi 0)) (hw : ContinuousOn W (Set.Ioi 0))
    {f : ℝ → ℝ} (hi : IntegrableOn f (Set.Ioi 0)) (hf : ∀ s, 0 < s → 0 ≤ f s)
    (hb : ∀ s, 0 < s → err Q (Z s - W s)ᴴ ≤ f s) :
    hs ((dual Z - dual W) * X) ≤ 18 * ∫ s in Set.Ioi 0, f s := by
  let L : Matrix I I ℂ →ₗ[ℝ] Matrix I J ℂ :=
    { toFun := fun A => A * X
      map_add' := fun A B => Matrix.add_mul A B X
      map_smul' := fun c A => Matrix.smul_mul _ _ _ }
  let A := fun s => (dualTerm Z s - dualTerm W s) * X
  have h12 : (1:ℝ) ≤ 2 := by norm_num
  have hz' := dual_cont hz
  have hw' := dual_cont hw
  have hA : ContinuousOn A (Set.Icc 1 2) :=
    L.toContinuousLinearMap.continuous.comp_continuousOn (hz'.sub hw')
  have he : (dual Z - dual W) * X = ∫ s in (1:ℝ)..2, A s := by
    rw [dual, dual, ← intervalIntegral.integral_sub (hz'.intervalIntegrable_of_Icc h12)
      (hw'.intervalIntegrable_of_Icc h12)]
    exact (L.toContinuousLinearMap.intervalIntegral_comp_comm
      ((hz'.sub hw').intervalIntegrable_of_Icc h12)).symm
  have hsub : Set.Ioc (1:ℝ) 2 ⊆ Set.Ioi 0 := fun _ h => zero_lt_one.trans h.1
  rw [he]
  apply (hs_average_le hA).trans
  rw [intervalIntegral.integral_of_le h12]
  calc
    _ ≤ ∫ s in Set.Ioc (1:ℝ) 2, 18 * f s := by
      refine integral_mono_of_nonneg ?_ ((hi.mono_set hsub).const_mul _) ?_
      · exact Filter.Eventually.of_forall fun s => sum_nonneg fun _ _ => Resolvent.mass_nonneg _
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 := zero_lt_one.trans hs.1
      change Collision.CubeRoot.hs (A s) ≤ 18 * f s
      dsimp only [A,dualTerm]
      rw [← smul_sub, ← conjTranspose_sub, Matrix.smul_mul, hs_scale]
      apply (mul_le_mul_of_nonneg_left ((err_mono_double X h _).trans
        (mul_le_mul_of_nonneg_left (hb s hs0) (by norm_num : (0:ℝ) ≤ 2))) (sq_nonneg _)).trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hf s hs0)
      nlinarith only [hs.2,hs0]
    _ ≤ _ := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hi ?_ ?_) (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s ha using hf s ha
      · exact Filter.Eventually.of_forall fun _ h => hsub h

end
end Collision.CubeRoot.LocalFit
