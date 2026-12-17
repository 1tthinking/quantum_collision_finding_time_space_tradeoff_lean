module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Scalar resolvent integral for relative entropy

The antiderivative tends to zero at infinity. Its derivative has the
sign of `p-q`, which gives absolute integrability on the positive ray.
-/

@[expose] public section
namespace Collision.CubeRoot
open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

variable {p q : ℝ}

private def primitive (p q s : ℝ) : ℝ :=
  p * (log (1+s) - log (s+p/q))

private theorem primitive_zero (hp : 0 < p) (hq : 0 < q) :
    ContinuousWithinAt (primitive p q) (Ici 0) 0 := by
  unfold primitive
  exact (continuousAt_const.mul
    ((continuousAt_const.add continuousAt_id).log (by norm_num) |>.sub
      ((continuousAt_id.add continuousAt_const).log
        (show (0:ℝ) + p/q ≠ 0 by positivity)))).continuousWithinAt

private theorem primitive_deriv (hp : 0 < p) (hq : 0 < q) (s : ℝ) (hs : s ∈ Ioi 0) :
    HasDerivAt (primitive p q) ((p^2/(s*q+p)-p/(1+s))/s) s := by
  change 0 < s at hs
  have h := ((((hasDerivAt_id' s).const_add 1).log
    (show 1 + s ≠ 0 by positivity)).sub
      (((hasDerivAt_id' s).add_const (p/q)).log (show s + p/q ≠ 0 by positivity))).const_mul p
  exact h.congr_deriv (by field_simp; ring)

private theorem primitive_limit (hp : 0 < p) (hq : 0 < q) :
    Tendsto (primitive p q) atTop (𝓝 0) := by
  have he : Tendsto (fun s : ℝ => (1-p/q)/(s+p/q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (p/q) tendsto_id)
  have h := ((he.const_add 1).log (by norm_num)).const_mul p
  rw [add_zero, log_one, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  unfold primitive
  rw [← log_div (by positivity : 1+s ≠ 0) (by positivity : s+p/q ≠ 0)]
  congr 2
  field_simp
  ring

/-- The scalar kernel is absolutely integrable after cancellation at the origin. -/
theorem scalar_integrable (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun s : ℝ => (p^2/(s*q+p)-p/(1+s))/s) (Ioi 0) := by
  have he (s : ℝ) (hs : 0 < s) :
      (p^2/(s*q+p)-p/(1+s))/s = p * (p-q) / ((s*q+p)*(1+s)) := by
    field_simp
    ring
  rcases le_total q p with h | h
  · refine integrableOn_Ioi_deriv_of_nonneg (primitive_zero hp hq) (primitive_deriv hp hq)
      ?_ (primitive_limit hp hq)
    intro s hs
    change 0 < s at hs
    rw [he s hs]
    exact div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr h)) (by positivity)
  · refine integrableOn_Ioi_deriv_of_nonpos (primitive_zero hp hq) (primitive_deriv hp hq)
      ?_ (primitive_limit hp hq)
    intro s hs
    change 0 < s at hs
    rw [he s hs]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)) (by positivity)

/-- The contribution of a pair of strictly positive eigenvalues. -/
theorem scalar_integral (hp : 0 < p) (hq : 0 < q) :
    (∫ s : ℝ in Ioi 0, (p^2/(s*q+p)-p/(1+s))/s) = p * (log p - log q) := by
  refine (integral_Ioi_of_hasDerivAt_of_tendsto (primitive_zero hp hq)
    (primitive_deriv hp hq) (scalar_integrable hp hq) (primitive_limit hp hq)).trans ?_
  simp [primitive, log_div hp.ne' hq.ne']
  ring

end
end Collision.CubeRoot
