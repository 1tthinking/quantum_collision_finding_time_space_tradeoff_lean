module

public import Collision.CubeRootMultiplier
public import Collision.CubeRootClip
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # A stable average of the local multipliers

Substitution `a = t² / u²` turns the average at scale `u` into an
integral on `[u, √2 u]`. Its matrix part `2 t • right X Y (t²)`
is a contraction independent of the scale. Moving the endpoints
and changing the scalar weight each cost a constant times the
change of scale.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped Matrix.Norms.L2Operator BigOperators Interval
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq I] [DecidableEq K] in
private theorem hs_convex : ConvexOn ℝ Set.univ (hs : Matrix I K ℂ → ℝ) := by
  refine ⟨convex_univ, fun A _ B _ a b ha hb hab => ?_⟩
  simp only [hs, mass, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc
    _ ≤ (a + b) * (a * ‖A i k‖^2 + b * ‖B i k‖^2) := by
      nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖A i k‖ - ‖B i k‖))]
    _ = _ := by rw [hab, one_mul]

omit [DecidableEq I] [DecidableEq K] in
theorem continuous_hs : Continuous (hs : Matrix I K ℂ → ℝ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    ((continuous_id.matrix_elem i k).norm.pow 2)

omit [DecidableEq I] in
/-- Jensen's inequality for the squared Hilbert-Schmidt norm. -/
theorem hs_average_le {f : ℝ → Matrix I K ℂ} (hf : ContinuousOn f (Set.Icc 1 2)) :
    hs (∫ a in (1:ℝ)..2, f a) ≤ ∫ a in (1:ℝ)..2, hs (f a) := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hμ : IsProbabilityMeasure (volume.restrict (Set.Ioc (1:ℝ) 2)) := by
    constructor
    norm_num [Real.volume_Ioc]
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  exact hs_convex.map_integral_le continuous_hs.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hf.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
    ((continuous_hs.comp_continuousOn hf).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

variable (X : Matrix I J ℂ) (Y : Matrix I K ℂ) {u v : ℝ}

omit [DecidableEq J] [DecidableEq K] in
theorem continuousOn_right : ContinuousOn (right X Y) (Set.Ioi 0) := by
  let hq := gram_pos X
  let hp := gram_pos Y
  rw [continuousOn_iff_continuous_domRestrict]
  have hk : Continuous (fun s : Set.Ioi (0:ℝ) => kernel hq hp s) := by
    refine continuous_matrix fun i j => ?_
    simp only [kernel, Matrix.of_apply]
    by_cases he : eigen hq i = 0 ∧ eigen hp j = 0
    · simp only [he.1, he.2, mul_zero, add_zero, Complex.ofReal_zero, div_zero]
      exact continuous_const
    refine continuous_const.div (by fun_prop) fun s => Complex.ofReal_ne_zero.mpr ?_
    have h0 : 0 < s.val := s.property
    have hi : 0 ≤ eigen hq i := hq.eigenvalues_nonneg i
    have hj : 0 ≤ eigen hp j := hp.eigenvalues_nonneg j
    exact ne_of_gt (by
      rcases hi.eq_or_lt with e | e
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le hi)
          (lt_of_le_of_ne hj (fun h => he ⟨e.symm, h.symm⟩))
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 e) hj)
  exact (continuous_const.matrix_mul
    ((continuous_const.matrix_mul hk).matrix_mul continuous_const)).matrix_mul continuous_const

omit [DecidableEq J] [DecidableEq K] in
theorem continuousOn_multiplier (hu : 0 < u) :
    ContinuousOn (fun a => multiplier X Y a u) (Set.Icc 1 2) := by
  apply ContinuousOn.smul (by fun_prop : ContinuousOn (fun a : ℝ => (1 + a) * u^2) _)
  exact (continuousOn_right X Y).comp (by fun_prop : ContinuousOn (fun a => a * u^2) _)
    fun _ h => mul_pos (lt_of_lt_of_le zero_lt_one h.1) (by positivity)

def average (u : ℝ) : Matrix J K ℂ :=
  ∫ a in (1:ℝ)..2, multiplier X Y a u

private theorem opNorm_of_mass (A : Matrix J K ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, mass (x ᵥ* A) ≤ C^2 * mass x) : ‖A‖ ≤ C := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  change ‖(WithLp.toLp 2 (Aᴴ *ᵥ x.ofLp) : EuclideanSpace ℂ K)‖ ≤ C * ‖x‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [Matrix.mulVec_conjTranspose, mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simpa only [Pi.star_apply, WithLp.ofLp_toLp, norm_star, mass] using h (star x.ofLp)

theorem norm_average_le (hu : 0 ≤ u) : ‖average X Y u‖ ≤ √3 * u := by
  unfold average
  have h : (1:ℝ) ≤ 2 := by norm_num
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := √3 * u) ?_).trans_eq
    (by norm_num)
  intro a ha
  rw [Set.uIoc_of_le h] at ha
  refine opNorm_of_mass _ (by positivity) fun x => ?_
  rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact multiplier_cap X Y ha.1.le ha.2 hu x

theorem average_cap (hu : 0 ≤ u) (x : J → ℂ) :
    mass (x ᵥ* average X Y u) ≤ 3 * u^2 * mass x := by
  refine (vecMul_mass_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by unfold mass; positivity))
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_average_le X Y hu) 2).trans_eq
    (by rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])

private def weighted (u t : ℝ) := (1 + t^2 / u^2) • ((2*t) • right X Y (t^2))

omit [DecidableEq J] in
private theorem weighted_integrable (u : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (weighted X Y u) volume a b := by
  apply ContinuousOn.intervalIntegrable
  unfold weighted
  refine ContinuousOn.smul
    (by fun_prop : ContinuousOn (fun t : ℝ => 1 + t^2/u^2) (Set.uIcc a b))
    (ContinuousOn.smul (by fun_prop : ContinuousOn (fun t : ℝ => 2*t) (Set.uIcc a b)) ?_)
  apply (continuousOn_right X Y).comp (by fun_prop : ContinuousOn (fun t : ℝ => t^2) _)
  exact fun t ht => pow_pos ((lt_min ha hb).trans_le ht.1) 2

private theorem left_endpoint (hu : 0 ≤ u) : u ≤ √2 * u :=
  le_mul_of_one_le_left hu (Real.le_sqrt_of_sq_le (by norm_num))

private theorem weight_ratio {t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (ht' : t ≤ √2 * u) :
    t^2 / u^2 ≤ 2 := by
  rw [div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ ht ht' 2).trans_eq (by rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])

omit [DecidableEq J] in
private theorem average_eq_weighted (hu : 0 < u) :
    average X Y u = ∫ t in u..√2*u, weighted X Y u t := by
  let f (t : ℝ) := t^2 / u^2
  have hf (t : ℝ) (_ : t ∈ Set.uIcc u (√2*u)) :
      HasDerivAt f (2*t / u^2) t := by
    simpa [f] using ((hasDerivAt_id' t).pow 2).div_const (u^2)
  have hg : ContinuousOn (fun a => multiplier X Y a u) (f '' Set.uIcc u (√2*u)) := by
    apply (continuousOn_multiplier X Y hu).mono
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le (left_endpoint hu.le)] at ht
    exact ⟨(one_le_div (by positivity : 0 < u^2)).mpr (pow_le_pow_left₀ hu.le ht.1 2),
      weight_ratio hu (hu.le.trans ht.1) ht.2⟩
  have he := intervalIntegral.integral_deriv_smul_comp' hf (by fun_prop) hg
  have h1 : f u = 1 := div_self (by positivity)
  have h2 : f (√2*u) = 2 := by
    simp only [f, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_div_cancel_right₀ _ (by positivity : u^2 ≠ 0)]
  rw [h1, h2] at he
  rw [average, ← he]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Function.comp_apply, weighted, f, multiplier, div_mul_cancel₀ _ (by positivity : u^2 ≠ 0),
    smul_smul]
  congr 1
  field_simp

private theorem right_contraction {t : ℝ} (ht : 0 < t) :
    ‖(2*t) • right X Y (t^2)‖ ≤ 1 := by
  refine opNorm_of_mass _ zero_le_one fun x => ?_
  rw [Matrix.vecMul_smul]
  have h : mass ((2*t) • (x ᵥ* right X Y (t^2))) = (2*t)^2 * mass (x ᵥ* right X Y (t^2)) := by
    simp only [mass, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]
  rw [h]
  linarith only [right_bound X Y (pow_pos ht 2) x]

private theorem weighted_short {a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ √2 * u) : ‖∫ t in a..b, weighted X Y u t‖ ≤ 3 * (b-a) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le hab] at ht
  have hp := ha.trans ht.1
  rw [weighted, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + t^2/u^2)]
  exact (mul_le_of_le_one_right (by positivity) (right_contraction X Y hp)).trans
    (by linarith only [weight_ratio hu hp.le (ht.2.trans hb)])

private theorem weight_change {t : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (ht : 0 < t) (ht' : t ≤ √2*u) :
    |(1 + t^2/u^2) - (1 + t^2/v^2)| ≤ 4 * ((v-u) / u) := by
  have hv := hu.trans_le huv
  have hr : 0 ≤ 1 - (u/v)^2 :=
    sub_nonneg.mpr (pow_le_one₀ (by positivity) ((div_le_one hv).mpr huv))
  have hr' : 1 - (u/v)^2 ≤ 2 * ((v-u)/u) := by
    have h' : 1 - u/v ≤ (v-u)/u := by
      rw [show 1 - u/v = (v-u)/v by field_simp]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hu huv
    nlinarith only [h', sq_nonneg (1 - u/v)]
  rw [show 1 + t^2/u^2 - (1 + t^2/v^2) = (t^2/u^2)*(1-(u/v)^2) by field_simp; ring,
    abs_of_nonneg (mul_nonneg (by positivity) hr)]
  exact (mul_le_mul (weight_ratio hu ht.le ht') hr' hr (by norm_num)).trans_eq (by ring)

private theorem weighted_change (hu : 0 < u) (huv : u ≤ v) :
    ‖(∫ t in u..√2*u, weighted X Y u t) - (∫ t in u..√2*u, weighted X Y v t)‖ ≤
      4 * (v-u) := by
  have hu' : 0 < √2*u := by positivity
  rw [← intervalIntegral.integral_sub (weighted_integrable X Y u hu hu')
    (weighted_integrable X Y v hu hu')]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * ((v-u)/u)) ?_).trans ?_
  swap
  · rw [abs_of_nonneg (sub_nonneg.mpr (left_endpoint hu.le))]
    have hs : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hlen : √2*u-u ≤ u := by nlinarith only [mul_le_mul_of_nonneg_right hs hu.le]
    refine (mul_le_mul_of_nonneg_left hlen
      (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr huv) hu.le))).trans_eq ?_
    rw [mul_assoc, div_mul_cancel₀ _ hu.ne']
  · intro t ht
    rw [Set.uIoc_of_le (left_endpoint hu.le)] at ht
    have hp := hu.trans ht.1
    rw [weighted, weighted, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (right_contraction X Y hp)).trans
      (weight_change hu huv hp ht.2)

private theorem norm_average_sub_of_le (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖average X Y u - average X Y v‖ ≤ 13 * (v-u) := by
  have hv := hu.trans huv
  rcases hu.eq_or_lt with e | hp
  · apply (norm_sub_le _ _).trans
    have hs : √3 ≤ 13 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have ha := norm_average_le X Y hu
    rw [← e, mul_zero] at ha
    rw [← e, sub_zero]
    linarith only [ha, norm_average_le X Y hv, mul_le_mul_of_nonneg_right hs hv]
  have hv' := hp.trans_le huv
  have hue : 0 < √2*u := by positivity
  have hve : 0 < √2*v := by positivity
  rw [average_eq_weighted X Y hp, average_eq_weighted X Y hv']
  let B := ∫ t in u..√2*u, weighted X Y v t
  rw [← dist_eq_norm]
  apply (dist_triangle _ B _).trans
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := weighted_change X Y hp huv
  have h2 := weighted_short X Y hv' hp huv (left_endpoint hv)
  have h3 := weighted_short X Y hv' hue (mul_le_mul_of_nonneg_left huv (sqrt_nonneg 2)) le_rfl
  have h4 : ‖B - (∫ t in v..√2*v, weighted X Y v t)‖ ≤
      3 * (v-u) + 3 * (√2*v-√2*u) := by
    unfold B
    rw [intervalIntegral.integral_interval_sub_interval_comm
      (weighted_integrable X Y v hp hue) (weighted_integrable X Y v hv' hve)
      (weighted_integrable X Y v hp hv')]
    exact (norm_sub_le ..).trans (add_le_add h2 h3)
  have hs : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact (add_le_add h1 h4).trans
    (by linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr huv)])

/-- The operator Lipschitz estimate, with no dependence on the work
or history dimension. -/
theorem norm_average_sub_le (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖average X Y u - average X Y v‖ ≤ 13 * |u-v| := by
  rcases le_total u v with huv|hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact norm_average_sub_of_le X Y hu huv
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact norm_average_sub_of_le X Y hv hvu

theorem average_lip (hu : 0 ≤ u) (hv : 0 ≤ v) (x : J → ℂ) :
    mass (x ᵥ* (average X Y u - average X Y v)) ≤ 1000 * (u-v)^2 * mass x := by
  refine (vecMul_mass_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by unfold mass; positivity))
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_average_sub_le X Y hu hv) 2).trans
  rw [mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)


end
end Collision.CubeRoot.LocalFit
