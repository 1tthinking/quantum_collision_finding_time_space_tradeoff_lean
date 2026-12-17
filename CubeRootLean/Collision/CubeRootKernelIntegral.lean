module

public import Collision.CubeRootKernelLoss
import Mathlib.Tactic

/-! # Real integral representations of the comparison kernels

The diagonal case of K uses a rational antiderivative and the other
cases a difference of logarithms. The same integrals evaluate the
squared distance H. In particular H has negative type, by applying the
positive quadratic form to each resolvent before integrating.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Filter MeasureTheory Set Real
open scoped Topology BigOperators
noncomputable section

variable {x y : ℝ}

private def primitive (x y s : ℝ) : ℝ :=
  if x = y then -(x^2) / (s + x^2) else
    (x*y / (x^2-y^2)) * (log (s + y^2) - log (s + x^2))

private theorem primitive_zero (hx : 0 < x) (hy : 0 < y) :
    ContinuousWithinAt (primitive x y) (Ici 0) 0 := by
  have h (z : ℝ) (hz : 0 < z) : ContinuousAt (fun s => log (s + z^2)) 0 :=
    (continuousAt_id.add continuousAt_const).log (show (0:ℝ) + z^2 ≠ 0 by positivity)
  unfold primitive
  by_cases e : x = y
  · simp only [ite_eq_left e]
    exact (continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (show (0:ℝ) + x^2 ≠ 0 by positivity)).continuousWithinAt
  · simp only [ite_eq_right e]
    exact (continuousAt_const.mul ((h y hy).sub (h x hx))).continuousWithinAt

private theorem primitive_deriv (hx : 0 < x) (hy : 0 < y) (s : ℝ) (hs : s ∈ Ioi 0) :
    HasDerivAt (primitive x y) (x*y / ((s+x^2)*(s+y^2))) s := by
  change 0 < s at hs
  unfold primitive
  by_cases e : x = y
  · subst y
    simp only [ite_true]
    have h := (hasDerivAt_const s (-(x^2))).div ((hasDerivAt_id' s).add_const (x^2))
      (show s + x^2 ≠ 0 by positivity)
    exact h.congr_deriv (by simp [sq])
  · simp only [ite_eq_right e]
    have h := ((((hasDerivAt_id' s).add_const (y^2)).log (show s + y^2 ≠ 0 by positivity)).sub
      (((hasDerivAt_id' s).add_const (x^2)).log
        (show s + x^2 ≠ 0 by positivity))).const_mul (x*y/(x^2-y^2))
    have hn : x^2-y^2 ≠ 0 := sub_ne_zero.mpr ((sq_eq_sq₀ hx.le hy.le).not.mpr e)
    exact h.congr_deriv (by field_simp; ring)

private theorem primitive_limit (x y : ℝ) : Tendsto (primitive x y) atTop (𝓝 0) := by
  have ht (z : ℝ) : Tendsto (fun s : ℝ => z / (s+x^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (x^2) tendsto_id)
  by_cases e : x = y
  · unfold primitive
    simpa only [ite_eq_left e] using ht (-(x^2))
  have h := (((ht (y^2-x^2)).const_add 1).log (by norm_num)).const_mul (x*y/(x^2-y^2))
  rw [add_zero, log_one, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [primitive, ite_eq_right e, ← log_div (by positivity : s+y^2 ≠ 0) (by positivity : s+x^2 ≠ 0)]
  congr 2
  field_simp
  ring

theorem integrable_K (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun s : ℝ => x*y / ((s+x^2)*(s+y^2))) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg (primitive_zero hx hy) (primitive_deriv hx hy)
    ?_ (primitive_limit x y)
  intro s hs
  change 0 < s at hs
  positivity

theorem integral_K (hx : 0 < x) (hy : 0 < y) :
    (∫ s : ℝ in Ioi 0, x*y / ((s+x^2)*(s+y^2))) = K x y := by
  refine (integral_Ioi_of_hasDerivAt_of_tendsto (primitive_zero hx hy)
    (primitive_deriv hx hy) (integrable_K hx hy) (primitive_limit x y)).trans ?_
  by_cases e : x = y
  · subst y
    simp [primitive, hx.ne']
  simp only [primitive, K, ite_eq_right e, zero_add, zero_sub, log_pow, log_div hx.ne' hy.ne']
  push_cast
  ring

private theorem resolvent_factorization (hx : 0 < x) (hy : 0 < y) :
    EqOn (fun s : ℝ => (x^2/(s+x^2) - y^2/(s+y^2))^2/s)
      (fun s => (x/y+y/x) * (x*y / ((s+x^2)*(s+y^2))) -
        x*x / ((s+x^2)*(s+x^2)) - y*y / ((s+y^2)*(s+y^2))) (Ioi 0) := by
  intro s hs
  change 0 < s at hs
  dsimp only
  field_simp
  ring

theorem integrable_H (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun s : ℝ => (x^2/(s+x^2) - y^2/(s+y^2))^2/s) (Ioi 0) := by
  rw [integrableOn_congr_fun (resolvent_factorization hx hy) measurableSet_Ioi]
  exact (((integrable_K hx hy).const_mul _).sub (integrable_K hx hx)).sub (integrable_K hy hy)

theorem integral_H (hx : 0 < x) (hy : 0 < y) :
    (∫ s : ℝ in Ioi 0, (x^2/(s+x^2) - y^2/(s+y^2))^2/s) = H x y := by
  have hi := (integrable_K hx hy).const_mul (x/y+y/x)
  rw [setIntegral_congr_fun measurableSet_Ioi (resolvent_factorization hx hy),
    integral_sub (hi.sub' (integrable_K hx hx)) (integrable_K hy hy),
    integral_sub hi (integrable_K hx hx), integral_const_mul, integral_K hx hy,
    integral_K hx hx, integral_K hy hy, K_self, K_self, H_eq hx hy]
  ring

section QuadraticForms
open Finset

variable {ι : Type} [Fintype ι]

private theorem squared_distance (A : ι → ι → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (hpos : ∀ u : ι → ℝ, 0 ≤ ∑ i, ∑ j, (u i * u j) * A i j)
    (u : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    (∑ i, ∑ j, ((u i - u j)^2 / s) * A i j) ≤ 0 := by
  have h₁ : ∑ i, ∑ j, (u i)^2 * A i j = 0 := by
    simp only [← mul_sum, hrow, mul_zero, sum_const_zero]
  have h₂ : ∑ i, ∑ j, (u j)^2 * A i j = 0 := by
    rw [sum_comm]
    simp only [← mul_sum, hcol, mul_zero, sum_const_zero]
  calc
    _ = ((∑ i, ∑ j, (u i)^2 * A i j) + (∑ i, ∑ j, (u j)^2 * A i j) -
        2 * (∑ i, ∑ j, (u i * u j) * A i j)) / s := by
      simp only [← sum_add_distrib, mul_sum, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    _ ≤ 0 := by
      rw [h₁, h₂, add_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg (by norm_num) (hpos u))) hs.le

/-- Integrating squared distances against a centered positive form gives
a nonpositive total. Symmetry of the coefficient array is unnecessary. -/
theorem H_negative_type (x : ι → ℝ) (A : ι → ι → ℝ) (hx : ∀ i, 0 < x i)
    (hrow : ∀ i, ∑ j, A i j = 0) (hcol : ∀ j, ∑ i, A i j = 0)
    (hpos : ∀ u : ι → ℝ, 0 ≤ ∑ i, ∑ j, (u i * u j) * A i j) :
    (∑ i, ∑ j, H (x i) (x j) * A i j) ≤ 0 := by
  let u (s : ℝ) (i : ι) := x i ^ 2 / (s + x i ^ 2)
  let f (i j : ι) (s : ℝ) := ((u s i - u s j)^2 / s) * A i j
  have hi (i j : ι) : IntegrableOn (f i j) (Set.Ioi 0) :=
    (integrable_H (hx i) (hx j)).mul_const (A i j)
  have he (i j : ι) : H (x i) (x j) * A i j = ∫ s in Set.Ioi 0, f i j s := by
    unfold f u
    rw [integral_mul_const, integral_H (hx i) (hx j)]
  simp_rw [he, ← integral_finsetSum univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum univ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact setIntegral_nonpos measurableSet_Ioi fun s hs =>
    squared_distance A hrow hcol hpos (u s) hs

/-- K is the Gram kernel of the resolvents. -/
theorem K_positive_type (x : ι → ℝ) (A : ι → ι → ℝ) (hx : ∀ i, 0 < x i)
    (hpos : ∀ u : ι → ℝ, 0 ≤ ∑ i, ∑ j, (u i * u j) * A i j) :
    0 ≤ ∑ i, ∑ j, K (x i) (x j) * A i j := by
  let u (s : ℝ) (i : ι) := x i / (s + x i ^ 2)
  let f (i j : ι) (s : ℝ) := (u s i * u s j) * A i j
  have hi (i j : ι) : IntegrableOn (f i j) (Set.Ioi 0) := by
    unfold f u
    simp only [div_mul_div_comm]
    exact (integrable_K (hx i) (hx j)).mul_const (A i j)
  have he (i j : ι) : K (x i) (x j) * A i j = ∫ s in Set.Ioi 0, f i j s := by
    unfold f u
    simp only [div_mul_div_comm]
    rw [integral_mul_const, integral_K (hx i) (hx j)]
  simp_rw [he, ← integral_finsetSum univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum univ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  exact setIntegral_nonneg measurableSet_Ioi fun s _ => hpos (u s)

end QuadraticForms

end
end Collision.CubeRoot.Kernel
