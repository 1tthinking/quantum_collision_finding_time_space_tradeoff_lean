module

public import Collision.CubeRootKernelIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-! # Real moments of the exponential comparison features

The exponential integral supplies the moments of the first variable.
The second variable contributes a common rational factor. The mixed
moment is the multiplier required by the commutator identity.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real Set MeasureTheory
noncomputable section

variable {x y a r : ℝ}

/-- All integer moments in the first variable. -/
theorem integral_moment (n : ℕ) (ha : 0 < a) :
    (∫ s : ℝ in Ioi 0, s^n * exp (-a*s)) = (n.factorial : ℝ) / a^(n+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n:ℝ)+1) (by positivity) ha
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, ← Nat.cast_add_one] at h
  simpa only [Real.rpow_natCast, neg_mul, div_eq_inv_mul, mul_one, inv_pow] using h

theorem integrable_moment (n : ℕ) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s^n * exp (-a*s)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_moment n ha]
  positivity

theorem moment_zero (hx : 0 < x) (hy : 0 < y) :
    (∫ s : ℝ in Ioi 0, exp (-(x+y)*s)) = 1 / (x+y) := by
  simpa using integral_moment 0 (add_pos hx hy)

theorem moment_one (hx : 0 < x) (hy : 0 < y) :
    (∫ s : ℝ in Ioi 0, 2*y*s*exp (-(x+y)*s)) = 2*y/(x+y)^2 := by
  have h := integral_moment 1 (add_pos hx hy)
  simp only [pow_one] at h
  simp_rw [mul_assoc (2*y) _ _, integral_const_mul, h]
  norm_num [div_eq_mul_inv]

theorem moment_two (hx : 0 < x) (hy : 0 < y) :
    (∫ s : ℝ in Ioi 0, 4*x*y*s^2*exp (-(x+y)*s)) = 8*x*y/(x+y)^3 := by
  simp_rw [mul_assoc (4*x*y) _ _, integral_const_mul, integral_moment 2 (add_pos hx hy)]
  norm_num [Nat.factorial]
  field_simp
  ring

def featureG (x s r : ℝ) := √2 * x * √(s*r) * exp (-s*x) / (x+r)

def featureF (x s r : ℝ) := 2*s*x * featureG x s r

/-- Common density for the outer integral. Both logarithmic factors
`1/s` and `1/r` have been included in the inner integral. -/
def gramDensity (x y r : ℝ) := 2*x*y / ((x+r)*(y+r)*(x+y))

theorem featureG_mul {s : ℝ} (hs : 0 < s) (hr : 0 < r) (x y : ℝ) :
    featureG x s r * featureG y s r / (s*r) =
      2*x*y / ((x+r)*(y+r)) * exp (-(x+y)*s) := by
  have he : exp (-(x+y)*s) = exp (-s*x) * exp (-s*y) := by
    rw [← exp_add]
    congr 1
    ring
  rw [featureG, featureG, he]
  field_simp
  ring_nf
  simp only [sq_sqrt (by positivity : 0 ≤ s*r), sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem gramGG_inner (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, featureG x s r * featureG y s r / (s*r)) = gramDensity x y r := by
  apply (setIntegral_congr_fun measurableSet_Ioi fun s hs => featureG_mul hs hr x y).trans
  rw [integral_const_mul, moment_zero hx hy, gramDensity]
  field_simp

theorem gramGF_inner (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, featureG x s r * featureF y s r / (s*r)) =
      2*y/(x+y) * gramDensity x y r := by
  have he (s : ℝ) (hs : s ∈ Ioi 0) :
      featureG x s r * featureF y s r / (s*r) =
        2*x*y / ((x+r)*(y+r)) * (2*y*s * exp (-(x+y)*s)) := by
    rw [featureF, mul_left_comm, mul_div_assoc, featureG_mul hs hr]
    ring
  apply (setIntegral_congr_fun measurableSet_Ioi he).trans
  rw [integral_const_mul, moment_one hx hy, gramDensity]
  field_simp

theorem gramFF_inner (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, featureF x s r * featureF y s r / (s*r)) =
      8*x*y/(x+y)^2 * gramDensity x y r := by
  have he (s : ℝ) (hs : s ∈ Ioi 0) :
      featureF x s r * featureF y s r / (s*r) =
        2*x*y / ((x+r)*(y+r)) * (4*x*y*s^2 * exp (-(x+y)*s)) := by
    rw [featureF, featureF, mul_mul_mul_comm (2*s*x), mul_div_assoc, featureG_mul hs hr]
    ring
  apply (setIntegral_congr_fun measurableSet_Ioi he).trans
  rw [integral_const_mul, moment_two hx hy, gramDensity]
  field_simp

theorem K_sqrt (hx : 0 < x) (hy : 0 < y) :
    2 * √x * √y / (x+y) * K (√x) (√y) = K x y := by
  by_cases h : x = y
  · subst y
    rw [K_self, K_self, mul_one, mul_assoc, ← sq, sq_sqrt hx.le]
    field_simp
    ring
  have h' : √x ≠ √y := by
    intro he
    exact h ((sq_sqrt hx.le).symm.trans ((congrArg (· ^ 2) he).trans (sq_sqrt hy.le)))
  rw [K, K, ite_eq_right h', ite_eq_right h, log_div (by positivity) (by positivity),
    log_sqrt hx.le, log_sqrt hy.le, log_div hx.ne' hy.ne', sq_sqrt hx.le, sq_sqrt hy.le, sq_sub_sq]
  have hd : x - y ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring_nf
  rw [sq_sqrt hx.le, sq_sqrt hy.le]
  ring

theorem gramDensity_eq (hx : 0 < x) (hy : 0 < y) :
    gramDensity x y = fun r => 2 * √x * √y / (x+y) *
      (√x * √y / ((r + (√x)^2)*(r + (√y)^2))) := by
  funext r
  rw [gramDensity, sq_sqrt hx.le, sq_sqrt hy.le, add_comm r x, add_comm r y,
    div_mul_div_comm, mul_comm (x+y)]
  congr 1
  ring_nf
  rw [sq_sqrt hx.le, sq_sqrt hy.le]

theorem integrable_gramDensity (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (gramDensity x y) (Ioi 0) := by
  rw [gramDensity_eq hx hy]
  exact (integrable_K (sqrt_pos.mpr hx) (sqrt_pos.mpr hy)).const_mul _

theorem integral_gramDensity (hx : 0 < x) (hy : 0 < y) :
    (∫ r : ℝ in Ioi 0, gramDensity x y r) = K x y := by
  rw [gramDensity_eq hx hy, integral_const_mul, integral_K (sqrt_pos.mpr hx) (sqrt_pos.mpr hy),
    K_sqrt hx hy]

theorem gramGG (hx : 0 < x) (hy : 0 < y) :
    (∫ r : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0, featureG x s r * featureG y s r / (s*r)) =
      K x y := by
  rw [← integral_gramDensity hx hy]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => gramGG_inner hx hy hr

theorem gramGF (hx : 0 < x) (hy : 0 < y) :
    (∫ r : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0, featureG x s r * featureF y s r / (s*r)) =
      2*y/(x+y) * K x y := by
  rw [← integral_gramDensity hx hy, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => gramGF_inner hx hy hr

theorem gramFF (hx : 0 < x) (hy : 0 < y) :
    (∫ r : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0, featureF x s r * featureF y s r / (s*r)) =
      8*x*y/(x+y)^2 * K x y := by
  rw [← integral_gramDensity hx hy, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => gramFF_inner hx hy hr

theorem integrable_GG_inner (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    IntegrableOn (fun s => featureG x s r * featureG y s r / (s*r)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gramGG_inner hx hy hr, gramDensity]
  positivity

theorem integrable_GF_inner (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    IntegrableOn (fun s => featureG x s r * featureF y s r / (s*r)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gramGF_inner hx hy hr, gramDensity]
  positivity

theorem integrable_FF_inner (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    IntegrableOn (fun s => featureF x s r * featureF y s r / (s*r)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [gramFF_inner hx hy hr, gramDensity]
  positivity

theorem integrable_GG (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun r => ∫ s : ℝ in Ioi 0, featureG x s r * featureG y s r / (s*r))
      (Ioi 0) := by
  exact (integrable_gramDensity hx hy).congr_fun
    (fun _ hr => (gramGG_inner hx hy hr).symm) measurableSet_Ioi

theorem integrable_GF (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun r => ∫ s : ℝ in Ioi 0, featureG x s r * featureF y s r / (s*r))
      (Ioi 0) := by
  exact IntegrableOn.congr_fun ((integrable_gramDensity hx hy).const_mul (2*y/(x+y)))
    (fun _ hr => (gramGF_inner hx hy hr).symm) measurableSet_Ioi

theorem integrable_FF (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun r => ∫ s : ℝ in Ioi 0, featureF x s r * featureF y s r / (s*r))
      (Ioi 0) := by
  exact IntegrableOn.congr_fun ((integrable_gramDensity hx hy).const_mul (8*x*y/(x+y)^2))
    (fun _ hr => (gramFF_inner hx hy hr).symm) measurableSet_Ioi

end
end Collision.CubeRoot.Kernel
