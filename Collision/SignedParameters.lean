module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! The signed matrix estimate uses an explicit primitive, with endpoint
γ = 2 log 16. All numerical comparisons here are kernel checked. -/

@[expose] public section
namespace Collision.Tradeoff
open Real

private theorem arctan_cubic {x : ℝ} (hx : 0 ≤ x) : x - x^3/3 ≤ arctan x := by
  have h (y : ℝ) : HasDerivAt (fun z : ℝ => arctan z - z + z^3/3)
      (1/(1+y^2) - 1 + y^2) y := by
    convert ((hasDerivAt_arctan y).sub (hasDerivAt_id' y)).add
      (((hasDerivAt_id' y).pow 3).div_const 3) using 1
    norm_num
  have hm := monotone_of_hasDerivAt_nonneg h (by
    intro y
    change 0 ≤ 1/(1+y^2) - 1 + y^2
    field_simp
    nlinarith [sq_nonneg (y^2)])
  have h0 := hm hx
  simp only [arctan_zero] at h0
  linarith

private theorem primitive_derivative (a : ℝ) (ha : 0 < a) (hsq : a^2 = 5/2) (s : ℝ) :
    HasDerivAt (fun x : ℝ => (2/((36/5)*a)) *
        arctan (a * (sinh (x/2) / cosh (x/2))))
      (1 / ((36/5) * cosh (s/2)^2 + 18 * sinh (s/2)^2)) s := by
  have hd := (hasDerivAt_id' s).div_const 2
  have hc := cosh_pos (s/2)
  have ht : HasDerivAt (fun x : ℝ => sinh (x/2) / cosh (x/2))
      ((1/2) / cosh (s/2)^2) s := by
    convert hd.sinh.div hd.cosh hc.ne' using 1
    congr 1
    linarith only [cosh_sq_sub_sinh_sq (s/2)]
  have hden : 0 < (36/5) * cosh (s/2)^2 + 18 * sinh (s/2)^2 := by positivity
  convert ((ht.const_mul a).arctan.const_mul (2/((36/5)*a))) using 1
  field_simp
  linear_combination 36 * sinh (s/2)^2 * hsq

theorem signed_parameters :
    ∃ (γ : ℝ) (I : ℝ → ℝ), 0 ≤ γ ∧ I 0 = 0 ∧
    (∀ s : ℝ, HasDerivAt I
      (1 / ((36/5) * cosh (s/2)^2 + 18 * sinh (s/2)^2)) s) ∧
    0.176 ≤ I γ ∧ 18 / (2 * (36/5 + 18)) * (γ - (36/5) * I γ) ≤ 1.6 := by
  let a : ℝ := √(5/2)
  have ha : 0 < a := by unfold a; positivity
  have hasq : a^2 = 5/2 := Real.sq_sqrt (by norm_num)
  have ha1 : 1.581 ≤ a := by nlinarith
  have ha2 : a ≤ 1.582 := by nlinarith
  let γ := 2 * log 16
  let I (x : ℝ) := (2/((36/5)*a)) * arctan (a * (sinh (x/2) / cosh (x/2)))
  refine ⟨γ, I, mul_nonneg (by norm_num) (log_nonneg (by norm_num)), by simp [I],
    primitive_derivative a ha hasq, ?_⟩
  have hb : sinh (γ/2) / cosh (γ/2) = 255/257 := by
    rw [show γ/2 = log 16 by unfold γ; ring, sinh_eq, cosh_eq, exp_neg,
      exp_log (by norm_num : (0:ℝ)<16)]
    norm_num
  have h1 : arctan 1 + arctan 0.221 ≤ arctan (a*(255/257)) := by
    rw [arctan_add (by norm_num : (1:ℝ)*0.221 < 1), arctan_le_arctan_iff]
    linarith only [ha1]
  rw [arctan_one] at h1
  have hi : 0.176 ≤ I γ := by
    unfold I
    rw [hb, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [ha2, h1, Real.pi_gt_d4, arctan_cubic (by norm_num : (0:ℝ) ≤ 0.221)]
  have hg : γ = 8 * log 2 := by
    unfold γ
    rw [show (16:ℝ)=2^4 by norm_num, log_pow]
    norm_num
    ring
  exact ⟨hi, by linarith only [hi, hg, Real.log_two_lt_d9]⟩

end Collision.Tradeoff
