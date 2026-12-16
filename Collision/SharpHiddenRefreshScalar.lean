module

public import Collision.SharpHiddenRefresh
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Scalar refresh of a finite table. The product rule at zero leaves exactly
one refreshed address per summand. Along the negative real axis the coefficients
are probabilities, so every bounded scalar test stays bounded. -/
@[expose] public section
namespace Collision.HiddenLift
open Finset Function
open scoped BigOperators
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem refresh_differentiable (w : Y → ℝ) (g : (X → Y) → ℂ) (G : X → Y) :
    Differentiable ℂ (fun z => refresh w z g G) := by
  unfold refresh entry
  simp only [div_eq_mul_inv]
  fun_prop

private theorem entry_zero (w : Y → ℝ) (a b : Y) :
    entry w 0 a b = if a=b then 1 else 0 := by
  simp [entry]

theorem refresh_zero (w : Y → ℝ) (g : (X → Y) → ℂ) (G : X → Y) :
    refresh w 0 g G = g G := by
  simp only [refresh, entry_zero, Fintype.prod_ite_zero, prod_const_one, ← funext_iff,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

private theorem entry_deriv (w : Y → ℝ) (hw : 0 < 𝔼 y, w y) (a b : Y) :
    HasDerivAt (fun z => entry w z a b)
      (((𝔼 y, w y : ℝ) : ℂ) * (if a=b then 1 else 0) - (w b:ℂ) / Fintype.card Y) 0 := by
  let m : ℂ := ((𝔼 y, w y : ℝ) : ℂ)
  have hm : m ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have h := ((hasDerivAt_id' (0:ℂ)).const_mul m).cexp
  apply ((h.mul_const (if a=b then 1 else 0)).add
    (((h.const_sub 1).mul_const (w b:ℂ)).div_const (m * Fintype.card Y))).congr_deriv
  change _ = m * _ - _
  simp only [mul_zero, Complex.exp_zero, one_mul, mul_one]
  rw [neg_mul, neg_div, mul_div_mul_left _ _ hm, sub_eq_add_neg]

private theorem one_fiber (i : X) (G : X → Y) (f : (X → Y) → ℂ) :
    (∑ H, (∏ j ∈ univ.erase i, if G j = H j then (1:ℂ) else 0) * f H) =
      ∑ y, f (update G i y) := by
  let u := fun y : Y => update G i y
  have hu : Injective u := fun a b h => by
    simpa [u] using congrFun h i
  have hv (H : X → Y) (hH : H ∉ univ.image u) :
      (∏ j ∈ univ.erase i, if G j = H j then (1:ℂ) else 0) * f H = 0 := by
    by_cases h : ∀ j ∈ univ.erase i, G j = H j
    · exfalso
      apply hH
      refine mem_image.mpr ⟨H i,mem_univ _,?_⟩
      funext j
      by_cases hj : j = i
      · simp [u,hj]
      · simp [u,update_of_ne hj,h j (mem_erase.mpr ⟨hj,mem_univ _⟩)]
    · rw [prod_ite_zero, ite_eq_right h, zero_mul]
  rw [← sum_subset (subset_univ (univ.image u)) (fun H _ hH => hv H hH), sum_image hu.injOn]
  refine sum_congr rfl fun y _ => ?_
  have hy (j : X) (hj : j ∈ univ.erase i) : G j = u y j :=
    (update_of_ne (mem_erase.mp hj).1 _ _).symm
  rw [prod_ite_zero, ite_eq_left hy, prod_const_one, one_mul]

private theorem refresh_deriv_zero (w : Y → ℝ) (hw : 0 < 𝔼 y, w y)
    (g : (X → Y) → ℂ) (G : X → Y) :
    deriv (fun z => refresh w z g G) 0 =
    ∑ i, (((𝔼 y, w y : ℝ) : ℂ) * g G -
      ∑ y, (w y:ℂ) / Fintype.card Y * g (update G i y)) := by
  let d (a b : Y) := ((𝔼 y, w y : ℝ) : ℂ) * (if a=b then 1 else 0) - (w b:ℂ) / Fintype.card Y
  have h (H : X → Y) : HasDerivAt (fun z => (∏ i, entry w z (G i) (H i)) * g H)
      ((∑ i, (∏ j ∈ univ.erase i, entry w 0 (G j) (H j)) • d (G i) (H i)) * g H) 0 :=
    (HasDerivAt.fun_finsetProd (f := fun i z => entry w z (G i) (H i))
      (fun i _ => entry_deriv w hw (G i) (H i))).mul_const _
  unfold refresh
  rw [(HasDerivAt.fun_sum (u := univ) (fun H _ => h H)).deriv]
  simp only [entry_zero, smul_eq_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [one_fiber i G (fun H => d (G i) (H i) * g H)]
  simp only [d, update_self, sub_mul, sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, ite_true, update_eq_self]

theorem refresh_deriv_re_zero (w : Y → ℝ) (hw : 0 < 𝔼 y, w y)
    (g : (X → Y) → ℝ) (G : X → Y) :
    (deriv (fun z => refresh w z (fun H => (g H:ℂ)) G) 0).re =
      ∑ i, 𝔼 y, w y * (g G - g (update G i y)) := by
  rw [refresh_deriv_zero w hw, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Complex.sub_re, Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re, Fintype.expect_eq_sum_div_card, sum_mul,
    mul_sub, sum_sub_distrib, div_mul_eq_mul_div, sum_div, sub_div]

private def transition (w : Y → ℝ) (x : ℝ) (a b : Y) : ℝ :=
  let m := 𝔼 y, w y
  Real.exp (m*x) * (if a=b then 1 else 0) +
    (1-Real.exp (m*x)) * w b / (m * Fintype.card Y)

private theorem transition_ofReal (w : Y → ℝ) (x : ℝ) (a b : Y) :
    entry w (x:ℂ) a b = (transition w x a b:ℂ) := by
  unfold entry transition
  split <;> simp

variable [Nonempty Y]

private theorem transition_sum (w : Y → ℝ) (hw : 0 < 𝔼 y, w y) (x : ℝ) (a : Y) :
    ∑ b, transition w x a b = 1 := by
  let m := 𝔼 y, w y
  have hn : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (∑ y, w y) = m * Fintype.card Y := by
    rw [show m = (∑ y, w y) / Fintype.card Y from Fintype.expect_eq_sum_div_card _,
      div_mul_cancel₀ _ hn]
  change (∑ b, (Real.exp (m*x) * (if a=b then 1 else 0) +
    (1-Real.exp (m*x)) * w b / (m * Fintype.card Y))) = 1
  rw [sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum, he,
    mul_div_cancel_right₀ _ (mul_ne_zero (show m ≠ 0 from hw.ne') hn)]
  simp

theorem refresh_neg (w : Y → ℝ) (hW : ∀ y, 0 ≤ w y) (hw : 0 < 𝔼 y, w y)
    (g : (X → Y) → ℝ) (hg : ∀ H, |g H| ≤ 1) (G : X → Y) (x : ℝ) (hx : x ≤ 0) :
    (refresh w x (fun H => (g H:ℂ)) G).im = 0 ∧
    ‖refresh w x (fun H => (g H:ℂ)) G‖ ≤ 1 := by
  let u (H : X → Y) := ∏ i, transition w x (G i) (H i)
  have hn (H) : 0 ≤ u H := by
    refine prod_nonneg fun i _ => ?_
    have h : 0 ≤ 1 - Real.exp ((𝔼 y, w y) * x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw.le hx))
    unfold transition
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (by split <;> norm_num))
      (div_nonneg (mul_nonneg h (hW _)) (mul_nonneg hw.le (Nat.cast_nonneg _)))
  have he : ∑ H, u H = 1 := by
    unfold u
    rw [← Fintype.prod_sum (κ := fun _ : X => Y) (fun i y => transition w x (G i) y)]
    simp [transition_sum w hw]
  have ha : refresh w x (fun H => (g H:ℂ)) G = ((∑ H, u H * g H : ℝ) : ℂ) := by
    simp only [refresh, u, transition_ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  rw [ha, Complex.ofReal_im, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨rfl, (abs_sum_le_sum_abs _ _).trans ?_⟩
  apply le_trans _ he.le
  exact sum_le_sum fun H _ => by rw [abs_mul, abs_of_nonneg (hn H)]; exact mul_le_of_le_one_right (hn H) (hg H)

end
end Collision.HiddenLift
