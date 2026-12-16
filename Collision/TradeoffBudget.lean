module

public import Collision.DiagonalStep
public import Collision.TradeoffArithmetic
import Mathlib.Tactic

/-! Scalar summation of the three costs of one block. All energies use the
unnormalized oracle differences, before division by (2b)^2. -/

@[expose] public section
namespace Collision.Tradeoff
open Real Finset

private theorem sqrt_scale {s : ℝ} (hs : 164 ≤ s) : 1 ≤ 0.08 * √s := by
  have hh : 12.5 ≤ √s := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 12.5 by norm_num)]
    apply Real.sqrt_le_sqrt
    linarith
  linarith

private theorem sqrt_three (b y c r : ℝ) (hb : 0 ≤ b) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hc : 2*c ≤ r^2) (e : ℝ) (he : e ≤ c*b^2*y^2) :
    √(2*e) ≤ r*b*y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [he, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ b^2*y^2)]

theorem weighted_sqrt_sum {S b : ℕ} (hs : 164 ≤ S) (L : ℕ → ℝ)
    (hl : ∀ r < b, L r ≤ 0.9 * r * (S:ℝ)) :
    2 * ∑ r ∈ range b, (√(L r) + √(r:ℝ)) ≤
      (4/3 : ℝ) * 1.029 * b * √(b:ℝ) * √(S:ℝ) := by
  have h1 := sqrt_scale (s := S) (by exact_mod_cast hs)
  have h (r : ℕ) (hr : r ∈ range b) :
      √(L r) + √(r:ℝ) ≤ 1.029 * √(S:ℝ) * √(r:ℝ) := by
    have hu : √(L r) ≤ 0.949 * √(S:ℝ) * √(r:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith only [hl r (mem_range.mp hr), (by positivity : 0 ≤ (S:ℝ)*r)]
    linarith only [hu, mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (r:ℝ))]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum h) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_sum]
  have h2 := (le_add_of_nonneg_right (Real.sqrt_nonneg (b:ℝ))).trans (sqrt_sum_trapezoid b)
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1.029*√(S:ℝ))]

/-- Scalar part of the block inequality. The old and new centered amplitudes
are compared before the final readout. -/
theorem block_budget {S t b : ℕ} (hs : 164 ≤ S) (ht : 0 < t)
    (hb : (b:ℝ) ≤ 2421/10000 * √(t:ℝ)) {X A x y : ℝ} (L : ℕ → ℝ)
    (hx : X ≤ 4*(b:ℝ)^2 * (12.9 * S * √(t:ℝ)))
    (ha : A ≤ 4*(b:ℝ)^2 * (5.2 * b * (S:ℝ)))
    (hl : ∀ r < b, L r ≤ 0.9 * r * (S:ℝ))
    (hp : y ≤ x + √(2*X) + √(2*A) + √(8*(b:ℝ)^3) +
      2 * ∑ r ∈ range b, (√(L r) + √(r:ℝ)))
    (hi : √2 + x ≤ budget S t) : √2 + y ≤ budget S (t+b) := by
  have hS := sqrt_scale (s := S) (by exact_mod_cast hs)
  have hb' : √(b:ℝ) ≤ 0.493 * √(√(t:ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hb, Real.sqrt_nonneg (t:ℝ)]
  have hu := sqrt_three b (√(S:ℝ)*√(√(t:ℝ))) (4*12.9) 10.16
    (by positivity) (by positivity) (by norm_num) (by norm_num) X (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith only [hx])
  have hv := sqrt_three b (√(S:ℝ)*√(b:ℝ)) (4*5.2) 6.45
    (by positivity) (by positivity) (by norm_num) (by norm_num) A (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith only [ha])
  have hw : √(8*(b:ℝ)^3) ≤ 2.829 * b * √(b:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [(by positivity : 0 ≤ (b:ℝ)^3)]
  have hd := mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ (b:ℝ)*√(b:ℝ))
  have he := mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ (b:ℝ)*√(S:ℝ))
  have hf : (14.14:ℝ) ≤ √200 := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 14.14 by norm_num)]
    apply Real.sqrt_le_sqrt
    norm_num
  have hg := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (b:ℝ)*√(S:ℝ)*√(√(t:ℝ)))
  apply le_trans _ (budget_step S t b ht)
  linarith only [hi, hp, hu, hv, hw, hd, he, hg, weighted_sqrt_sum hs L hl,
    (by positivity : 0 ≤ (b:ℝ)*√(S:ℝ)*√(√(t:ℝ)))]

end Collision.Tradeoff
