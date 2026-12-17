module

public import Collision.CubeRootThinning
import Mathlib.Tactic

/-! # A common bias for the two partner budgets

The first cost is bounded by the change of a potential and the second
by an integral over the same interval. Minimize their weighted sum to
choose one law for both estimates.
-/

@[expose] public section
namespace Collision.CubeRoot.Sampling
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Only the total remaining increment must be nonnegative. -/
theorem integral_of_remaining (f g : (X → Bool) → ℝ) {r A : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1/4)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ A) (hg : ∀ m, 0 ≤ g m)
    (hi : ∀ m, g m ≤ remaining f m) :
    (∫ t in r..2*r, mean g t) ≤ A := by
  have hc : Continuous (fun t => ∑ i, mean (increment f i) t) :=
    continuous_finsetSum _ fun _ _ => continuous_mean _
  have hder := hc.intervalIntegrable (μ := MeasureTheory.volume) r (2*r)
  have step (t : ℝ) (ht : t ∈ Set.Icc r (2*r)) :
      mean g t ≤ ∑ i, mean (increment f i) t := by
    have ht0 := hr.le.trans ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hw := weight_nonneg (X := X) ht0 ht1.le
    have h0 : 0 ≤ mean g t := sum_nonneg fun m _ => mul_nonneg (hw m) (hg m)
    have hle : mean g t ≤ mean (remaining f) t :=
      sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hi m) (hw m)
    rw [mean_remaining] at hle
    have hn : 0 ≤ ∑ i, mean (increment f i) t := by
      by_contra! hneg
      exact (mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hneg).not_ge (h0.trans hle)
    exact hle.trans (mul_le_of_le_one_left hn (sub_le_self _ ht0))
  apply (intervalIntegral.integral_mono_on (by linarith)
    ((continuous_mean g).intervalIntegrable _ _) hder step).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => coins f t) hder]
  exact (sub_le_self _ (mean_bounds f hr.le (by linarith) hf).1).trans
    (mean_bounds f (by positivity) (by linarith) hf).2

theorem exists_joint_law (f g h : (X → Bool) → ℝ) {r A B : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1/4) (hA : 0 < A) (hB : 0 < B)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ A) (hg : ∀ m, 0 ≤ g m) (hh : ∀ m, 0 ≤ h m)
    (hi : ∀ m, g m ≤ ∑ i, if m i then 0 else increment f i m)
    (hint : (∫ t in r..2*r, mean h t) ≤ B*r) :
    ∃ L : MaskLaw X (Fin 1) (Fin 1) r,
      (∑ ω, L.weight ω * g ω.2.1) ≤ 2*A/r ∧ (∑ ω, L.weight ω * h ω.2.1) ≤ 2*B := by
  let cost (m : X → Bool) := B*r*g m + A*h m
  have expand {I : Type} [Fintype I] (w : I → ℝ) (D : I → X → Bool) :
      (∑ i, w i * cost (D i)) =
        B*r * (∑ i, w i * g (D i)) + A * ∑ i, w i * h (D i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold cost; ring
  have hmean (t) : mean cost t = B*r * mean g t + A * mean h t :=
    expand (weight t) id
  have hint' : (∫ t in r..2*r, mean cost t) ≤ 2*A*B*r := by
    simp_rw [hmean]
    have cg : Continuous (fun t => B*r * mean g t) := continuous_const.mul (continuous_mean g)
    have ch : Continuous (fun t => A * mean h t) := continuous_const.mul (continuous_mean h)
    rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _) (ch.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (integral_of_remaining f g hr hr' hf hg hi)
        (by positivity : 0 ≤ B*r)) (mul_le_mul_of_nonneg_left hint hA.le)).trans_eq (by ring)
  obtain ⟨L,hL⟩ := exists_law_of_integral cost hr hr' hint'
  rw [expand L.weight (fun ω => ω.2.1)] at hL
  have hn (u : (X → Bool) → ℝ) (hu : ∀ m, 0 ≤ u m) :
      0 ≤ ∑ ω, L.weight ω * u ω.2.1 :=
    sum_nonneg fun ω _ => mul_nonneg (L.weight_nonneg ω) (hu _)
  refine ⟨L, ?_, ?_⟩
  · apply (le_div_iff₀ hr).mpr
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith only [hL, mul_nonneg hA.le (hn h hh)]
  · apply (mul_le_mul_iff_right₀ hA).mp
    linarith only [hL, mul_nonneg (mul_nonneg hB.le hr.le) (hn g hg)]

end Collision.CubeRoot.Sampling
