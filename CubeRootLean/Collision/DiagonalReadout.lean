module

public import Collision.Diagonal
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! Extract the equality-diagonal moment from actual report amplitudes.
The two orderings of a pair have identical centered coefficients, so charging
an ordered report costs only one copy of its unordered pair. -/

@[expose] public section
namespace Collision
open Finset Function Degree
open scoped BigOperators
noncomputable section

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype R]

private theorem report_triangle (a b : R → (X → Y) → Y → ℂ) :
    √(∑ r, 𝔼 H, 𝔼 z, ‖a r H z‖ ^ 2) ≤
    √(∑ r, 𝔼 H, 𝔼 z, ‖a r H z - b r H z‖ ^ 2) +
    √(∑ r, 𝔼 H, 𝔼 z, ‖b r H z‖ ^ 2) := by
  let pack (u : R → (X → Y) → Y → ℂ) :
      PiLp 2 (fun _ : R × (X → Y) × Y => ℂ) :=
    WithLp.toLp 2 fun p => u p.1 p.2.1 p.2.2
  have he (u : R → (X → Y) → Y → ℂ) :
      √(∑ r, 𝔼 H, 𝔼 z, ‖u r H z‖ ^ 2) =
      ‖pack u‖ / √(Fintype.card Y * Fintype.card (X → Y) : ℝ) := by
    simp only [Fintype.expect_eq_sum_div_card, ← sum_div, div_div]
    rw [Real.sqrt_div (by positivity)]
    simp [pack, PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
  rw [he a, he (fun r H z => a r H z - b r H z), he b, ← add_div]
  exact div_le_div_of_nonneg_right (norm_le_norm_sub_add (pack a) (pack b)) (Real.sqrt_nonneg _)

private theorem report_diagonal_le (p : AddressPair X) (f : (X → Y) → ℂ) :
    (𝔼 H, 𝔼 z, ‖diagDiff f p H z‖ ^ 2) ≤
    (∑ q : AddressPair X, 𝔼 H, 𝔼 z, ‖diagDiff f q H z‖ ^ 2) / 2 := by
  let e (q : AddressPair X) := 𝔼 H, 𝔼 z, ‖diagDiff f q H z‖ ^ 2
  have hp : p ≠ p.swap := fun h => p.distinct (congrArg AddressPair.left h)
  have h := sum_le_sum_of_subset_of_nonneg (f := e)
    (subset_univ ({p, p.swap} : Finset (AddressPair X)))
    (fun _ _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _)
  have hs : e p.swap = e p := by simp only [e, diagDiff_swap]
  rw [sum_pair hp, hs] at h
  change e p ≤ (∑ q, e q) / 2
  linarith

variable [Nonempty Y]

/-- The discarded part consists of a row mean and the column mean of the row
residual. Each has its ordinary uniform law, even on the equality diagonal. -/
theorem diagDiff_error (p : AddressPair X) (f : (X → Y) → ℂ) :
    (𝔼 H, 𝔼 z, ‖f (update (update H p.left z) p.right z) - diagDiff f p H z‖ ^ 2)
      ≤ 2 * energy f := by
  let a := average p.right f
  let b := average p.left (center p.right f)
  have h (H : X → Y) (z : Y) :
      f (update (update H p.left z) p.right z) - diagDiff f p H z =
      a (update H p.left z) + b (update H p.right z) := by
    let G := update (update H p.left z) p.right z
    have ha : a G = a (update H p.left z) := average_update _ _ _ _
    have hb : b G = b (update H p.right z) := by
      unfold G
      rw [update_comm p.distinct]
      exact average_update _ _ _ _
    change f G - (f G - a G - b G) = _
    rw [ha, hb]
    abel
  simp_rw [h]
  have ht (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2,
      sq_nonneg (‖u‖ - ‖v‖)]
  apply (expect_le_expect (s := (univ : Finset (X → Y))) fun H _ =>
    expect_le_expect (s := (univ : Finset Y)) fun z _ =>
      ht (a (update H p.left z)) (b (update H p.right z))).trans
  simp only [← mul_expect, expect_add_distrib]
  rw [resample p.left (fun G => ‖a G‖ ^ 2), resample p.right (fun G => ‖b G‖ ^ 2)]
  change 2 * (energy (average p.right f) + energy (average p.left (center p.right f))) ≤ _
  have hn : 0 ≤ energy (center p.left (center p.right f)) :=
    expect_nonneg fun _ _ => sq_nonneg _
  linarith only [energy_split p.right f, energy_split p.left (center p.right f), hn]

variable [DecidableEq Y]

/-- Equality extraction for arbitrary subnormalized report amplitudes. -/
theorem success_le_diagMoment (pair : R → AddressPair X) (ψ : (X → Y) → R → ℂ)
    (unit_mass : ∀ H, ∑ r, ‖ψ H r‖ ^ 2 ≤ 1) :
    √((Fintype.card Y : ℝ) * success pair (fun H r => ‖ψ H r‖ ^ 2)) ≤
      √2 + √(diagMoment ψ) := by
  let a (r : R) (H : X → Y) (z : Y) :=
    ψ (update (update H (pair r).left z) (pair r).right z) r
  let b (r : R) := diagDiff (fun G => ψ G r) (pair r)
  have he : (Fintype.card Y : ℝ) * success pair (fun H r => ‖ψ H r‖ ^ 2) =
      ∑ r, 𝔼 H, 𝔼 z, ‖a r H z‖ ^ 2 := by
    unfold success
    rw [expect_sum_comm, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [forceEquality (pair r) (fun H => ‖ψ H r‖ ^ 2), ← mul_div_assoc,
      mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  rw [he]
  apply (report_triangle a b).trans
  refine add_le_add (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
  · apply (sum_le_sum (s := univ) fun r _ =>
      diagDiff_error (pair r) (fun H => ψ H r)).trans
    rw [← mul_sum]
    simp only [energy, ← expect_sum_comm]
    exact (mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun H _ => unit_mass H)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)
  · unfold diagMoment
    rw [sum_div]
    exact sum_le_sum fun r _ => report_diagonal_le (pair r) (fun H => ψ H r)

/-- The success probability of a quantum algorithm is controlled by the
centered diagonal norm at its final cut, before the readout instrument. -/
theorem Algorithm.extract_diagonal {T S : ℕ} (A : Algorithm X Y R T S) (pair : R → AddressPair X) :
    √((Fintype.card Y : ℝ) * success pair A.reportProb) ≤ √2 + A.circuit.diagonal A.init := by
  let ψ (H : X → Y) (p : R × A.Env) := A.amp H p.1 p.2
  have hs : success pair A.reportProb = success (fun p : R × A.Env => pair p.1)
      (fun H p => ‖ψ H p‖ ^ 2) := by
    unfold success
    refine expect_congr rfl fun H _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    by_cases h : H (pair r).left = H (pair r).right <;> simp [h, Algorithm.reportProb, ψ]
  have hn (H : X → Y) : ∑ p, ‖ψ H p‖ ^ 2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact A.sum_reportProb_le_one H
  rw [hs]
  apply (success_le_diagMoment _ ψ hn).trans
  exact add_le_add le_rfl (Real.sqrt_le_sqrt
    (diagMoment_instrument A.readout (fun H => A.circuit.run A.init H)))

end
end Collision
