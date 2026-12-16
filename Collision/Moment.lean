module

public import Collision.Uniform
public import Mathlib.Analysis.Normed.Group.Basic

/-! A direct extraction proof in truth-table coordinates. Forcing equality at a
reported pair gives one mixed difference and three ordinary evaluations. The latter
each have the original oracle law, even when the reported pair is oracle-dependent:
we condition on the report by keeping its subnormalized amplitude. -/

@[expose] public section

namespace Collision

open scoped BigOperators
open Function Finset

variable {X Y R E : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype R] [NormedAddCommGroup E]

/-- Simultaneously replace the two outputs at `q` by `z` and take the second difference. -/
def mixedDiff (f : (X → Y) → E) (q : AddressPair X) (H : X → Y) (z : Y) : E :=
  f (update (update H q.left z) q.right z) - f (update H q.left z) -
    f (update H q.right z) + f H

/-- The pair case of (3.9), with equality weight `M · 1[a=b]`. Averaging that
weight against two independent labels leaves one common uniform label `z`. -/
noncomputable def pairMoment (ψ : (X → Y) → R → E) : ℝ :=
  ∑ r, ∑ q : AddressPair X, 𝔼 H, 𝔼 z, ‖mixedDiff (fun G => ψ G r) q H z‖ ^ 2

private theorem four_terms (a b c d : E) :
    ‖a‖ ^ 2 ≤ 4 * (‖a - b - c + d‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  let v := a - b - c + d
  have ha : a = ((v + b) + c) - d := by dsimp [v]; abel
  have h : ‖a‖ ≤ ‖v‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a‖ = ‖((v + b) + c) - d‖ := congrArg norm ha
         _ ≤ ‖(v + b) + c‖ + ‖d‖ := norm_sub_le ..
         _ ≤ _ := by linarith [norm_add_le (v+b) c, norm_add_le v b]
  change _ ≤ 4 * (‖v‖ ^ 2 + _ + _ + _)
  have hsq := pow_le_pow_left₀ (norm_nonneg a) h 2
  nlinarith only [hsq, sq_nonneg (‖v‖ - ‖b‖), sq_nonneg (‖v‖ - ‖c‖),
    sq_nonneg (‖v‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

omit [DecidableEq Y] [Nonempty Y] [Fintype X] [Fintype Y] in
/-- The four-point difference costs at most four times the sum of the four energies. -/
theorem mixedDiff_sq_le (f : (X → Y) → E) (q : AddressPair X) (H : X → Y) (z : Y) :
    ‖mixedDiff f q H z‖ ^ 2 ≤ 4 * (‖f (update (update H q.left z) q.right z)‖ ^ 2 +
      ‖f (update H q.left z)‖ ^ 2 + ‖f (update H q.right z)‖ ^ 2 + ‖f H‖ ^ 2) := by
  let b := f (update H q.left z)
  let c := f (update H q.right z)
  have he : mixedDiff f q H z - (-b) - (-c) + (-f H) = f (update (update H q.left z) q.right z) := by
    dsimp only [mixedDiff, b, c]; abel
  simpa only [he, norm_neg] using four_terms (mixedDiff f q H z) (-b) (-c) (-f H)

private theorem extract_report (q : AddressPair X) (f : (X → Y) → E) :
    (Fintype.card Y : ℝ) * (𝔼 H, if H q.left = H q.right then ‖f H‖ ^ 2 else 0) ≤
      4 * ((𝔼 H, 𝔼 z, ‖mixedDiff f q H z‖ ^ 2) + 3 * 𝔼 H, ‖f H‖ ^ 2) := by
  rw [forceEquality q (fun H => ‖f H‖ ^ 2), ← mul_div_assoc, mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  have hb := expect_le_expect (s := (univ : Finset (X → Y))) (fun H _ =>
    expect_le_expect (s := (univ : Finset Y)) (fun z _ =>
      four_terms (f (update (update H q.left z) q.right z)) (f (update H q.left z))
        (f (update H q.right z)) (f H)))
  apply hb.trans
  simp_rw [← mul_expect, expect_add_distrib]
  simp only [Fintype.expect_const, mixedDiff]
  rw [resample q.left (fun G => ‖f G‖ ^ 2), resample q.right (fun G => ‖f G‖ ^ 2)]
  linarith

/-- The success probability times `M` is at most four times the equality moment
plus twelve times the total probability of a valid report. -/
theorem success_le_pairMoment (pair : R → AddressPair X) (ψ : (X → Y) → R → E)
    (unit_mass : ∀ H, ∑ r, ‖ψ H r‖ ^ 2 ≤ 1) :
    (Fintype.card Y : ℝ) * success pair (fun H r => ‖ψ H r‖ ^ 2) ≤ 4 * (pairMoment ψ + 3) := by
  unfold success
  rw [expect_sum_comm, mul_sum]
  have hm : (∑ r, 𝔼 H, ‖ψ H r‖ ^ 2) ≤ 1 := by
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty (fun H _ => unit_mass H)
  calc
    _ ≤ ∑ r, 4 * ((𝔼 H, 𝔼 z, ‖mixedDiff (fun G => ψ G r) (pair r) H z‖ ^ 2) +
          3 * 𝔼 H, ‖ψ H r‖ ^ 2) := sum_le_sum fun r _ => extract_report _ _
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add _ (by linarith only [hm])
      apply sum_le_sum
      intro r _
      apply single_le_sum (f := fun q => 𝔼 H, 𝔼 z, ‖mixedDiff (fun G => ψ G r) q H z‖ ^ 2) _ (mem_univ _)
      exact fun q _ => expect_nonneg fun H _ => expect_nonneg fun z _ => sq_nonneg _

end Collision
