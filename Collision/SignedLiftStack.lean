module

public import Collision.DiagonalBlockEffect
public import Collision.SignedLiftBound
import Mathlib.Tactic

/-! The second quadratic estimate of (P3), directly on the filtered segment
operators. The input flags and discarded Kraus histories are not charged to
the accessible dimension. -/
@[expose] public section
namespace Collision.Circuit
open Finset Function Degree SignedLift
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B] {b : ℕ}

set_option maxHeartbeats 750000 in
private theorem first_stack (D : Circuit X Y Q B b) (H : X → Y) (z : X → Y)
    (v : X → Q → ℂ) :
    √(∑ p : AddressPair X, ∑ e, mass (D.diagFirst (v p.left) H p (z p.left) e)) ≤
      2 * b * √(∑ j, mass (v j)) := by
  induction D with
  | start => simp [diagFirst, mass]
  | @step r D O K ih =>
    let a (p : AddressPair X) e := shiftAt O (update H p.right (z p.left))
      (D.diagFirst (v p.left) H p (z p.left) e)
    let d (p : AddressPair X) e := changed O H p.right (z p.left)
      ((D.avoid p.left).runSegment (v p.left) H e)
    let pack (f : AddressPair X → Outcomes B r → Q → ℂ) :
        Register (AddressPair X × Outcomes B r × Q) :=
      WithLp.toLp 2 fun u => f u.1 u.2.1 u.2.2
    have hn (f) : ‖pack f‖^2 = ∑ p, ∑ e, mass (f p e) := by
      simp [pack, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, mass]
    have ha : ‖pack a‖ ≤ 2 * r * √(∑ j, mass (v j)) := by
      rw [← Real.sqrt_sq (norm_nonneg (pack a)), hn]
      simpa only [a, shift_mass] using ih
    have hd : ‖pack d‖ ≤ 2 * √(∑ j, mass (v j)) := by
      apply le_of_sq_le_sq _ (by positivity)
      have hm : 0 ≤ ∑ j, mass (v j) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      rw [hn, mul_pow, Real.sq_sqrt hm]
      let m (j i : X) := ∑ e, O.sector i ((D.avoid j).runSegment (v j) H e)
      have h0 j i : 0 ≤ m j i :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
      calc
        _ ≤ ∑ p : AddressPair X, 4 * m p.left p.right := by
          refine sum_le_sum fun p _ => ?_
          rw [show m p.left p.right = _ from rfl, mul_sum]
          exact sum_le_sum fun _ _ => mass_changed ..
        _ ≤ _ := by
          rw [← mul_sum, show (2:ℝ)^2 = 4 by norm_num]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply (Query.sum_pairs_le m h0).trans
          refine sum_le_sum fun j _ => ?_
          unfold m
          rw [sum_comm]
          exact (sum_le_sum fun _ _ => O.sum_sector_le _).trans ((D.avoid j).diagSegment_mass H (v j))
    have h : (∑ p : AddressPair X, ∑ e, mass ((D.step O K).diagFirst (v p.left) H p (z p.left) e))
        ≤ ‖pack a + pack d‖^2 := by
      rw [show pack a + pack d = pack (fun p e => a p e + d p e) from rfl, hn (fun p e => a p e + d p e)]
      refine sum_le_sum fun p _ => ?_
      change (∑ u : Outcomes B r × B, mass (K.map u.2 (a p u.1 + d p u.1))) ≤ _
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun u _ => K.trace_le (a p u + d p u)
    have hle := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq (norm_nonneg (pack a + pack d))] at hle
    apply (hle.trans (norm_add_le (pack a) (pack d))).trans
    push_cast
    linarith only [ha, hd]

private theorem delta_stack (D : Circuit X Y Q B b) (κ : B) (H : X → Y) (z : Y)
    (v : Q → ℂ) :
    (∑ i, ∑ e, mass (D.diagDelta v H i z e)) ≤ 4 * (b:ℝ)^2 * mass v := by
  classical
  have h := D.fixedProposals (Pi.single κ v) H (fun _ => z)
  rw [seed_diag_mass] at h
  simp only [changeEnergy, run_is_segment] at h
  refine le_trans ?_ h
  refine sum_le_sum fun i _ => Eq.le ?_
  exact (seed_diag_sum κ v (fun w e => mass (D.diagDelta w H i z e))
    (fun e => by simp [diagDelta, mass])).symm

/-- Stack all ordered pairs, allowing a different input and label per old address. -/
theorem diagAfter_stack (D : Circuit X Y Q B b) (κ : B) (H : X → Y)
    (z : X → Y) (v : X → Register Q) :
    (∑ p : AddressPair X, ‖D.diagAfterMap H p (z p.left) (v p.left)‖^2) ≤
      16 * (b:ℝ)^2 * ∑ j, ‖v j‖^2 := by
  let m j i := ∑ e, mass ((D.avoid j).diagDelta (v j).ofLp H i (z j) e)
  have h₁ := D.first_stack H z (fun j => (v j).ofLp)
  have he j : mass (v j).ofLp = ‖v j‖^2 := (PiLp.norm_sq_eq_of_L2 _ (v j)).symm
  have h₂ : (∑ p : AddressPair X, m p.left p.right) ≤ 4 * (b:ℝ)^2 * ∑ j, ‖v j‖^2 := by
    apply (Query.sum_pairs_le m (fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)).trans
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← he]
    exact (D.avoid j).delta_stack κ H (z j) (v j).ofLp
  simp only [he] at h₁
  replace h₁ := (Real.sqrt_le_iff.mp h₁).2
  rw [mul_pow, Real.sq_sqrt (by exact sum_nonneg fun _ _ => sq_nonneg _)] at h₁
  simp_rw [diagAfterMap_sq, diagAfter]
  have h (u w : Q → ℂ) : mass (u-w) ≤ 2 * (mass u + mass w) := by
    unfold mass
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Pi.sub_apply]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i) (w i)) 2,
      sq_nonneg (‖u i‖ - ‖w i‖)]
  apply (sum_le_sum (fun p _ => sum_le_sum (fun e _ =>
    h (D.diagFirst (v p.left).ofLp H p (z p.left) e)
      ((D.avoid p.left).diagDelta (v p.left).ofLp H p.right (z p.left) e)))).trans
  simp only [← mul_sum, sum_add_distrib]
  unfold m at h₂
  linarith

variable [Fintype Y] [Nonempty Y]

private theorem mean_after (D : Circuit X Y Q B b) (g : (X → Y) → Register Q)
    (p : AddressPair X) :
    (𝔼 H, ‖D.diagAfterMap H p (H p.left) (average p.left g H)‖^2) ≤
      𝔼 H, 𝔼 z, ‖D.diagAfterMap (update H p.left z) p z (g H)‖^2 := by
  rw [← Collision.resample p.left
    (fun H => ‖D.diagAfterMap H p (H p.left) (average p.left g H)‖^2)]
  simp only [update_self, average_update]
  rw [expect_comm, expect_comm (f := fun H z =>
    ‖D.diagAfterMap (update H p.left z) p z (g H)‖^2)]
  refine expect_le_expect fun z _ => ?_
  let f H := D.diagAfterMap (update H p.left z) p z (g H)
  have he (H) : D.diagAfterMap (update H p.left z) p z (average p.left g H) =
      average p.left f H := by
    let L := D.diagAfterMap (update H p.left z) p z
    change L (𝔼 a, g (update H p.left a)) = 𝔼 a, f (update H p.left a)
    simp only [f, update_idem]
    exact map_expect (L.toLinearMap.restrictScalars ℚ≥0) _ _
  simp_rw [he]
  have hn : 0 ≤ energy (center p.left f) := expect_nonneg fun _ _ => sq_nonneg _
  exact (le_add_of_nonneg_left hn).trans_eq (energy_split p.left f)

theorem diagA1_le [Nonempty B] (D : Circuit X Y Q B b) (hb : 0 < b)
    (g : (X → Y) → Register Q) :
    form D.diagA1 g ≤ 9/4 * form D.diagA0 g + 36/5 * q g := by
  let κ := Classical.arbitrary B
  let U H (p : AddressPair X) := D.diagAfterMap H p (H p.left)
  have h (H) (p) : ‖U H p (g H)‖^2 ≤
      9/4 * ‖U H p (average p.left g H)‖^2 + 9/5 * ‖U H p (center p.left g H)‖^2 := by
    have he : U H p (g H) = U H p (average p.left g H) + U H p (center p.left g H) := by
      rw [← map_add]
      change _ = U H p (average p.left g H + (g H - average p.left g H))
      congr 1; abel
    rw [he]
    generalize U H p (average p.left g H) = u
    generalize U H p (center p.left g H) = v
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2,
      sq_nonneg (5*‖u‖ - 4*‖v‖)]
  have ha := expect_le_expect (s := univ) fun H _ => sum_le_sum (s := univ) fun p _ => h H p
  simp only [sum_add_distrib, ← mul_sum, expect_add_distrib, ← mul_expect] at ha
  have h₁ := sum_le_sum (s := univ) fun p _ => D.mean_after g p
  rw [← expect_sum_comm, ← expect_sum_comm] at h₁
  have h₂ := expect_le_expect (s := univ) fun H _ =>
    D.diagAfter_stack κ H H (fun j => center j g H)
  rw [← mul_expect, expect_sum_comm (f := fun H j => ‖center j g H‖^2)] at h₂
  unfold form
  simp only [diagA1_quad, diagA0_quad, ← diagAfterMap_sq, ← expect_div]
  have hc : 0 < (4*(b:ℝ)^2) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
  unfold U at ha
  unfold q energy
  linarith only [ha,h₁,h₂]

end
end Collision.Circuit
