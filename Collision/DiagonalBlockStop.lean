module

public import Collision.DiagonalBlockStopMap
public import Collision.SignedLiftBound

/-! # The lower signed test estimate (P3)
On a table whose older cell was freshly sampled, the return term can
be bounded by the difference of two first-visit records. -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {b : ℕ}

theorem diagAfter_step (D : Circuit X Y Q B b) (O : Query X Y Q) (K : Instrument Q Q B)
    (v : Q → ℂ) (H : X → Y) (p : AddressPair X) (z : Y) (e : Outcomes B b) (k : B) :
    (D.step O K).diagAfter v H p z (e,k) =
    K.map k (shiftAt O (update H p.right z) (D.diagAfter v H p z e +
      keepSector O p.left ((D.avoid p.left).diagDelta v H p.right z e))) := by
  simp only [diagAfter,diagFirst,diagDelta,segment_avoid_step, ← map_sub]
  apply congrArg (K.map k)
  funext q
  by_cases hq : O.address q = some p.left
  · have hne : O.address q ≠ some p.right := by
      rw [hq]
      exact fun h => p.distinct (Option.some.inj h)
    simp [shiftAt, changed, keepSector, eraseSector, hq,O.perm_update_symm H p.right z q hne]
  · simp [shiftAt, changed, keepSector, eraseSector, hq]; abel

variable [DecidableEq B]

theorem diagAfter_stop (D : Circuit X Y Q B b) (κ : B)
    (v : Q → ℂ) (H : X → Y) (p : AddressPair X) (z : Y) :
    (∑ e, mass (D.diagAfter v (update H p.left z) p z e)) ≤ b *
      mass (D.stopVector p.left (update H p.right z) v - D.stopVector p.left H v) := by
  induction D with
  | start => simp [diagAfter, diagFirst, diagDelta, avoid, filtered, runSegment, mass]
  | @step b D O K ih =>
    rw [stop_diff]
    change (∑ e : Outcomes B b × B, _) ≤ _
    rw [Fintype.sum_prod_type]
    let A := D.diagAfter v (update H p.left z) p z
    let C := (D.avoid p.left).diagDelta v H p.right z
    have h (e : Outcomes B b) :
        (∑ k, mass ((D.step O K).diagAfter v (update H p.left z) p z (e,k))) ≤
        mass (A e + keepSector O p.left (C e)) := by
      simp only [diagAfter_step, avoid_delta D κ p]
      exact (K.trace_le _).trans_eq (shift_mass O _ _)
    refine (sum_le_sum fun e _ => h e).trans ?_
    by_cases hb : b = 0
    · subst b
      cases D
      simp [A, C, diagAfter, diagFirst, diagDelta, avoid, filtered, runSegment, keepSector, Query.sector, stopVector, mass]
    have he := sum_le_sum (s := univ) fun e _ =>
      add_mass (A e) (keepSector O p.left (C e)) (b:ℝ) (Nat.cast_nonneg _)
    simp only [sum_add_distrib, ← mul_sum, mass_keep, A, C, diagDelta] at he
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < b)
    apply he.trans
    push_cast
    linarith only [mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ b+1)]

variable [Fintype X] [Fintype Y] [Nonempty Y] [Nonempty B]

theorem diagA0_le (D : Circuit X Y Q B b) (hb : 0 < b) (g : (X → Y) → Register Q) :
    SignedLift.form D.diagA0 g ≤ 8 * SignedLift.q g + 4 * b * Degree.energy g := by
  refine le_trans ?_ (SignedLift.P2 D.stopMap D.stopMap_le D.stopMap_degree g)
  rw [SignedLift.form, ← expect_sum_comm]
  refine expect_le_expect fun H _ => ?_
  rw [D.diagA0_quad, ← expect_sum_comm, ← expect_sum_comm, expect_div]
  refine expect_le_expect fun z _ => ?_
  simp only [D.stopMap_diff, ← sum_div]
  let A (j i : X) := mass (D.stopVector j (update H i z) (g H).ofLp - D.stopVector j H (g H).ofLp)
  have he : (∑ p, ∑ e, mass (D.diagAfter (g H).ofLp (update H p.left z) p z e)) ≤
      b * (∑ i, ∑ j, A j i) := by
    apply (sum_le_sum fun p _ => D.diagAfter_stop (Classical.arbitrary B) (g H).ofLp H p z).trans
    rw [← mul_sum, sum_comm (f := fun i j => A j i)]
    exact mul_le_mul_of_nonneg_left (Query.sum_pairs_le A (fun j i => by unfold A mass; positivity))
      (Nat.cast_nonneg _)
  apply (div_le_div_of_nonneg_right he (by positivity)).trans_eq
  dsimp [A]
  field_simp

end
end Collision.Circuit
