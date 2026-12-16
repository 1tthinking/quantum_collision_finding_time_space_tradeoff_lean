module

public import Collision.Progress
public import Collision.PairSum

/-! # The query-only branch of the database moment bound

One oracle call propagates the second difference isometrically. Its two new terms
come from changing the query at one address while the prefix depends on the other.
Summing the disjoint address sectors costs the total single-coordinate influence.
-/

@[expose] public section

namespace Collision
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q : Type} [DecidableEq X] [Fintype Q]

def shiftAt (O : Query X Y Q) (H : X → Y) (v : Q → ℂ) : Q → ℂ :=
  fun k => v ((O.perm H).symm k)

def changed (O : Query X Y Q) (H : X → Y) (i : X) (z : Y) (v : Q → ℂ) : Q → ℂ :=
  shiftAt O (update H i z) v - shiftAt O H v

omit [DecidableEq X] in
theorem shift_mass (O : Query X Y Q) (H : X → Y) (v : Q → ℂ) :
    mass (shiftAt O H v) = mass v :=
  (O.perm H).symm.sum_comp (fun k => ‖v k‖ ^ 2)

private theorem shift_sector (O : Query X Y Q) (H : X → Y) (i : X) (v : Q → ℂ) :
    O.sector i (shiftAt O H v) = O.sector i v := by
  unfold Query.sector shiftAt
  simpa only [O.address_perm_symm] using
    (O.perm H).symm.sum_comp (fun k => if O.address k = some i then ‖v k‖ ^ 2 else 0)

theorem mass_changed (O : Query X Y Q) (H : X → Y) (i : X) (z : Y) (v : Q → ℂ) :
    mass (changed O H i z v) ≤ 4 * O.sector i v := by
  let u := shiftAt O (update H i z) v
  let w := shiftAt O H v
  have h : mass (u - w) ≤ 2 * (O.sector i u + O.sector i w) := by
    unfold mass Query.sector
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : O.address k = some i
    · simp only [hk, ite_true, Pi.sub_apply]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u k) (w k)) 2,
        sq_nonneg (‖u k‖ - ‖w k‖)]
    · simp [hk, u, w, shiftAt, O.perm_update_symm H i z k hk]
  change mass (u - w) ≤ _
  simp only [u, w, shift_sector] at h
  linarith

private theorem product_rule (O : Query X Y Q) (ψ : (X → Y) → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) :
    mixedDiff (fun G => shiftAt O G (ψ G)) p H z =
      shiftAt O (update (update H p.left z) p.right z) (mixedDiff ψ p H z) +
      (changed O H p.left z (ψ (update H p.right z) - ψ H) +
       changed O H p.right z (ψ (update H p.left z) - ψ H)) := by
  funext k
  cases h : O.address k with
  | none => simp [mixedDiff, shiftAt, changed, Query.perm, h]
  | some x =>
    by_cases hi : x = p.left <;> by_cases hj : x = p.right
    · exact (p.distinct (hi.symm.trans hj)).elim
    all_goals simp [mixedDiff, shiftAt, changed, Query.perm, h, hi, hj,
      p.distinct, p.distinct.symm, update_of_ne]
    all_goals abel

theorem add_mass (u v : Q → ℂ) (w : ℝ) (hw : 0 ≤ w) :
    w * mass (u + v) ≤ (w+1) * mass u + w*(w+1) * mass v := by
  simp only [mass, mul_sum, ← sum_add_distrib, Pi.add_apply]
  refine sum_le_sum fun k _ => ?_
  nlinarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u k) (v k)) 2) hw,
    sq_nonneg (‖u k‖ - w * ‖v k‖)]

private theorem step_at_pair (O : Query X Y Q) (ψ : (X → Y) → Q → ℂ) (p : AddressPair X)
    (H : X → Y) (z : Y) (w : ℝ) (hw : 0 ≤ w) :
    w * mass (mixedDiff (fun G => shiftAt O G (ψ G)) p H z) ≤
      (w+1) * mass (mixedDiff ψ p H z) + 8*w*(w+1) *
        (O.sector p.left (ψ (update H p.right z) - ψ H) +
         O.sector p.right (ψ (update H p.left z) - ψ H)) := by
  let a := changed O H p.left z (ψ (update H p.right z) - ψ H)
  let b := changed O H p.right z (ψ (update H p.left z) - ψ H)
  have h : mass (a+b) ≤ 8 * (O.sector p.left (ψ (update H p.right z) - ψ H) +
         O.sector p.right (ψ (update H p.left z) - ψ H)) := by
    have ha := mass_changed O H p.left z (ψ (update H p.right z) - ψ H)
    have hb := mass_changed O H p.right z (ψ (update H p.left z) - ψ H)
    change mass a ≤ _ at ha
    change mass b ≤ _ at hb
    linarith only [add_mass a b 1 zero_le_one, ha, hb]
  rw [product_rule]
  apply (add_mass _ _ w hw).trans
  rw [shift_mass]
  have := mul_le_mul_of_nonneg_left h (mul_nonneg hw (by linarith : 0 ≤ w+1))
  change _ + w*(w+1)*mass (a+b) ≤ _
  linarith

variable [Fintype X] [Fintype Y]
variable {B : Type} [Fintype B]

/-- Squared mixed difference for one fixed pair, table and proposal. -/
def Circuit.atPair {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (H : X → Y)
    (z : Y) (p : AddressPair X) : ℝ :=
  ∑ h, mass (mixedDiff (fun G => P.run init G h) p H z)

open Circuit in
private theorem moment_view {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    P.moment init = 𝔼 H, 𝔼 z, ∑ p, atPair P init H z p := by
  rw [Circuit.moment, pairMoment_eq]
  simp only [atPair, mass, Fintype.sum_prod_type, mixedDiff, Pi.add_apply, Pi.sub_apply,
    expect_sum_comm]

/-- First difference of the branch amplitudes. -/
def Circuit.difference {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (H : X → Y)
    (z : Y) (i : X) (h : History B t) : Q → ℂ :=
  P.run init (update H i z) h - P.run init H h

open Circuit in
omit [Fintype X] [Fintype Y] in
private theorem step_pair {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (O : Query X Y Q) (K : Instrument Q Q B) (p : AddressPair X) (H : X → Y) (z : Y)
    (w : ℝ) (hw : 0 ≤ w) :
    w * atPair (P.step O K) init H z p ≤ (w+1) * atPair P init H z p + 8*w*(w+1) *
      ∑ h, (O.sector p.left (difference P init H z p.right h) +
        O.sector p.right (difference P init H z p.left h)) := by
  let f (H : X → Y) (h : History B t) := shiftAt O H (P.run init H h)
  have contraction : atPair (P.step O K) init H z p ≤ ∑ h, mass (mixedDiff (fun G => f G h) p H z) := by
    change (∑ hb : History B t × B, mass (mixedDiff (fun G => K.map hb.2 (f G hb.1)) p H z)) ≤ _
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun h _ => ?_
    have heq (b : B) : mixedDiff (fun G => K.map b (f G h)) p H z = K.map b (mixedDiff (fun G => f G h) p H z) := by
      simp [mixedDiff]
    simp_rw [heq]
    exact K.trace_le _
  apply (mul_le_mul_of_nonneg_left contraction hw).trans
  simp only [atPair, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun h _ => step_at_pair O (fun G => P.run init G h) p H z w hw

omit [Fintype Y] in
theorem Circuit.step_sum {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (O : Query X Y Q) (K : Instrument Q Q B) (H : X → Y) (z : Y) (w : ℝ) (hw : 0 ≤ w) :
    w * (∑ p, atPair (P.step O K) init H z p) ≤ (w+1) * (∑ p, atPair P init H z p) +
      16*w*(w+1) * (∑ i, ∑ h, mass (difference P init H z i h)) := by
  rw [mul_sum]
  apply (sum_le_sum fun p _ => step_pair P init O K p H z w hw).trans
  simp only [sum_add_distrib, ← mul_sum]
  have h := O.pair_sector_sum_le (difference P init H z)
  have scaled := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*w*(w+1))
  simp only [sum_add_distrib] at scaled
  linarith

/-- A weighted form of the single-slot product rule. The parameter `w` absorbs the
cross term before averaging. -/
theorem Circuit.pair_step {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (O : Query X Y Q) (K : Instrument Q Q B) (w : ℝ) (hw : 0 ≤ w) :
    w * (P.step O K).moment init ≤ (w+1) * P.moment init +
      16*w*(w+1) * Circuit.influence (fun H => P.run init H) := by
  rw [moment_view, moment_view]
  have h := expect_le_expect (s := (univ : Finset (X → Y))) fun H _ =>
    expect_le_expect (s := (univ : Finset Y)) fun z _ => step_sum P init O K H z w hw
  simpa only [expect_add_distrib, ← mul_expect, expect_sum_comm, Circuit.influence, difference] using h

/-- Unconditional query-only half of Theorem 3.1 for the collision weight. -/
theorem Circuit.moment_cubic [Nonempty Y] {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    P.moment init ≤ 64 * (t : ℝ)^3 * ∑ b, mass (init b) := by
  let m := ∑ b, mass (init b)
  have hm : 0 ≤ m := sum_nonneg fun b _ => sum_nonneg fun _ _ => sq_nonneg _
  induction P with
  | start => simp [moment, pairMoment, mixedDiff, run]
  | @step t P O K ih =>
    push_cast
    have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg _
    let w : ℝ := t+1
    have hw : 0 < w := by dsimp [w]; positivity
    apply (mul_le_mul_iff_right₀ hw).mp
    apply (P.pair_step init O K w hw.le).trans
    have hi := P.influence_le init
    change _ ≤ 4*t*m at hi
    change _ ≤ 64 * (t : ℝ)^3 * m at ih
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ w+1)
    have h2 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 16*w*(w+1))
    change _ ≤ w * (64 * ((t : ℝ)+1)^3 * m)
    dsimp [w] at h1 h2 ⊢
    nlinarith only [h1, h2, mul_nonneg (by positivity : (0:ℝ) ≤ (t:ℝ)^3 + 3*t^2 + 2*t + 1) hm]

end
end Collision
