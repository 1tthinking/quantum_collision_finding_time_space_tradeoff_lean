module

public import Collision.DiagonalBlockLoad

/-! # Fresh test estimate (P5) -/
@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {b : ℕ}

/-- Compare the filtered-prefix expansion evaluated with the older address
reprogrammed to an ordinary single change on the original table. -/
def diagCompare (D : Circuit X Y Q B b) (v : (X → Y) → Register Q) :
    DiagArray X Y (Unit × Outcomes B b) Q :=
  fun p H z u => D.diagFirst (v H).ofLp (update H p.left z) p z u.2 -
    D.diagDelta (v H).ofLp H p.right z u.2

def diagCompSource (D : Circuit X Y Q B b) (O : Query X Y Q) (v : (X → Y) → Register Q) :
    DiagArray X Y (Unit × Outcomes B b) Q :=
  fun p H z u =>
    changed O H p.right z ((D.avoid p.left).runSegment (v H).ofLp H u.2 -
      D.runSegment (v H).ofLp H u.2) +
    changed O H p.left z (D.diagDelta (v H).ofLp H p.right z u.2)

variable [DecidableEq B]

theorem diagCompare_step (D : Circuit X Y Q B b) (κ : B) (O : Query X Y Q)
    (K : Instrument Q Q B) (v : (X → Y) → Register Q) :
    (D.step O K).diagCompare v =
      diagWork K (diagAdvance O (D.diagCompare v) + D.diagCompSource O v) := by
  funext p H z ⟨u,e,k⟩
  have he (w : Q → ℂ) : changed O (update H p.left z) p.right z w =
      changed O H p.right z w := by
    funext q
    cases h : O.address q with
    | none => simp [changed, shiftAt, Query.perm, h]
    | some x =>
      by_cases hi : x = p.right <;>
        simp [changed, shiftAt, Query.perm, h, hi, p.distinct.symm, update_of_ne]
  simp only [diagCompare, diagCompSource, diagWork, diagAdvance, Pi.add_apply, diagFirst,
    diagDelta, runSegment, avoid_segment D κ, ← map_sub, he]
  apply congrArg (K.map k)
  funext q
  cases h : O.address q with
  | none => simp [changed, shiftAt, Query.perm, h]
  | some x =>
    by_cases hi : x = p.left <;> by_cases hj : x = p.right
    · exact (p.distinct (hi.symm.trans hj)).elim
    all_goals simp [shiftAt, changed, Query.perm, h, hi, hj, p.distinct, p.distinct.symm, update_of_ne]
    abel

omit [DecidableEq B] in
private theorem comp_sector (O : Query X Y Q) (H : X → Y) (p : AddressPair X)
    (z : Y) (u v : Q → ℂ) :
    mass (changed O H p.right z u + changed O H p.left z v) ≤
      4 * (O.sector p.right u + O.sector p.left v) := by
  have he : mass (changed O H p.right z u + changed O H p.left z v) =
      mass (changed O H p.right z u) + mass (changed O H p.left z v) := by
    unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : O.address q = some p.left
    · have hne : O.address q ≠ some p.right := by rw [hq]; exact fun h => p.distinct (Option.some.inj h)
      simp [changed, shiftAt, O.perm_update_symm H p.right z q hne]
    · simp [changed, shiftAt, O.perm_update_symm H p.left z q hq]
  rw [he]
  linarith only [mass_changed O H p.right z u, mass_changed O H p.left z v]

variable [Fintype X]

private theorem compSource_table (D : Circuit X Y Q B b) (κ : B) (O : Query X Y Q)
    (v : (X → Y) → Register Q) (hv : ∀ H, ‖v H‖ = 1) (H : X → Y) (z : Y) :
    (∑ p, ∑ e, mass (D.diagCompSource O v p H z e)) ≤
    4 * (b + ∑ i, ∑ e, mass (D.diagDelta (v H).ofLp H i z e)) := by
  let f (j : X) (e : Outcomes B b) := (D.avoid j).runSegment (v H).ofLp H e -
    D.runSegment (v H).ofLp H e
  let g (i : X) (e : Outcomes B b) := D.diagDelta (v H).ofLp H i z e
  let A (j i : X) := ∑ e, (O.sector i (f j e) + O.sector j (g i e))
  have hn (i : X) (w : Q → ℂ) : 0 ≤ O.sector i w := by
    exact sum_nonneg fun _ _ => by split <;> positivity
  have h (p : AddressPair X) :
      (∑ e, mass (D.diagCompSource O v p H z e)) ≤ 4 * A p.left p.right := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, A, mul_sum]
    exact sum_le_sum fun e _ => comp_sector O H p z (f p.left e) (g p.right e)
  apply (sum_le_sum fun p _ => h p).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Query.sum_pairs_le A (fun j i =>
    sum_nonneg fun e _ => add_nonneg (hn _ _) (hn _ _))).trans ?_
  simp only [A, sum_add_distrib]
  apply add_le_add
  · have hc := D.segment_erasure κ (v H).ofLp H
    have hu : mass (v H).ofLp = 1 := by
      rw [show mass (v H).ofLp = ‖v H‖^2 from (PiLp.norm_sq_eq_of_L2 _ _).symm, hv, one_pow]
    rw [hu, mul_one] at hc
    refine le_trans ?_ hc
    refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun e _ => (O.sum_sector_le _).trans_eq ?_
    simp [f, mass, norm_sub_rev (D.runSegment (v H).ofLp H e _)]
  · rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun e _ => O.sum_sector_le _

variable [Fintype Y] [Nonempty Y]

theorem diagCompSource_le (D : Circuit X Y Q B b) (κ : B) (O : Query X Y Q)
    (v : (X → Y) → Register Q) (hv : ∀ H, ‖v H‖ = 1) :
    diagArrayNorm (D.diagCompSource O v) ≤
      √2 * √((𝔼 H, ‖D.singleEffect κ H‖) + b) := by
  have h (H : X → Y) : (𝔼 z, ∑ p, ∑ e, mass (D.diagCompSource O v p H z e)) ≤
      4 * (‖D.singleEffect κ H‖ + b) := by
    refine (expect_le_expect fun z _ => D.compSource_table κ O v hv H z).trans ?_
    rw [← mul_expect, expect_add_distrib, Fintype.expect_const, ← diagSingle_quad D κ H (v H)]
    have he := diag_quad_le (D.singleEffect κ H) (v H)
    rw [hv, one_pow, mul_one] at he
    linarith
  have hh := expect_le_expect (s := univ) fun H _ => h H
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at hh
  unfold diagArrayNorm
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  simp only [expect_sum_comm] at hh ⊢
  linarith only [hh]

theorem diagCompare_le (D : Circuit X Y Q B b) (κ : B)
    (v : (X → Y) → Register Q) (hv : ∀ H, ‖v H‖ = 1) :
    diagArrayNorm (D.diagCompare v) ≤
      √2 * ∑ r ∈ range b, √((𝔼 H, ‖(D.atCut r).2.singleEffect κ H‖) + r) := by
  induction D with
  | start => simp [diagCompare, diagFirst, diagDelta, runSegment, diagArrayNorm, mass]
  | @step b D O K ih =>
    rw [diagCompare_step D κ]
    apply (diagWork_le _ _).trans
    apply (diagArrayNorm_add _ _).trans
    rw [diagAdvance_eq]
    have he (r : ℕ) (hr : r ≤ b) : (D.step O K).atCut r = D.atCut r := by rw [atCut, ite_eq_left hr]
    have ha : D.atCut b = ⟨b,D⟩ := by cases D <;> simp [atCut]
    rw [sum_range_succ, he b le_rfl, ha, mul_add]
    refine add_le_add (ih.trans_eq ?_) (D.diagCompSource_le κ O v hv)
    congr 1
    exact sum_congr rfl fun r hr => by rw [he r (mem_range.mp hr).le]



/-- The fresh test in (P5), with the true accessible-register norm on the left. -/
theorem diagA0_norm_le [Nonempty Q] (D : Circuit X Y Q B b) (κ : B) (hb : 0 < b) :
    (𝔼 H, ‖D.diagA0 H‖) ≤
      (√(b:ℝ) + (∑ r ∈ range b, √((𝔼 H, ‖(D.atCut r).2.singleEffect κ H‖) + r)) / b)^2 := by
  choose v hv hA using fun H => choose_diag_max (D.diagA0 H) (D.diagA0_positive H)
  let u : DiagArray X Y (Unit × Outcomes B b) Q := fun p H z e =>
    D.diagReturn (v H).ofLp H p z e.2
  have hu : diagArrayNorm u ≤ √2 * ((b:ℝ)*√(b:ℝ)) := by
    have he (H : X → Y) (z : Y) : (∑ p, ∑ e, mass (u p H z e)) ≤ 4*(b:ℝ)^3 := by
      simp only [u, Fintype.sum_prod_type, Fintype.sum_unique]
      have h := D.diagReturn_le κ (v H).ofLp H z
      rw [show mass (v H).ofLp = ‖v H‖^2 from (PiLp.norm_sq_eq_of_L2 _ _).symm, hv, one_pow, mul_one] at h
      exact h
    unfold diagArrayNorm
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    rw [← expect_sum_comm]
    have ht : (𝔼 H, ∑ p, 𝔼 z, ∑ e, mass (u p H z e)) ≤ 4*(b:ℝ)^3 := by
      apply expect_le univ_nonempty
      intro H _
      rw [← expect_sum_comm]
      exact expect_le univ_nonempty fun z _ => he H z
    linarith only [ht]
  let x : DiagArray X Y (Unit × Outcomes B b) Q := fun p H z e =>
    D.diagAfter (v H).ofLp (update H p.left z) p z e.2
  have hxu : x = D.diagCompare v + u := by
    funext p H z e
    simp only [x, diagAfter, avoid_delta D κ p, u, diagReturn, Pi.add_apply, diagCompare]
    abel
  have hx : diagArrayNorm x ^ 2 = (2*(b:ℝ)^2) * 𝔼 H, ‖D.diagA0 H‖ := by
    unfold diagArrayNorm
    rw [Real.sq_sqrt (by unfold mass; positivity)]
    rw [← expect_sum_comm, expect_div, mul_expect]
    refine expect_congr rfl fun H _ => ?_
    rw [← hA, diagA0_quad]
    simp only [x, Fintype.sum_prod_type, Fintype.sum_unique]
    field_simp; ring
  let s := ∑ r ∈ range b, √((𝔼 H, ‖(D.atCut r).2.singleEffect κ H‖) + r)
  have h : diagArrayNorm x ≤ √2 * s + √2 * ((b:ℝ) * √(b:ℝ)) := by
    rw [hxu]
    exact (diagArrayNorm_add _ _).trans (add_le_add (D.diagCompare_le κ v hv) hu)
  have hh := pow_le_pow_left₀ (show 0 ≤ diagArrayNorm x from Real.sqrt_nonneg _) h 2
  rw [hx, ← mul_add, mul_pow, Real.sq_sqrt (by norm_num)] at hh
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(b:ℝ)^2)).mp
  apply hh.trans_eq
  change 2 * (s + b * √(b:ℝ)) ^ 2 = 2 * (b:ℝ)^2 * (√(b:ℝ) + s / b)^2
  field_simp
  ring

theorem diagA0_budget [Nonempty Q] (D : Circuit X Y Q B b) (κ : B) (hb : 0 < b)
    {S : ℕ} (hs : 164 ≤ S)
    (hl : ∀ r < b, (𝔼 H, ‖(D.atCut r).2.singleEffect κ H‖) ≤ 0.9 * r * (S:ℝ)) :
    (𝔼 H, ‖D.diagA0 H‖) ≤ 0.51 * b * (S:ℝ) := by
  have hS : 164 ≤ (S:ℝ) := by exact_mod_cast hs
  have hscale : 1 ≤ 0.079 * √(S:ℝ) := by
    have hh : 12.7 ≤ √(S:ℝ) := by
      rw [← Real.sqrt_sq (show (0:ℝ) ≤ 12.7 by norm_num)]
      apply Real.sqrt_le_sqrt
      linarith
    linarith
  have h (r : ℕ) (hr : r ∈ range b) :
      √((𝔼 H, ‖(D.atCut r).2.singleEffect κ H‖) + r) ≤ 0.952 * √(S:ℝ) * √(r:ℝ) := by
    rw [Real.sqrt_le_iff, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, ?_⟩
    nlinarith only [hl r (mem_range.mp hr), mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg (α := ℝ) r),
      Nat.cast_nonneg (α := ℝ) r]
  apply (D.diagA0_norm_le κ hb).trans
  have hh : √(b:ℝ) + (∑ r ∈ range b, √((𝔼 H, ‖(D.atCut r).2.singleEffect κ H‖) + r)) / b ≤
      0.714 * √(S:ℝ) * √(b:ℝ) := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    apply (sum_le_sum h).trans
    rw [← mul_sum]
    have he := (le_add_of_nonneg_right (Real.sqrt_nonneg (b:ℝ))).trans (sqrt_sum_trapezoid b)
    linarith only [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (S:ℝ)),
      mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ √(b:ℝ)*b),
      (by positivity : 0 ≤ √(S:ℝ)*√(b:ℝ)*b)]
  apply (pow_le_pow_left₀ (by positivity) hh 2).trans
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [(by positivity : 0 ≤ (S:ℝ)*b)]

end
end Collision.Circuit
