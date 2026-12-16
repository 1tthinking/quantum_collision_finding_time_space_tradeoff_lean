module

public import Collision.DiagonalBlockCore

/-! # The two slotwise costs in the centered block estimate -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B I J : Type} [DecidableEq X] [Fintype Q] [Fintype B] {t b : ℕ}

/-- The part of a change that already used the older address before the change. -/
def diagBefore (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) (p : AddressPair X) (z : Y)
    (e : Outcomes B b) : Q → ℂ :=
  D.diagDelta v H p.right z e - D.diagFirst v H p z e

def diagBeforePair (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  let c (j : X) := update H j z
  D.diagBefore (L.run init (c p.left) u.1) (c p.left) p z u.2 +
  D.diagBefore (L.run init (c p.right) u.1) (c p.right) p.swap z u.2

def diagLocal (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  mixedDiff (fun G => D.runSegment (L.run init H u.1) G u.2) p H z

def diagGap (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (H : X → Y) (z : Y) (j : X) (u : History B t × Outcomes B b) : Q → ℂ :=
  let G := update H j z
  let v := L.run init G u.1
  D.runSegment v G u.2 - (D.avoid j).runSegment v G u.2

def diagSingle (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (H : X → Y) (z : Y) (j : X) (u : History B t × Outcomes B b) : Q → ℂ :=
  D.diagDelta (L.run init H u.1) H j z u.2

abbrev DiagArray (X Y I Q : Type) := AddressPair X → (X → Y) → Y → I → Q → ℂ

def diagSources (O : Query X Y Q) (v : (X → Y) → Y → X → I → Q → ℂ) :
    DiagArray X Y I Q :=
  fun p H z u => changed O H p.right z (v H z p.left u) +
    changed O H p.left z (v H z p.right u)

def diagAdvance (O : Query X Y Q) (v : DiagArray X Y I Q) : DiagArray X Y I Q :=
  fun p H z u => shiftAt O (update (update H p.left z) p.right z) (v p H z u)

omit [DecidableEq X] in
def diagWork (K : Instrument Q Q B) (v : DiagArray X Y (I × J) Q) :
    DiagArray X Y (I × J × B) Q :=
  fun p H z u => K.map u.2.2 (v p H z (u.1, u.2.1))

private theorem before_step (D : Circuit X Y Q B b) (O : Query X Y Q) (K : Instrument Q Q B)
    (v : Q → ℂ) (H : X → Y) (p : AddressPair X) (z : Y) (e : Outcomes B b) (k : B) :
    (D.step O K).diagBefore v H p z (e,k) =
      K.map k (shiftAt O (update H p.right z) (D.diagBefore v H p z e) +
        changed O H p.right z (D.runSegment v H e - (D.avoid p.left).runSegment v H e)) := by
  simp only [diagBefore, diagDelta, runSegment, diagFirst, ← map_sub]
  apply congrArg (K.map k)
  funext q
  simp only [shiftAt, changed, Pi.sub_apply, Pi.add_apply]
  abel

omit [Fintype Q] in
private theorem changed_other (O : Query X Y Q) (H : X → Y) {j i : X} (hj : j ≠ i)
    (z : Y) (u : Q → ℂ) : changed O (update H j z) i z u = changed O H i z u := by
  funext k
  cases h : O.address k with
  | none => simp [changed, shiftAt, Query.perm, h]
  | some x =>
    by_cases hi : x = i <;> simp [changed, shiftAt, Query.perm, h, hi, hj.symm, update_of_ne]

theorem diagBeforePair_step (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (O : Query X Y Q) (K : Instrument Q Q B) :
    L.diagBeforePair (D.step O K) init = diagWork K
      (diagAdvance O (L.diagBeforePair D init) + diagSources O (L.diagGap D init)) := by
  funext p H z ⟨h,e,k⟩
  simp only [diagBeforePair, before_step, diagWork, diagAdvance, diagSources, diagGap,
    show p.swap.right = p.left from rfl, show p.swap.left = p.right from rfl,
    changed_other O H p.distinct, changed_other O H p.distinct.symm,
    update_comm p.distinct.symm z z H, Pi.add_apply, ← map_add]
  apply congrArg (K.map k)
  funext q
  simp only [shiftAt, Pi.add_apply]
  abel

private theorem mixed_shift (O : Query X Y Q) (f : (X → Y) → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) :
    mixedDiff (fun G => shiftAt O G (f G)) p H z =
      shiftAt O (update (update H p.left z) p.right z) (mixedDiff f p H z) +
      (changed O H p.right z (f (update H p.left z) - f H) +
       changed O H p.left z (f (update H p.right z) - f H)) := by
  funext k
  cases h : O.address k with
  | none => simp [mixedDiff, shiftAt, changed, Query.perm, h]
  | some x =>
    by_cases hi : x = p.left <;> by_cases hj : x = p.right
    · exact (p.distinct (hi.symm.trans hj)).elim
    all_goals simp [mixedDiff, shiftAt, changed, Query.perm, h, hi, hj,
      p.distinct, p.distinct.symm, update_of_ne]
    all_goals abel

theorem diagLocal_step (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (O : Query X Y Q) (K : Instrument Q Q B) :
    L.diagLocal (D.step O K) init = diagWork K
      (diagAdvance O (L.diagLocal D init) + diagSources O (L.diagSingle D init)) := by
  funext p H z ⟨h,e,k⟩
  let f (G : X → Y) := D.runSegment (L.run init H h) G e
  change mixedDiff (fun G => K.map k (shiftAt O G (f G))) p H z = _
  have he : mixedDiff (fun G => K.map k (shiftAt O G (f G))) p H z =
      K.map k (mixedDiff (fun G => shiftAt O G (f G)) p H z) := by
    simp [mixedDiff]
  rw [he, mixed_shift]
  rfl


variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem diagWork_le (K : Instrument Q Q B) (v : DiagArray X Y (I × J) Q) :
    diagArrayNorm (diagWork K v) ≤ diagArrayNorm v := by
  unfold diagArrayNorm
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun z _ => ?_
  simp only [Fintype.sum_prod_type, diagWork]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => K.trace_le _

theorem diagAdvance_eq (O : Query X Y Q) (v : DiagArray X Y I Q) :
    diagArrayNorm (diagAdvance O v) = diagArrayNorm v := by
  simp only [diagArrayNorm, diagAdvance, shift_mass]

omit [Fintype Y] [Fintype X] in
private theorem changed_sq (O : Query X Y Q) (H : X → Y) (p : AddressPair X)
    (z : Y) (u v : Q → ℂ) :
    mass (changed O H p.right z u + changed O H p.left z v) ≤
      4 * (O.sector p.left v + O.sector p.right u) := by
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

theorem diagSources_bound (O : Query X Y Q) (v : (X → Y) → Y → X → I → Q → ℂ) :
    diagArrayNorm (diagSources O v) ≤
      2 * √(𝔼 H, 𝔼 z, ∑ i, ∑ h, mass (v H z i h)) := by
  have he (H : X → Y) (z : Y) :
      (∑ p, ∑ u, mass (diagSources O v p H z u)) ≤ 8 * ∑ i, ∑ u, mass (v H z i u) := by
    apply (sum_le_sum fun p _ => sum_le_sum fun u _ =>
      changed_sq O H p z (v H z p.left u) (v H z p.right u)).trans
    simp only [← mul_sum]
    linarith only [O.pair_sector_sum_le (v H z)]
  have hg := expect_le_expect (s := (univ : Finset (X → Y))) fun H _ =>
    expect_le_expect (s := (univ : Finset Y)) fun z _ => he H z
  simp only [← mul_expect] at hg
  rw [← show √(4:ℝ) = 2 by norm_num, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  unfold diagArrayNorm
  apply Real.sqrt_le_sqrt
  simp only [expect_sum_comm] at hg ⊢
  linarith

/-- Cost of an ordinary mixed difference. The same input is used at every proposal. -/
theorem diagLocal_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    diagArrayNorm (L.diagLocal D init) ≤
      2 * ∑ r ∈ range b, √(L.diagLoad (D.atCut r).2 init) := by
  induction D with
  | start => simp [diagLocal, mixedDiff, runSegment, diagArrayNorm, mass]
  | @step b D O K ih =>
    rw [diagLocal_step]
    apply (diagWork_le _ _).trans
    apply (diagArrayNorm_add _ _).trans
    rw [diagAdvance_eq]
    have he (r : ℕ) (hr : r ≤ b) : (D.step O K).atCut r = D.atCut r := by
      rw [atCut, ite_eq_left hr]
    have ha : D.atCut b = ⟨b,D⟩ := by cases D <;> simp [atCut]
    rw [sum_range_succ, he b le_rfl, ha, mul_add]
    have hs : (∑ r ∈ range b, √(L.diagLoad ((D.step O K).atCut r).2 init)) =
        ∑ r ∈ range b, √(L.diagLoad (D.atCut r).2 init) := by
      exact sum_congr rfl fun r hr => by rw [he r (mem_range.mp hr).le]
    rw [hs]
    apply add_le_add ih
    simpa only [diagLoad, diagSingle, Fintype.sum_prod_type] using
      diagSources_bound O (L.diagSingle D init)

variable [DecidableEq B]

omit [Fintype X] [Fintype Y] [DecidableEq X] [Fintype Q] in
theorem seed_diag_sum (κ : B) (v : Q → ℂ) (A : (Q → ℂ) → Outcomes B b → ℝ)
    (hz : ∀ e, A 0 e = 0) :
    (∑ h : History B b, A ((Pi.single κ v : B → Q → ℂ) (splitInitial B b h).1) (splitInitial B b h).2) =
      ∑ e, A v e := by
  let f (x : B × Outcomes B b) := A ((Pi.single κ v : B → Q → ℂ) x.1) x.2
  change (∑ h : History B b, f (splitInitial B b h)) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type, sum_eq_single κ]
  · simp [f]
  · intro k _ hk; simp [f, Pi.single_eq_of_ne hk, hz]
  · simp

omit [Fintype X] [Fintype Y] [DecidableEq X] in
theorem seed_diag_mass (κ : B) (v : Q → ℂ) :
    (∑ k, mass ((Pi.single κ v : B → Q → ℂ) k)) = mass v := by
  rw [sum_eq_single κ]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk, mass]
  · simp

omit [Fintype Y] in
theorem segment_erasure (D : Circuit X Y Q B b) (κ : B) (v : Q → ℂ) (H : X → Y) :
    (∑ j, ∑ e, mass (D.runSegment v H e - (D.avoid j).runSegment v H e)) ≤ b * mass v := by
  have he := D.erasure_cost (Pi.single κ v) H
  rw [seed_diag_mass] at he
  simp only [run_is_segment] at he
  refine le_trans ?_ he
  refine sum_le_sum fun j _ => Eq.le ?_
  exact (seed_diag_sum κ v (fun w e => mass (D.runSegment w H e - (D.avoid j).runSegment w H e))
    (fun e => by simp [mass])).symm



variable [Nonempty Y]

/-- Before a change, excluding the older address has total squared cost ≤ b.
The fresh label at that address is absorbed into a uniform oracle. -/
theorem diagGap_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (hinit : ∑ k, mass (init k) ≤ 1) :
    (𝔼 H, 𝔼 z, ∑ j, ∑ u, mass (L.diagGap D init H z j u)) ≤ (b : ℝ) := by
  let F (j : X) (H : X → Y) := ∑ h, ∑ e, mass (D.runSegment (L.run init H h) H e -
      (D.avoid j).runSegment (L.run init H h) H e)
  simp only [Fintype.sum_prod_type]
  change (𝔼 H, 𝔼 z, ∑ j, F j (update H j z)) ≤ _
  have hres (j : X) := resample j (F j)
  simp_rw [expect_sum_comm, hres]
  rw [← expect_sum_comm]
  refine expect_le univ_nonempty fun H _ => ?_
  unfold F
  rw [sum_comm]
  apply (sum_le_sum fun h _ => D.segment_erasure κ (L.run init H h) H).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((L.run_mass_le init H).trans hinit)
    (Nat.cast_nonneg b)).trans_eq (mul_one _)

theorem diagBeforePair_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (hinit : ∑ k, mass (init k) ≤ 1) :
    diagArrayNorm (L.diagBeforePair D init) ≤ 2 * ∑ r ∈ range b, √(r : ℝ) := by
  induction D with
  | start => simp [diagBeforePair, diagBefore, diagFirst, diagDelta, runSegment, diagArrayNorm, mass]
  | @step b D O K ih =>
    rw [diagBeforePair_step]
    apply (diagWork_le _ _).trans
    apply (diagArrayNorm_add _ _).trans
    rw [diagAdvance_eq, sum_range_succ, mul_add]
    refine add_le_add ih ((diagSources_bound O (L.diagGap D init)).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (L.diagGap_le D κ init hinit)) (by norm_num)



omit [Fintype Y] [Nonempty Y] in
theorem diagReturn_le (D : Circuit X Y Q B b) (κ : B) (v : Q → ℂ) (H : X → Y) (z : Y) :
    (∑ p, ∑ e, mass (D.diagReturn v H p z e)) ≤ 4 * (b : ℝ)^3 * mass v := by
  let F (j i : X) (w : Q → ℂ) (e : Outcomes B b) :=
    mass (D.diagDelta w H i z e - (D.avoid j).diagDelta w H i z e)
  have he := D.revisit_cost (Pi.single κ v) H (fun _ => z)
  rw [seed_diag_mass] at he
  simp only [run_is_segment] at he
  apply (Query.sum_pairs_le (fun j i => ∑ e, F j i v e)
    (by intro j i; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans
  refine le_trans ?_ he
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => Eq.le ?_
  exact (seed_diag_sum κ v (F j i) (fun e => by simp [F, diagDelta, mass])).symm

end
end Collision.Circuit
