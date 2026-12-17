module

public import Collision.DiagonalBlock

/-! # Coherent response over an interval

This is the one-interval reduction in `Kewen/right.tex`. The old record is
at the left address. The perturbation at the right address is propagated
on the common-label table, without averaging the old right entry until
the end of the interval. The expectation over the common label supplies
the squared normalization of the old record.
-/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [DecidableEq X] [Fintype Y] [Fintype Q] [Fintype B] {t b : ℕ}

variable {I : Type}

/-- Arbitrary inputs, common to all partners, at the successive cuts of an
interval. The extra index I labels an inaccessible spectator. -/
abbrev ResponseInput (X Y Q B I : Type) [Fintype Q] [Fintype B] :=
  (n : ℕ) → Circuit X Y Q B n → (X → Y) → Y → X → I × Outcomes B n → Q → ℂ

/-- The linear response to arbitrary inputs, with zero initial condition. -/
def forced (v : ResponseInput X Y Q B I) :
    {n : ℕ} → Circuit X Y Q B n → DiagArray X Y (I × Outcomes B n) Q
  | _, .start => 0
  | _, .step D O K => diagWork K (diagAdvance O (D.forced v) +
      fun p H z u => changed O (update H p.left z) p.right z (v _ D H z p.left u))

/-- The actual inputs to (forced), centered at the old record. -/
def recordInput (L : Circuit X Y Q B t) (init : B → Q → ℂ) :
    ResponseInput X Y Q B (History B t) :=
  fun _ D H z i u =>
    centerVec (fun A => D.runSegment (L.run init A u.1) A u.2) i (update H i z)

/-- The ordered response (forced) multiplied by the square root of the
range size. The centered input comes from the true run at each slot. -/
def response (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    DiagArray X Y (History B t × Outcomes B b) Q :=
  D.forced (L.recordInput init)

variable [Fintype X]

/-- Sum over both orientations and all Kraus histories. This is b² times
the interval statistic J, defined even for an empty interval. -/
def responseEnergy (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) : ℝ :=
  ∑ p, 𝔼 H, 𝔼 z, ∑ u, mass (L.response D init p H z u)

theorem responseEnergy_nonneg (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) : 0 ≤ L.responseEnergy D init :=
  sum_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

variable [Nonempty Y]

omit [Fintype X] in
private theorem response_mean_step (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (O : Query X Y Q) (K : Instrument Q Q B) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t) (e : Outcomes B b) (k : B) :
    diagAvg (L.response (D.step O K) init) p H z (h,e,k) =
      K.map k (shiftAt O (update (update H p.left z) p.right z)
        (diagAvg (L.response D init) p H z (h,e)) +
        diagSource O (fun A => D.runSegment (L.run init A h) A e) p.swap H z) := by
  have he (v : Y → Q → ℂ) : (𝔼 a, K.map k (v a)) = K.map k (𝔼 a, v a) :=
    (map_expect ((K.map k).restrictScalars ℚ≥0) v univ).symm
  simp only [diagAvg, diagMean, response, forced, diagWork, diagAdvance, recordInput, Pi.add_apply,
    update_comm p.distinct.symm, update_idem, he,
    expect_add_distrib, Fintype.expect_const, diagSource, AddressPair.swap]
  apply congrArg (K.map k)
  funext q
  simp only [Pi.add_apply, shiftAt, expect_apply]

omit [Fintype X] in
theorem diagFinal_response (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) :
    L.diagFinal D init = L.diagIncoming D init + diagTwin (diagAvg (L.response D init)) := by
  induction D with
  | start =>
    funext p H z u
    simp [diagFinal, diagIncoming, runSegment, diagTwin, diagAvg, diagMean, response, forced]
  | @step b D O K ih =>
    funext p H z ⟨h,e,k⟩
    let f := fun G => D.runSegment (L.run init G h) G e
    let G := update (update H p.left z) p.right z
    change diagVec (fun A => K.map k (shiftAt O A (f A))) p H z =
      K.map k (shiftAt O G (L.diagIncoming D init p H z (h,e))) +
      (diagAvg (L.response (D.step O K) init) p H z (h,e,k) +
       diagAvg (L.response (D.step O K) init) p.swap H z (h,e,k))
    rw [diagVec_map, diagVec_query, show diagVec f p H z = L.diagFinal D init p H z (h,e)
      from rfl, ih, response_mean_step, response_mean_step, ← map_add, ← map_add]
    apply congrArg (K.map k)
    funext q
    simp only [Pi.add_apply, diagTwin, shiftAt, G, AddressPair.swap, update_comm p.distinct.symm, f]
    abel

/-- One interval of (read), without charging separate norms for its slots. -/
theorem diagonal_append_response_sharp (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) :
    (L.append D).diagonal init ≤ L.diagonal init + √(2 * L.responseEnergy D init) := by
  have he : diagTwin (diagAvg (L.response D init)) = diagAvg (diagTwin (L.response D init)) := by
    funext p H z u
    simp only [diagTwin, diagAvg, diagMean_swap]
    simp only [diagMean, expect_add_distrib]
  rw [diagFinal_norm, diagFinal_response, he]
  exact (diagArrayNorm_add _ _).trans (add_le_add (L.diagIncoming_le D init)
    ((diagAvg_le _).trans (diagTwin_le _ (le_refl (L.responseEnergy D init)))))

theorem diagonal_append_response (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) :
    (L.append D).diagonal init ≤ L.diagonal init + 2 * √(L.responseEnergy D init) := by
  refine (L.diagonal_append_response_sharp D init).trans (add_le_add le_rfl ?_)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

section Contraction
variable [Fintype I]

/-- Total input mass of all slots, before dividing by the interval length. -/
def forcingEnergy (v : ResponseInput X Y Q B I) : {n : ℕ} → Circuit X Y Q B n → ℝ
  | _, .start => 0
  | _, .step D _ _ => D.forcingEnergy v + 𝔼 H, 𝔼 z, ∑ i, ∑ u, mass (v _ D H z i u)

omit [Nonempty Y] in
private theorem source_norm_sq (O : Query X Y Q) (v : (X → Y) → Y → X → I → Q → ℂ) :
    diagArrayNorm (fun p H z u =>
      changed O (update H p.left z) p.right z (v H z p.left u)) ^ 2 ≤
      2 * 𝔼 H, 𝔼 z, ∑ i, ∑ h, mass (v H z i h) := by
  have hs (H : X → Y) (z : Y) :
      (∑ p : AddressPair X, ∑ u,
        mass (changed O (update H p.left z) p.right z (v H z p.left u))) ≤
        4 * ∑ i, ∑ u, mass (v H z i u) := by
    refine (sum_le_sum fun p _ => sum_le_sum fun u _ =>
      mass_changed O (update H p.left z) p.right z (v H z p.left u)).trans ?_
    simp only [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Query.sum_pairs_le (fun i j => ∑ u, O.sector j (v H z i u))
      (fun i j => sum_nonneg fun u _ => sum_nonneg fun q _ => by split <;> positivity)).trans
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun _ _ => O.sum_sector_le _
  have hh := expect_le_expect (s := (univ : Finset (X → Y))) fun H _ =>
    expect_le_expect (s := (univ : Finset Y)) fun z _ => hs H z
  rw [diagArrayNorm, Real.sq_sqrt (by unfold mass; positivity)]
  simp only [← mul_expect, expect_sum_comm] at hh ⊢
  linarith only [hh]

private theorem norm_step {n a c u w : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : 0 ≤ u + w) (hu : u^2 ≤ 2*n*a) (hw : w^2 ≤ 2*c) :
    (u+w)^2 ≤ 2*(n+1)*(a+c) := by
  have h : u+w ≤ √(2*n*a) + √(2*c) :=
    add_le_add (Real.le_sqrt_of_sq_le hu) (Real.le_sqrt_of_sq_le hw)
  rw [show 2*n*a = n*(2*a) by ring, Real.sqrt_mul hn] at h
  apply (pow_le_pow_left₀ hp h 2).trans
  have hh := sq_nonneg (√(2*a) - √n * √(2*c))
  rw [sub_sq, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt (by positivity : 0 ≤ 2*a),
      Real.sq_sqrt (by positivity : 0 ≤ 2*c)] at hh
  rw [add_sq, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt (by positivity : 0 ≤ 2*a),
      Real.sq_sqrt (by positivity : 0 ≤ 2*c)]
  linarith only [hh]

omit [Nonempty Y] in
theorem forced_le (D : Circuit X Y Q B b) (v : ResponseInput X Y Q B I) :
    diagArrayNorm (D.forced v) ^ 2 ≤ 2 * (b:ℝ) * D.forcingEnergy v := by
  induction D with
  | start => simp [forced, diagArrayNorm, mass]
  | @step b D O K ih =>
    have hn : 0 ≤ D.forcingEnergy v := by
      clear ih
      induction D with
      | start => simp [forcingEnergy]
      | step _ _ _ ih => rw [forcingEnergy]; unfold mass; positivity
    rw [forced, forcingEnergy, Nat.cast_add, Nat.cast_one]
    have hx := (diagWork_le K (diagAdvance O (D.forced v) + fun p H z u =>
      changed O (update H p.left z) p.right z (v b D H z p.left u))).trans (diagArrayNorm_add _ _)
    rw [diagAdvance_eq] at hx
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2).trans ?_
    exact norm_step (Nat.cast_nonneg _) hn (by unfold mass; positivity)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ih
      (source_norm_sq O (v b D))

omit [Fintype X] [Fintype I] [Nonempty Y] [Fintype Y] in
theorem forced_sub (D : Circuit X Y Q B b) (v w : ResponseInput X Y Q B I) :
    D.forced (fun n P => v n P - w n P) = D.forced v - D.forced w := by
  induction D with
  | start => simp [forced]
  | @step b D O K ih =>
    funext p H z ⟨h,e,k⟩
    change _ = (D.step O K).forced v p H z (h,e,k) - (D.step O K).forced w p H z (h,e,k)
    simp only [forced, ih, diagWork, diagAdvance, Pi.sub_apply, Pi.add_apply, ← map_sub]
    apply congrArg (K.map k)
    funext q
    simp only [shiftAt, changed, Pi.sub_apply, Pi.add_apply]
    abel

omit [Nonempty Y] in
/-- Inequality (contraction) in squared norms, summed over the old record
and with both sides multiplied by b². -/
theorem forced_stability (D : Circuit X Y Q B b) (v w : ResponseInput X Y Q B I) :
    (∑ p, 𝔼 H, 𝔼 z, ∑ u, mass (D.forced v p H z u - D.forced w p H z u)) ≤
      4 * (b:ℝ) * D.forcingEnergy (fun n P => v n P - w n P) := by
  have h := D.forced_le (fun n P => v n P - w n P)
  rw [forced_sub, diagArrayNorm, Real.sq_sqrt (by unfold mass; positivity)] at h
  simp only [Pi.sub_apply] at h
  linarith only [h]

end Contraction

theorem recordInput_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (hi : ∑ k, mass (init k) ≤ 1) :
    (𝔼 H, 𝔼 z, ∑ i, ∑ u, mass (L.recordInput init b D H z i u)) ≤ t + (b:ℝ) := by
  let F (u : History B t × Outcomes B b) (A : X → Y) :=
    D.runSegment (L.run init A u.1) A u.2
  have he (A : X → Y) (e : History B (t+b)) :
      (L.append D).run init A e = F (splitHistory B t b e) A :=
    (congrFun ((L.append D).twoOracle_same init t A) e).symm.trans
      (L.append_twoOracle D init A A e)
  have hm (i : X) :
      (𝔼 H, 𝔼 z, ∑ u, mass (L.recordInput init b D H z i u)) =
      𝔼 H, ∑ h, mass (centerVec (fun G => (L.append D).run init G h) i H) := by
    simp only [he]
    rw [← resample i (fun H => ∑ h, mass (centerVec (F (splitHistory B t b h)) i H))]
    refine expect_congr rfl fun H _ => expect_congr rfl fun z _ => ?_
    exact ((splitHistory B t b).sum_comp (fun u =>
      mass (centerVec (F u) i (update H i z)))).symm
  rw [← Nat.cast_add]
  refine le_trans ?_ ((L.append D).centerVec_le init hi)
  simp_rw [expect_sum_comm] at hm ⊢
  exact (sum_congr rfl fun i _ => hm i).le

theorem recordInput_energy_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (hi : ∑ k, mass (init k) ≤ 1) :
    D.forcingEnergy (L.recordInput init) ≤ (b:ℝ) * (t + (b:ℝ)) := by
  induction D with
  | start => simp [forcingEnergy]
  | @step b D O K ih =>
    rw [forcingEnergy, Nat.cast_add, Nat.cast_one]
    refine (add_le_add ih (L.recordInput_le D init hi)).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) b]

/-- The baseline bound J ≤ 4T for a block ending at time t+b. -/
theorem responseEnergy_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (hi : ∑ k, mass (init k) ≤ 1) :
    L.responseEnergy D init ≤ 4 * (b:ℝ)^2 * (t + (b:ℝ)) := by
  have hh := (D.forced_le (L.recordInput init)).trans
    (mul_le_mul_of_nonneg_left (L.recordInput_energy_le D init hi) (by positivity))
  rw [diagArrayNorm, Real.sq_sqrt (by unfold mass; positivity)] at hh
  unfold responseEnergy response
  linarith only [hh]

end
end Collision.Circuit
