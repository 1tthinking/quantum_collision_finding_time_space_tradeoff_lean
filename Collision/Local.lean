module

public import Collision.Cubic

/-! # The two-change bound on a block (Lemma 4.2)

The incoming vector may already depend on the oracle. All differences of the block
alone keep this vector fixed at its original table. Its influence pays for replacing
that frozen vector by the resampled one in the single-change estimate. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B]

/-- Average squared norm of an oracle-dependent input to the block. -/
def inputEnergy (g : (X → Y) → B → Q → ℂ) : ℝ := 𝔼 H, ∑ b, mass (g H b)

/-- One-coordinate independent-proposal term of the block with its input held fixed. -/
def frozenInfluence {b : ℕ} (P : Circuit X Y Q B b) (g : (X → Y) → B → Q → ℂ) : ℝ :=
  ∑ i, 𝔼 H, 𝔼 z, ∑ h, mass (P.difference (g H) H z i h)

/-- The two-change equality-weighted squared norm for the block alone. -/
def frozenMoment {b : ℕ} (P : Circuit X Y Q B b) (g : (X → Y) → B → Q → ℂ) : ℝ :=
  𝔼 H, 𝔼 z, ∑ p, P.atPair (g H) H z p

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem run_sub {b : ℕ} (P : Circuit X Y Q B b) (u v : B → Q → ℂ) (H : X → Y) :
    P.run (u-v) H = P.run u H - P.run v H := by
  induction P with
  | start => rfl
  | step P O K ih =>
    funext ⟨h,k⟩ q
    let U := fun q => P.run u H h ((O.perm H).symm q)
    let V := fun q => P.run v H h ((O.perm H).symm q)
    simp only [run, ih, Pi.sub_apply]
    change (K.map k (U-V)) q = (K.map k U - K.map k V) q
    rw [map_sub]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
private theorem variable_step_at {b : ℕ} (P : Circuit X Y Q B b) (O : Query X Y Q)
    (K : Instrument Q Q B) (g : (X → Y) → B → Q → ℂ) (i : X) (H : X → Y) (z : Y) :
    let G := update H i z
    let F := fun H => P.run (g H) H
    (∑ h, mass ((P.step O K).run (g G) G h - (P.step O K).run (g H) H h)) ≤
      (∑ h, mass (F G h - F H h)) + 2 *
      ((∑ h, O.sector i (F G h)) + ∑ h, O.sector i (F H h)) := by
  let G := update H i z
  let F := fun H => P.run (g H) H
  change (∑ h : History B b × B, _) ≤ (∑ h, mass (F G h - F H h)) + _
  rw [Fintype.sum_prod_type, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  let u := fun q => F G h ((O.perm G).symm q)
  let v := fun q => F H h ((O.perm H).symm q)
  change (∑ k, mass (K.map k u - K.map k v)) ≤ _
  simp_rw [← map_sub]
  exact (K.trace_le _).trans (O.resampled_difference H i z (F G h) (F H h))

private theorem variable_step {b : ℕ} (P : Circuit X Y Q B b) (O : Query X Y Q)
    (K : Instrument Q Q B) (g : (X → Y) → B → Q → ℂ) :
    influence (fun H => (P.step O K).run (g H) H) ≤
    influence (fun H => P.run (g H) H) + 4 * inputEnergy g := by
  let s (i : X) (H : X → Y) := ∑ h, O.sector i (P.run (g H) H h)
  have hs (H : X → Y) : ∑ i, s i H ≤ ∑ b, mass (g H b) := by
    unfold s
    rw [sum_comm]
    exact (sum_le_sum (fun _ _ => O.sum_sector_le _)).trans (P.run_mass_le (g H) H)
  have he : (∑ i, 𝔼 H, s i H) ≤ inputEnergy g := by
    rw [← expect_sum_comm]
    exact expect_le_expect fun H _ => hs H
  unfold influence
  apply (sum_le_sum fun i _ => expect_le_expect fun H _ => expect_le_expect fun z _ =>
    variable_step_at P O K g i H z).trans
  change (∑ i, 𝔼 H, 𝔼 z, ((∑ h, mass (P.run (g (update H i z)) (update H i z) h - P.run (g H) H h)) +
    2 * (s i (update H i z) + s i H))) ≤ _
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const, resample,
    sum_add_distrib, ← mul_sum]
  linarith

/-- Adding `b` slots increases the influence of a given input by at most four times
its total input energy per slot. -/
theorem influence_variable {b : ℕ} (P : Circuit X Y Q B b) (g : (X → Y) → B → Q → ℂ) :
    influence (fun H => P.run (g H) H) ≤ influence g + 4 * b * inputEnergy g := by
  induction P with
  | start => simp [run]; rfl
  | step P O K ih => exact (variable_step P O K g).trans (by push_cast; linarith)

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem triangle_mass (u v w : Q → ℂ) :
    mass (u-w) ≤ 2 * (mass (u-v) + mass (v-w)) := by
  simp only [mass, Pi.sub_apply, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun q _ => ?_
  have h : ‖u q - w q‖ ≤ ‖u q - v q‖ + ‖v q - w q‖ := norm_sub_le_norm_sub_add_norm_sub ..
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖u q-v q‖-‖v q-w q‖)]

/-- The independent one-address estimate (4.3) with an arbitrary starting vector. -/
theorem frozenInfluence_le {b : ℕ} (P : Circuit X Y Q B b) (g : (X → Y) → B → Q → ℂ) :
    P.frozenInfluence g ≤ 4 * influence g + 8*b*inputEnergy g := by
  let F (H : X → Y) := P.run (g H) H
  have hpair (i : X) (H : X → Y) (z : Y) :
      (∑ h, mass (P.difference (g H) H z i h)) ≤ 2 *
      ((∑ k, mass (g (update H i z) k - g H k)) + ∑ h, mass (F (update H i z) h - F H h)) := by
    let G := update H i z
    let u := P.run (g H) G
    have h := sum_le_sum (s := univ) fun h _ => triangle_mass (u h) (F G h) (F H h)
    simp only [← mul_sum, sum_add_distrib] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply add_le_add_left
    have mass_sym (x y : Q → ℂ) : mass (x-y) = mass (y-x) := by simp [mass, norm_sub_rev]
    simp_rw [mass_sym (u _) (F G _)]
    simpa only [run_sub, Pi.sub_apply] using P.run_mass_le (g G - g H) G
  have h := sum_le_sum (s := univ) fun i _ => expect_le_expect (s := univ) fun H _ =>
    expect_le_expect (s := univ) fun z _ => hpair i H z
  simp only [← mul_expect, expect_add_distrib, ← mul_sum, sum_add_distrib] at h
  change P.frozenInfluence g ≤ 2*(influence g + influence F) at h
  linarith only [h, influence_variable P g]

/-- The equality-weighted local block bound (4.4) at order two. In particular a
normalized input of degree `d` and influence at most `2d` costs `O(b² (b+d))`. -/
theorem frozenMoment_le {b : ℕ} (P : Circuit X Y Q B b) (g : (X → Y) → B → Q → ℂ) :
    P.frozenMoment g ≤ 128 * (b : ℝ)^2 * (b * inputEnergy g + influence g) := by
  have hm : 0 ≤ inputEnergy g := expect_nonneg fun H _ => sum_nonneg fun k _ => sum_nonneg fun _ _ => sq_nonneg _
  have hi : 0 ≤ influence g := sum_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  induction P with
  | start => simp [frozenMoment, atPair, mixedDiff, run, mass]
  | @step b P O K ih =>
    push_cast
    let w : ℝ := b+1
    have hw : 0 < w := by dsimp [w]; positivity
    apply (mul_le_mul_iff_right₀ hw).mp
    have h := expect_le_expect (s := (univ : Finset (X → Y))) fun H _ =>
      expect_le_expect (s := (univ : Finset Y)) fun z _ =>
        P.step_sum (g H) O K H z w hw.le
    simp only [expect_add_distrib, ← mul_expect] at h
    change w * (P.step O K).frozenMoment g ≤ (w+1)*P.frozenMoment g + _ at h
    apply h.trans
    have first := P.frozenInfluence_le g
    simp only [frozenInfluence, ← expect_sum_comm] at first
    have h1 := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ w+1)
    have h2 := mul_le_mul_of_nonneg_left first (by positivity : 0 ≤ 16*w*(w+1))
    dsimp [w] at h1 h2 ⊢
    have hE := mul_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^3 + 3*b^2 + 2*b + 1) hm
    have hI := mul_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^2 + 3*b) hi
    nlinarith only [h1, h2, hE, hI]

end
end Collision.Circuit
