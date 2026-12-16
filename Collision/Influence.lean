module

public import Collision.Query
public import Collision.Uniform

/-! Resampling a single oracle entry. An oracle call can create new difference
energy only in the sector bearing that address. The sectors are disjoint. -/

@[expose] public section

namespace Collision
open Function Finset
open scoped BigOperators

namespace Query
variable {X Y Q : Type} [Fintype Q] [DecidableEq X]

/-- Probability mass in one active address sector of a query. -/
noncomputable def sector (O : Query X Y Q) (i : X) (v : Q → ℂ) : ℝ :=
  ∑ q, if O.address q = some i then ‖v q‖ ^ 2 else 0

private theorem sector_perm (O : Query X Y Q) (H : X → Y) (i : X) (v : Q → ℂ) :
    O.sector i (fun q => v ((O.perm H).symm q)) = O.sector i v := by
  unfold sector
  simpa only [O.address_perm_symm] using
    (O.perm H).symm.sum_comp (fun q => if O.address q = some i then ‖v q‖ ^ 2 else 0)

theorem sum_sector_le [Fintype X] (O : Query X Y Q) (v : Q → ℂ) :
    ∑ i, O.sector i v ≤ mass v := by
  unfold sector mass
  rw [sum_comm]
  apply sum_le_sum
  intro q _
  cases h : O.address q <;> simp

private theorem sub_sq (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2,
    sq_nonneg (‖a‖ - ‖b‖)]

/-- A single slot preserves the squared difference away from the resampled address. -/
theorem resampled_difference (O : Query X Y Q) (H : X → Y) (i : X) (z : Y) (u v : Q → ℂ) :
    mass (fun q => u ((O.perm (update H i z)).symm q) - v ((O.perm H).symm q)) ≤
      mass (u-v) + 2 * (O.sector i u + O.sector i v) := by
  let G := update H i z
  let u' := fun q => u ((O.perm G).symm q)
  let v' := fun q => v ((O.perm H).symm q)
  have h : mass (u' - v') ≤ mass (fun q => (u-v) ((O.perm H).symm q)) +
      2 * (O.sector i u' + O.sector i v') := by
    unfold mass sector
    simp only [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro q _
    by_cases hq : O.address q = some i
    · simp only [hq, ite_true, Pi.sub_apply]
      linarith [sub_sq (u' q) (v' q), sq_nonneg ‖u ((O.perm H).symm q) - v ((O.perm H).symm q)‖]
    · simp [u', v', G, hq, O.perm_update_symm H i z q hq]
  have hmass : mass (fun q => (u-v) ((O.perm H).symm q)) = mass (u-v) :=
    (O.perm H).symm.sum_comp (fun q => ‖(u-v) q‖ ^ 2)
  change mass (u' - v') ≤ _
  simpa only [hmass, u', v', sector_perm] using h

end Query

namespace Circuit
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype Q] [Fintype B]

/-- Total resampling influence, with squared norms summed over all accessible
amplitudes and inaccessible histories. -/
noncomputable def influence {E : Type} [Fintype E] (v : (X → Y) → E → Q → ℂ) : ℝ :=
  ∑ i : X, 𝔼 H : X → Y, 𝔼 z : Y, ∑ h, mass (v (update H i z) h - v H h)

omit [Fintype X] [Fintype Y] [Nonempty Y] in
private theorem step_difference {t : ℕ} (init : B → Q → ℂ) (P : Circuit X Y Q B t)
    (O : Query X Y Q) (K : Instrument Q Q B) (H : X → Y) (i : X) (z : Y) :
    ∑ h, mass ((P.step O K).run init (update H i z) h - (P.step O K).run init H h) ≤
      (∑ h, mass (P.run init (update H i z) h - P.run init H h)) +
      2 * ((∑ h, O.sector i (P.run init (update H i z) h)) +
           (∑ h, O.sector i (P.run init H h))) := by
  change (∑ h : History B t × B, _) ≤ _
  rw [Fintype.sum_prod_type, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  let G := update H i z
  let u := P.run init G h
  let v := P.run init H h
  let u' := fun q => u ((O.perm G).symm q)
  let v' := fun q => v ((O.perm H).symm q)
  change (∑ b, mass (K.map b u' - K.map b v')) ≤ _
  simp_rw [← map_sub]
  exact (K.trace_le _).trans (O.resampled_difference H i z u v)

theorem influence_step {t : ℕ} (init : B → Q → ℂ) (P : Circuit X Y Q B t)
    (O : Query X Y Q) (K : Instrument Q Q B) :
    influence (fun H => (P.step O K).run init H) ≤
      influence (fun H => P.run init H) + 4 * ∑ b, mass (init b) := by
  let s (i : X) (H : X → Y) := ∑ h, O.sector i (P.run init H h)
  have hs : ∀ H, ∑ i, s i H ≤ ∑ b, mass (init b) := by
    intro H
    unfold s
    rw [sum_comm]
    exact (sum_le_sum (fun h _ => O.sum_sector_le _)).trans (P.run_mass_le init H)
  have he : (∑ i, 𝔼 H, s i H) ≤ ∑ b, mass (init b) := by
    rw [← expect_sum_comm]
    exact expect_le univ_nonempty fun H _ => hs H
  unfold influence
  refine (sum_le_sum fun i _ => expect_le_expect fun H _ =>
    expect_le_expect fun z _ => step_difference init P O K H i z).trans ?_
  change (∑ i, 𝔼 H, 𝔼 z, ((∑ h, mass (P.run init (update H i z) h - P.run init H h)) + 2 * (s i (update H i z) + s i H))) ≤ _
  simp only [expect_add_distrib, ← mul_expect, Fintype.expect_const, resample,
    sum_add_distrib, ← mul_sum]
  linarith

/-- The one-address influence of any `t`-query prefix is at most four times the
number of slots times its initial mass. -/
theorem influence_le {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    influence (fun H => P.run init H) ≤ 4 * t * ∑ b, mass (init b) := by
  induction P with
  | start => simp [influence, run, mass]
  | step prev O K ih =>
    exact (influence_step init prev O K).trans (by push_cast; linarith)

end Circuit
end Collision
