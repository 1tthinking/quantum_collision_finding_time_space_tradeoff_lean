module

public import Collision.Cubic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The deterministic half of Lemma 4.5. Proposals may be chosen arbitrarily
for the individual addresses of the fixed oracle. -/

@[expose] public section

namespace Collision.Circuit
open Finset Function
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B]

/-- Total change in the state when a single oracle entry is reprogrammed, summed
in squared norm over the separately tagged experiments. -/
def changeEnergy {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (H : X → Y) (Z : X → Y) : ℝ :=
  ∑ i, ∑ h, mass (P.run init (update H i (Z i)) h - P.run init H h)

omit [DecidableEq X] in
private theorem norm_stack {I : Type} [Fintype I] (v : X → I → Q → ℂ) :
    ‖(WithLp.toLp 2 (fun p : X × I × Q => v p.1 p.2.1 p.2.2) : EuclideanSpace ℂ _)‖ ^ 2 =
      ∑ i, ∑ h, mass (v i h) := by simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, mass]

/-- The square-root progress can increase by at most twice the input norm at each slot. -/
private theorem change_step {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q) (K : Instrument Q Q B)
    (init : B → Q → ℂ) (H : X → Y) (Z : X → Y) :
    √((P.step O K).changeEnergy init H Z) ≤ √(P.changeEnergy init H Z) + 2 * √(∑ b, mass (init b)) := by
  let G i := update H i (Z i)
  let d i h := P.run init (G i) h - P.run init H h
  let a i h := shiftAt O (G i) (d i h)
  let b i h := changed O H i (Z i) (P.run init H h)
  let pack (f : X → History B t → Q → ℂ) : EuclideanSpace ℂ (X × History B t × Q) :=
    WithLp.toLp 2 fun p => f p.1 p.2.1 p.2.2
  have hn (f : X → History B t → Q → ℂ) : ‖pack f‖^2 = ∑ i, ∑ h, mass (f i h) := norm_stack f
  have ha : ‖pack a‖^2 = P.changeEnergy init H Z := by simp only [hn, a, shift_mass]; rfl
  have hb : ‖pack b‖^2 ≤ 4 * ∑ j, mass (init j) := by
    rw [hn]
    calc
      _ ≤ ∑ i, ∑ h, 4 * O.sector i (P.run init H h) := sum_le_sum fun i _ => sum_le_sum fun h _ => mass_changed ..
      _ ≤ _ := by
        simp_rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [sum_comm]
        exact (sum_le_sum fun _ _ => O.sum_sector_le _).trans (P.run_mass_le init H)
  have hab : (P.step O K).changeEnergy init H Z ≤ ‖pack a + pack b‖^2 := by
    have he : pack a + pack b = pack (fun i h => a i h + b i h) := rfl
    rw [he, hn (fun i h => a i h + b i h)]
    apply sum_le_sum
    intro i _
    change ∑ h : History B t × B, mass (K.map h.2 (shiftAt O (G i) (P.run init (G i) h.1)) -
      K.map h.2 (shiftAt O H (P.run init H h.1))) ≤ _
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro h _
    simp_rw [← map_sub]
    have heq : shiftAt O (G i) (P.run init (G i) h) - shiftAt O H (P.run init H h) = a i h + b i h := by
      funext q; dsimp [a, b, d, changed, shiftAt, G]; abel
    rw [heq]
    exact K.trace_le _
  have hm : 0 ≤ ∑ b, mass (init b) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ‖pack a + pack b‖ := (Real.sqrt_le_sqrt hab).trans_eq (Real.sqrt_sq (norm_nonneg _))
    _ ≤ ‖pack a‖ + ‖pack b‖ := norm_add_le ..
    _ ≤ _ := by
      rw [← ha, Real.sqrt_sq (norm_nonneg _)]
      apply add_le_add_right
      have h := Real.sqrt_le_sqrt hb
      simpa [Real.sqrt_sq (norm_nonneg _), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] using h

/-- Lemma 4.5(i) in squared norm for a `b`-slot circuit. Dividing a one-address
change by `2b` gives a contraction into the direct sum of address tags. -/
theorem fixedProposals {b : ℕ} (P : Circuit X Y Q B b) (init : B → Q → ℂ) (H : X → Y) (Z : X → Y) :
    P.changeEnergy init H Z ≤ 4 * (b:ℝ)^2 * ∑ r, mass (init r) := by
  have hm : 0 ≤ ∑ r, mass (init r) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h : √(P.changeEnergy init H Z) ≤ 2 * b * √(∑ r, mass (init r)) := by
    induction P with
    | start => simp [changeEnergy, run, mass]
    | step P O K hi =>
      apply (change_step P O K init H Z).trans
      push_cast; linarith
  have hp : 0 ≤ P.changeEnergy init H Z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt hp, mul_pow, Real.sq_sqrt hm, mul_pow] at hh
  linarith

end
end Collision.Circuit
