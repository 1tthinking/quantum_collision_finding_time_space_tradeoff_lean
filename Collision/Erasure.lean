module

public import Collision.MaskFilter

/-! Erasing one queried address at every slot. The squared cost, summed over all
possible erased addresses, is bounded by the number of slots. -/

@[expose] public section

namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B]

/-- Delete the computational basis sector of a proposed address. -/
def eraseSector (O : Query X Y Q) (j : X) (v : Q → ℂ) : Q → ℂ :=
  fun k => if O.address k = some j then 0 else v k

omit [Fintype X] in
private theorem erase_cost (O : Query X Y Q) (H : X → Y) (j : X) (v w : Q → ℂ) :
    mass (shiftAt O H v - eraseSector O j (shiftAt O H w)) ≤ mass (v-w) + O.sector j v := by
  have he : shiftAt O H v - eraseSector O j (shiftAt O H w) = shiftAt O H (v - eraseSector O j w) := by
    ext k; simp [shiftAt, eraseSector, O.address_perm_symm]
  rw [he, shift_mass]
  unfold mass Query.sector
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases h : O.address k = some j <;> simp [eraseSector, h, add_comm]

omit [Fintype X] in
theorem avoid_step {t : ℕ} (P : Circuit X Y Q B t) (O : Query X Y Q) (K : Instrument Q Q B)
    (init : B → Q → ℂ) (H : X → Y) (j : X) (h : History B t) (b : B) :
    ((P.step O K).avoid j).run init H (h,b) =
      K.map b (eraseSector O j (shiftAt O H ((P.avoid j).run init H h))) := by
  apply congrArg (K.map b)
  funext k
  by_cases h : O.address k = some j <;> simp [diagonal, eraseSector, shiftAt, h, avoid]

/-- The deterministic revisit estimate for an arbitrary circuit with Kraus histories.
This holds for each fixed oracle and arbitrary input state. -/
theorem erasure_cost {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) (H : X → Y) :
    (∑ j, ∑ h, mass (P.run init H h - (P.avoid j).run init H h)) ≤ t * ∑ b, mass (init b) := by
  induction P with
  | start => simp [avoid, filtered, run, mass]
  | @step t P O K ih =>
    let v (h : History B t) := P.run init H h
    let w (j : X) (h : History B t) := (P.avoid j).run init H h
    calc
      _ ≤ ∑ j, ∑ h, (mass (v h - w j h) + O.sector j (v h)) := by
        apply sum_le_sum
        intro j _
        change (∑ h : History B t × B, _) ≤ _
        rw [Fintype.sum_prod_type]
        apply sum_le_sum
        intro h _
        simp only [avoid_step]
        change (∑ b, mass (K.map b (shiftAt O H (v h)) - K.map b (eraseSector O j (shiftAt O H (w j h))))) ≤ _
        simp_rw [← map_sub]
        exact (K.trace_le _).trans (erase_cost ..)
      _ ≤ _ := by
        simp_rw [sum_add_distrib]
        rw [sum_comm (f := fun j h => O.sector j (v h))]
        have he := (sum_le_sum (s := univ) fun h _ => O.sum_sector_le (v h)).trans (P.run_mass_le init H)
        push_cast
        linarith only [ih, he]

end
end Collision.Circuit
