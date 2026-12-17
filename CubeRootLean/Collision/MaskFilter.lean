module

public import Collision.MaskedCircuit
public import Collision.SingleChange

/-! Applying a contractive phase mask gives another circuit with exactly the same
accessible register. Erasing an address makes every amplitude independent of its label. -/

@[expose] public section
namespace Collision
open Finset Function
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype Q] [Fintype B]

def diagonal (m : Q → ℂ) : (Q → ℂ) →ₗ[ℂ] (Q → ℂ) where
  toFun v q := m q * v q
  map_add' _ _ := by ext q; exact mul_add ..
  map_smul' _ _ := by ext q; simp [mul_left_comm]

theorem diagonal_le (m : Q → ℂ) (hm : ∀ q, ‖m q‖ ≤ 1) (v : Q → ℂ) :
    mass (diagonal m v) ≤ mass v := by
  apply sum_le_sum
  intro q _
  change ‖m q * v q‖^2 ≤ ‖v q‖^2
  rw [norm_mul]; gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (hm q)

/-- Insert a diagonal contraction immediately before a Kraus operation. -/
def Instrument.filtered (K : Instrument Q Q B) (m : Q → ℂ) (hm : ∀ q, ‖m q‖ ≤ 1) : Instrument Q Q B where
  map b := (K.map b).comp (diagonal m)
  trace_le v := (K.trace_le _).trans (diagonal_le m hm v)

/-- A phase mask is a gate on the existing query register. The label `none`
selects the skipped-query multiplier. -/
def Circuit.filtered (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1) :
    {b : ℕ} → Circuit X Y Q B b → Circuit X Y Q B b
  | _, .start => .start
  | _, .step P O K => .step (P.filtered m hm) O (K.filtered (m ∘ O.address) (fun q => hm (O.address q)))

theorem Circuit.run_filtered {n : ℕ} (P : Circuit X Y Q B n) (m : Option X → ℂ) (hm : ∀ x, ‖m x‖ ≤ 1)
    (init : B → Q → ℂ) (H : X → Y) :
    (P.filtered m hm).run init H = PhaseMask.run (m none) (fun x => m (some x)) init H P := by
  induction P with
  | start => rfl
  | step P O K ih =>
    funext ⟨h,b⟩ q
    simp only [filtered, run, PhaseMask.run, Instrument.filtered, LinearMap.comp_apply, ih]
    apply congrArg (fun v => K.map b v q)
    funext k
    cases hk : O.address k <;> simp [diagonal, hk]

/-- Project a particular address out before every active query. -/
def Circuit.avoid [DecidableEq X] {n : ℕ} (P : Circuit X Y Q B n) (j : X) : Circuit X Y Q B n :=
  P.filtered (fun x => if x = some j then 0 else 1) (by intro x; split <;> simp)

/-- Oracle changes inside the erased set cannot affect the masked execution. -/
theorem PhaseMask.ignores [DecidableEq X] (skip : ℂ) (Z : X → ℂ) (j : X) (hj : Z j = 0)
    (init : B → Q → ℂ) (H : X → Y) (z : Y) {n : ℕ} (P : Circuit X Y Q B n) :
    PhaseMask.run skip Z init (update H j z) P = PhaseMask.run skip Z init H P := by
  induction P with
  | start => rfl
  | step P O K ih =>
    funext ⟨h,b⟩ q
    simp only [PhaseMask.run, ih]
    apply congrArg (fun v => K.map b v q)
    funext k
    by_cases hk : O.address k = some j
    · simp [hk, hj]
    · rw [O.perm_update_symm H j z k hk]

theorem Circuit.avoid_ignores [DecidableEq X] {n : ℕ} (P : Circuit X Y Q B n) (j : X)
    (init : B → Q → ℂ) (H : X → Y) (z : Y) :
    (P.avoid j).run init (update H j z) = (P.avoid j).run init H := by
  unfold avoid
  rw [run_filtered, run_filtered]
  apply PhaseMask.ignores
  simp

end
end Collision
