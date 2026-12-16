module

public import Collision.SharpHiddenMask

/-! # A scalar family representing the second moment of an actual block -/

@[expose] public section
namespace Collision.Circuit
open Finset HiddenDatabase
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {X Y B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype B] [DecidableEq B] {d b : ℕ} [Nonempty (Fin d)]

/-- A scalar witness for the derivative estimate, before tilting by the mask.
There are sixteen bins for the mean of a nonnegative unit weight. -/
def ScalarGrowth (D : Circuit X Y (Fin d) B b) (κ : B) (ρ : ℝ) : Prop :=
  ∃ (ε : (X → Y) → ℝ) (f : (X → Y) → ℂ → ℂ),
    (∀ H, 0 ≤ ε H) ∧
    (∀ H, TestMoment (D.labelEffect κ H) (ε H)) ∧
    (∀ H, Differentiable ℂ (f H)) ∧ (∀ H, f H 0 = 1) ∧
    (∀ H, 4*(b:ℝ)^2*0.995*ε H ≤ 2*(deriv (f H) 0).re) ∧
    (∀ H (x : ℝ), x ≤ 0 → (f H x).im = 0 ∧ ‖f H x‖ ≤ 1) ∧
    ∀ z : ℂ, (𝔼 H, ‖f H z‖^2) ≤ (d:ℝ)*16/(1-ρ^2)*Real.exp (2*(b:ℝ)/ρ*‖z‖)

end
end Collision.Circuit
