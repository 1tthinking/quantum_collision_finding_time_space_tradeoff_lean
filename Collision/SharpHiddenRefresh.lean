module

public import Collision.SharpHiddenGrowth

/-! # Finite cell refresh used by the hidden-test growth argument -/

@[expose] public section
namespace Collision.HiddenLift
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Analytic continuation of refreshing a single cell at rate E w,
using replacement probabilities proportional to w. -/
def entry (w : Y → ℝ) (z : ℂ) (a b : Y) : ℂ :=
  let m : ℂ := ((𝔼 y, w y : ℝ) : ℂ)
  Complex.exp (m*z) * (if a=b then 1 else 0) +
    (1-Complex.exp (m*z)) * (w b : ℂ) / (m * (Fintype.card Y : ℂ))

/-- Product of the single-cell kernels acting on a scalar amplitude. -/
def refresh (w : Y → ℝ) (z : ℂ) (f : (X → Y) → ℂ) (G : X → Y) : ℂ :=
  ∑ H, (∏ i, entry w z (G i) (H i)) * f H

end
end Collision.HiddenLift
