module

public import Collision.DiagonalStep
public import Collision.Cross
public import Collision.ReturnBound

/-! # Centered block terms
The left index of an ordered pair is the older address, the right index
the newer one. All three costs here are evaluated before division by 4b².
The load is the sum of ordinary one-cell changes on the actual incoming state. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {t b : ℕ}

/-- One change in a segment with fixed input. -/
def diagDelta (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) (i : X) (z : Y)
    (e : Outcomes B b) : Q → ℂ :=
  D.runSegment v (update H i z) e - D.runSegment v H e

/-- The first change occurs at the right address. No active query visits
the left address before that change. Afterwards, all queries are allowed. -/
def diagFirst (v : Q → ℂ) (H : X → Y) (p : AddressPair X) (z : Y) :
    {n : ℕ} → Circuit X Y Q B n → Outcomes B n → Q → ℂ
  | _, .start, _ => 0
  | _, .step D O K, (e,k) =>
      K.map k (shiftAt O (update H p.right z) (D.diagFirst v H p z e) +
        changed O H p.right z ((D.avoid p.left).runSegment v H e))

/-- The part returning to the older address after the change. -/
def diagAfter (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) (p : AddressPair X) (z : Y)
    (e : Outcomes B b) : Q → ℂ :=
  D.diagFirst v H p z e - (D.avoid p.left).diagDelta v H p.right z e

/-- Difference between a change and its always-filtered version. -/
def diagReturn (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) (p : AddressPair X) (z : Y)
    (e : Outcomes B b) : Q → ℂ :=
  D.diagDelta v H p.right z e - (D.avoid p.left).diagDelta v H p.right z e

variable [Fintype X] [Fintype Y]

def diagLoad (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) : ℝ :=
  𝔼 H, 𝔼 z, ∑ i, ∑ h, ∑ e, mass (D.diagDelta (L.run init H h) H i z e)

def diagA (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) : ℝ :=
  ∑ p : AddressPair X, 𝔼 H, ∑ h, ∑ e, mass (D.diagAfter (L.run init H h) H p (H p.left) e)

def diagX [DecidableEq B] (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) : ℝ :=
  ∑ p : AddressPair X, 𝔼 H, ∑ h, ‖(D.avoid p.left).deltaOp κ p.right (H p.left) H
    (WithLp.toLp 2 (centerVec (fun G => L.run init G h) p.left H))‖^2

end
end Collision.Circuit
