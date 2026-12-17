module

public import Collision.CubeRootDecodingCost
import Mathlib.Tactic

/-! # Full tables with a prescribed visible assignment

The full trajectory and centered extraction share the same normalization
over tables. Restricting their columns keeps one visible assignment.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Matrix Finset LocalFit PartialCompression
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ}
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (F : Fin N → Bool)

def base : PlainMessage N d k t b :=
  Matrix.of fun r a => (√(Fintype.card (Table N):ℝ))⁻¹ •
    trajectoryColumns L D init P a.1 r a.2

def centered (y i : Fin N) : PlainMessage N d k t b :=
  Matrix.of fun r a => if F i then (√(Fintype.card (Table N):ℝ))⁻¹ •
    recordRows L D init P a.1 a.2 i y r else 0

def visible (G : Table N) : Database (Fin N) (Fin N) :=
  Records.outside (F,F) (fun j => some (G j))

def slice (z : Database (Fin N) (Fin N)) (A : PlainMessage N d k t b) :=
  restrictColumns A (fun j => visible F j.1) z

def fullSector (r : WorkRow d k b) := sectorAt D P F (some r)

def fullWrong (y i : Fin N) (l : Label N b) (a : Index N k t) :=
  wrongAt P (Function.update a.1 i y) l

abbrev SliceMaps (N k t : ℕ) :=
  Database (Fin N) (Fin N) → Fin N → Fin N → PlainMultiplier N k t

/-- A copy of the same sliced multiplier on every unused visible assignment. -/
def lift (R : SliceMaps N k t) (G : Table N) (y i : Fin N) : PlainMultiplier N k t :=
  Matrix.of fun a c => if visible F a.1 = visible F c.1 then
    R (visible F G) y i (joinTable F G a.1,a.2) (joinTable F G c.1,c.2) else 0

end
end Collision.CubeRoot.Physical
