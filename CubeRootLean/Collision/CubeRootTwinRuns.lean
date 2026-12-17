module

public import Collision.CubeRootReadColumns
public import Collision.CubeRootTwinMask
public import Collision.CubeRootSlotError
import Mathlib.Tactic

/-! # Construct the two runs on each retained pair

A uniform auxiliary table supplies the unused half of each full column.
The visible data for the second run change at the partner alone.
The first trajectory never depends on which partner is retained.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Circuit Matrix Finset Real Function
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} {r : ℝ}

abbrev Family (N d k t : ℕ) :=
  RunFamily (Fin N) (Fin N) (Fin d) (Fin k) (Index N k t) 1 (Fintype.card (Table N)) t

def draw (ω : TwinSample N) (G : Table N) (y : Fin N) : Draw N :=
  (ω.2.1, twinLeft ω G, y)

theorem join_twin (ω : TwinSample N) (G : Table N) :
    joinTable ω.2.1 (twinLeft ω G) (twinRight ω G) = G := by
  funext i
  cases hi : ω.2.1 i <;> simp [joinTable,twinLeft,twinRight,hi]

theorem same_off {m : Fin N → Bool} {G G' : Table N}
    (h : ∀ i, m i = false → G i = G' i)
    {α : Type} (u : Runs (Fin N) (Fin N) (Fin d) α) :
    u.oracle m G = u.oracle m G' := by
  funext a i
  cases hi : m i <;> simp [Runs.oracle, hi, h]

theorem same_before (ω : TwinSample N) (G : Table N) (y i : Fin N)
    (hi : ω.2.1 i = true) (j : Fin N) (hj : ω.2.1 j = false) :
    update G i y j = twinLeft ω G j := by
  have hji : j ≠ i := by rintro rfl; simp [hi] at hj
  simp [twinLeft, hj, update_of_ne hji]

theorem same_after (ω : TwinSample N) (G : Table N) (y i l : Fin N)
    (hi : ω.2.1 i = true) (j : Fin N) (hj : ω.2.1 j = false) :
    update (update G i y) l y j = update (twinLeft ω G) l y j := by
  by_cases h : j = l
  · simp [h]
  · rw [update_of_ne h,update_of_ne h]
    exact same_before ω G y i hi j hj

/-- The wrong-tag predicate uses the resampling column only on hidden
addresses distinct from i. The update at i is harmless there. -/
def wrong (D : Block N d k b) (P : IntervalBasis D) (z : Draw N)
    (i : Fin N) (l : Label N b) (a : PhysicalCol N k t) :=
  wrongAt P (update (joinTable z.1 z.2.1 a.1) i z.2.2) l

variable (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (B : Draw N → Fin N → Multiplier N k t)
    (F : Draw N → Fin N → Fin N → Multiplier N k t)

def runs : Family N d k t where
  before ω G y i h := combination L init ω.2.1 (twinLeft ω G) (twinRight ω G) h (B (draw ω G y) i)
  after ω G y p h := combination L init ω.2.1 (update (twinLeft ω G) p.right y)
    (twinRight ω G) h (F (draw ω G y) p.right p.left)

def X (z : Draw N) := physicalColumns L D init P z.1 z.2.1

def Xnew (z : Draw N) (j : Fin N) :=
  physicalColumns L D init P z.1 (update z.2.1 j z.2.2)

def delta (z : Draw N) (j i : Fin N) :=
  Xnew L D init P z j * F z j i - X L D init P z * B z i

variable (ω : TwinSample N) (G : Table N) (y : Fin N) (h : Hist k t)

theorem before_read (i : Fin N) (hi : ω.2.1 i = true) :
    let z := draw ω G y
    let u := (runs L init B F).before ω G y i h
    tagged D P ω.2.1 (update G i y) u =
      col (X L D init P z * B z i) (twinRight ω G) h := by
  intro z u
  rw [tagged, same_off (same_before ω G y i hi) u]
  exact tagged_combination L D init P ω.2.1 _ _ _ _

theorem after_read (p : AddressPair (Fin N)) (hi : ω.2.1 p.left = true) :
    let z := draw ω G y
    let u := (runs L init B F).after ω G y p h
    tagged D P ω.2.1 (update (update G p.left y) p.right y) u =
      col (Xnew L D init P z p.right * F z p.right p.left) (twinRight ω G) h := by
  intro z u
  rw [tagged, same_off (same_after ω G y p.left p.right hi) u]
  exact tagged_combination L D init P ω.2.1 _ _ _ _

theorem diff_read (p : AddressPair (Fin N)) (hi : ω.2.1 p.left = true) :
    let z := draw ω G y
    let v := (runs L init B F).before ω G y p.left h
    let u := (runs L init B F).after ω G y p h
    let H := update G p.left y
    tagged D P ω.2.1 (update H p.right y) u - tagged D P ω.2.1 H v =
      col (delta L D init P B F z p.right p.left) (twinRight ω G) h := by
  dsimp only
  rw [delta, col_sub]
  exact congrArg₂ (· - ·) (after_read L D init P B F ω G y h p hi)
    (before_read L D init P B F ω G y h p.left hi)

theorem target_read (i : Fin N) (hi : ω.2.1 i = true) :
    col (target L D init P (draw ω G y) i) (twinRight ω G) h =
      recordRows L D init P G h i y := by
  rw [col_target L D init P _ _ _ _ hi]
  simp only [draw, join_twin]

theorem col_own (i : Fin N) (A : Message N d k t b) (a : WorkRow d k b) :
    col (Projectors.Q (sectorAt D P ω.2.1) readAddr i A) (twinRight ω G) h a =
      if readAddr (sectorAt D P ω.2.1 (some a)) = some i then
        col A (twinRight ω G) h a else 0 := by
  simp only [col, Projectors.Q, Matrix.of_apply]
  split <;> simp

theorem col_other (i : Fin N) (A : Message N d k t b) (a : WorkRow d k b) :
    let s := sectorAt D P ω.2.1 (some a)
    col (Projectors.P (sectorAt D P ω.2.1) readAddr (wrong D P (draw ω G y)) i A)
      (twinRight ω G) h a =
      if readAddr s ≠ none ∧ readAddr s ≠ some i ∧ wrongAt P (update G i y) s = true then
        col A (twinRight ω G) h a else 0 := by
  simp only [col, Projectors.P_apply, wrong, draw, join_twin]
  split <;> simp

end
end Collision.CubeRoot.Physical
