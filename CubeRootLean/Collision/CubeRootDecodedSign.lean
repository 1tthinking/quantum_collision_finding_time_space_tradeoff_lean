module

public import Collision.CubeRootTagGram
public import Collision.CubeRootWeightedSign
import Mathlib.Tactic

/-! # The decoded comparison has the correct sign

The left action preserves both sign sectors. After pulling back its
coefficients to the physical columns, every term with the wrong sign
vanishes separately.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix PartialCompression Real Function Circuit LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} (F U : Mask N)
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (z : DB N) (c m : ℝ)

theorem group_correct (i y : Fin N) (u : Fin N × Fin b × Fin (2*N)) (r : WorkRow d k b)
    (hg : hiddenSector (workGroup D P) F r = some u) (G : Table N) (h : Hist k t)
    (hne : i ≠ u.1) (hw : workTag D P r ≠ (P u.2.1).negative u.2.2 (G u.1)) :
    (groupFit (Records.trajectoryBlock L D init P F z) (labels k t F)
      (hiddenSector (workGroup D P) F) Prod.fst c m U i y u * leave F U k t i y) r (G,h) = 0 := by
  let X := Records.trajectoryBlock L D init P F z
  let g := hiddenSector (workGroup D P) F
  let ζ := labels k t F
  obtain ⟨hx,hy⟩ := tag_gram F U L D init P z i y u hne
  obtain ⟨M,hM,ha⟩ := groupFit_action X ζ g Prod.fst c m U i y u (workTag D P) hne hx hy
  let V (l : WorkRow d k b) (E : DB N) :=
    M (sampledString (omitLabel ζ u.1) U (E,h)) r l *
      (if extraLabel ζ U i (E,h) = some y then rowsOf X g (some u) l (E,h) else 0)
  have he : (fun E => groupFit X ζ g Prod.fst c m U i y u r ((E,h),sampledString ζ U (E,h))) =
      ∑ l, V l := by
    funext E
    rw [ha, Finset.sum_apply]
  rw [leave_apply]
  change unrecord F (eraseCell i y (fun E =>
    groupFit X ζ g Prod.fst c m U i y u r ((E,h),sampledString ζ U (E,h)))) G = 0
  rw [he,map_sum,map_sum,Finset.sum_apply]
  exact sum_eq_zero fun l _ => left_correct F U L D init P z i y u r hg G h hne hw M hM l

end
end Collision.CubeRoot.Physical
