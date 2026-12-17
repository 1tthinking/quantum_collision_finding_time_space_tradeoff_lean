module

public import Collision.CubeRootFitMap
public import Collision.CubeRootBaseSign
import Mathlib.Tactic

/-! # Orthogonality of the two signs after omitting the queried label

Within an address, slot and frequency group, the sign is a function
of the physical value of that one address. Every column filter that
ignores its recorded value therefore leaves the two signs orthogonal.
This applies to both the sampled string and the additional observation
at a different address.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix Function PartialCompression LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} (F U : Mask N)
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (z : DB N)

private theorem filtered_gram (u : Fin N × Fin b × Fin (2*N))
    (M : Matrix (WorkRow d k b) (Col N k t) ℂ) (p : Col N k t → Bool)
    (hp : ∀ E h a, p (update E u.1 a,h) = p (E,h))
    (hm : ∀ r E h, M r (E,h) = if p (E,h) then
        rowsOf (Records.trajectoryBlock L D init P F z)
          (hiddenSector (workGroup D P) F) (some u) r (E,h) else 0) :
    pinch (workTag D P) (gram M) = gram M := by
  ext r s
  rw [pinch, Matrix.of_apply]
  by_cases ht : workTag D P r = workTag D P s
  · exact ite_eq_left ht
  rw [ite_eq_right ht]
  symm
  rw [LocalFit.gram, Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  refine sum_eq_zero fun h _ => ?_
  by_cases hr : hiddenSector (workGroup D P) F r = some u
  · by_cases hs : hiddenSector (workGroup D P) F s = some u
    · have hj := (group_sign F D P r u hr).1
      have hz := unrecord_ortho F u.1
        (fun H => slice F z (base L D init P) r (H,h))
        (fun H => slice F z (base L D init P) s (H,h))
        (fun E => p (E,h)) (fun a => workTag D P r = (P u.2.1).negative u.2.2 a)
        hj (fun E a => hp E h a) (fun H hH => base_sign F z L D init P r u hr H h hH)
        (fun H hH => base_sign F z L D init P s u hs H h (fun he => ht (hH.trans he.symm)))
      simpa only [Matrix.conjTranspose_apply, hm, rowsOf, Matrix.of_apply, hr, hs,
        ite_true, trajectory_slice] using hz
    · simp [Matrix.conjTranspose_apply, hm, rowsOf, hs]
  · simp [hm, rowsOf, hr]

private theorem omit_update (j : Fin N) (E : DB N) (h : Hist k t) (a : Option (Fin N)) :
    sampledString (omitLabel (labels k t F) j) U (update E j a,h) =
      sampledString (omitLabel (labels k t F) j) U (E,h) := by
  funext i
  by_cases hi : i = j
  · simp [hi, sampledString, omitLabel]
  · simp [sampledString, omitLabel, labels, Records.hiddenLabel, update_of_ne hi]

private theorem extra_update (i j : Fin N) (hne : i ≠ j)
    (E : DB N) (h : Hist k t) (a : Option (Fin N)) :
    extraLabel (omitLabel (labels k t F) j) U i (update E j a,h) =
      extraLabel (omitLabel (labels k t F) j) U i (E,h) := by
  simp [extraLabel, omitLabel, labels, Records.hiddenLabel, update_of_ne hne]

/-- Both Gram matrices in the fit that omits the queried address are
fixed by pinching on its sign. -/
theorem tag_gram (i y : Fin N) (u : Fin N × Fin b × Fin (2*N)) (hne : i ≠ u.1) :
    let R₀ := revealColumns (rowsOf (Records.trajectoryBlock L D init P F z)
      (hiddenSector (workGroup D P) F) (some u)) (omitLabel (labels k t F) u.1)
    (∀ s, pinch (workTag D P) (gram (R₀.X U s)) = gram (R₀.X U s)) ∧
    (∀ s, pinch (workTag D P) (gram (R₀.Y U s i (some y))) =
      gram (R₀.Y U s i (some y))) := by
  let ζ := omitLabel (labels k t F) u.1
  constructor
  · intro s
    apply filtered_gram F L D init P z u _ (fun c => decide (sampledString ζ U c = s))
    · intro E h a
      rw [show sampledString ζ U (update E u.1 a,h) = _ from omit_update F U u.1 E h a]
    · intro r E h
      simp [revealColumns, restrictColumns, ζ]
  · intro s
    apply filtered_gram F L D init P z u _
      (fun c => decide (extraLabel ζ U i c = some y ∧ sampledString ζ U c = s))
    · intro E h a
      rw [show sampledString ζ U (update E u.1 a,h) = _ from omit_update F U u.1 E h a,
        show extraLabel ζ U i (update E u.1 a,h) = _ from extra_update F U i u.1 hne E h a]
    · intro r E h
      simp only [revealColumns, restrictColumns, Matrix.of_apply, decide_eq_true_eq, ζ]
      split_ifs <;> simp_all

end
end Collision.CubeRoot.Physical
