module

public import Collision.CubeRootBaseSign
public import Collision.CubeRootFitMap
public import Collision.CubeRootPoolAction
import Mathlib.Tactic

/-! # Sign support for fits with sample-dependent coefficients

When a group is pooled at j, its coefficients and prediction test are
independent of cell j. Splitting a coefficient by the finitely many
possible sample strings reduces the argument to a Boolean filter.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix PartialCompression Real Function Circuit LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} (F U : Mask N)

theorem unrecord_weighted {S : Type} [Fintype S] (i y j : Fin N) (v : Table N → ℂ)
    (G : Table N) (s : DB N → S) (p : DB N → Prop) (a : S → ℂ)
    (good : Fin N → Prop) (hij : j ≠ i) (hj : F j = true)
    (hs : ∀ E x, s (update E j x) = s E) (hp : ∀ E x, p (update E j x) ↔ p E)
    (hv : ∀ H : Table N, ¬good (H j) → v H = 0) (hg : ¬good (G j)) :
    unrecord F (eraseCell i y
      (fun E => a (s E) * (if p E then encode (Records.mask (F,F)).toList v E else 0))) G = 0 := by
  let B (l : S) (E : DB N) := decide (s E = l ∧ p E)
  let X (l : S) := fun E => if B l E then encode (Records.mask (F,F)).toList v E else 0
  have he : (fun E => a (s E) * (if p E then encode (Records.mask (F,F)).toList v E else 0)) =
      ∑ l, a l • X l := by
    funext E
    rw [Finset.sum_apply, sum_eq_single (s E)]
    · simp [X,B]
    · intro l _ hn
      simp [X,B,Ne.symm hn]
    · simp
  have hzero (l : S) : unrecord F (eraseCell i y (X l)) G = 0 := by
    exact unrecord_erase_support F i y j v G (B l) good hij hj
      (by intros; simp [B,hs,hp]) hv hg
  simp only [he, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hzero,
    smul_zero, sum_const_zero]

theorem omit_stable (j : Fin N) (h : Hist k t) (E : DB N) (x : Option (Fin N)) :
    sampledString (omitLabel (labels k t F) j) U (update E j x,h) =
      sampledString (omitLabel (labels k t F) j) U (E,h) := by
  funext a
  by_cases ha : a = j
  · simp [sampledString,omitLabel,ha]
  · simp [sampledString,omitLabel,labels,Records.hiddenLabel,update_of_ne ha]

theorem label_stable (i j : Fin N) (hij : i ≠ j) (h : Hist k t) (E : DB N)
    (x : Option (Fin N)) :
    extraLabel (labels k t F) U i (update E j x,h) = extraLabel (labels k t F) U i (E,h) := by
  simp [extraLabel,labels,Records.hiddenLabel,update_of_ne hij]

variable (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (z : DB N) (i y : Fin N) (u : Fin N × Fin b × Fin (2*N))
    (r : WorkRow d k b) (hg : hiddenSector (workGroup D P) F r = some u)
    (G : Table N) (h : Hist k t) (hne : i ≠ u.1)
    (hw : workTag D P r ≠ (P u.2.1).negative u.2.2 (G u.1))

include hg hne hw in
theorem left_correct (M : DB N → Matrix (WorkRow d k b) (WorkRow d k b) ℂ)
    (hM : ∀ s, pinch (workTag D P) (M s) = M s) (l : WorkRow d k b) :
    let s := fun E => sampledString (omitLabel (labels k t F) u.1) U (E,h)
    let g := hiddenSector (workGroup D P) F
    let X := Records.trajectoryBlock L D init P F z
    unrecord F (eraseCell i y (fun E => M (s E) r l *
      (if extraLabel (labels k t F) U i (E,h) = some y then rowsOf X g (some u) l (E,h)
       else 0))) G = 0 := by
  intro s g X
  by_cases ht : workTag D P r = workTag D P l
  · by_cases hl : g l = some u
    · let v (H : Table N) := slice F z (base L D init P) l (H,h)
      let test (E : DB N) := extraLabel (labels k t F) U i (E,h) = some y
      let good (a : Fin N) := workTag D P l = (P u.2.1).negative u.2.2 a
      have hz := unrecord_weighted F i y u.1 v G s test (fun w => M w r l) good hne.symm
        (group_sign F D P r u hg).1 (omit_stable F U u.1 h)
        (fun E x => by unfold test; rw [label_stable F U i u.1 hne])
        (fun H hv => base_sign F z L D init P l u hl H h hv)
        (fun hc => hw (ht.trans hc))
      simp only [v, trajectory_slice, test] at hz
      simp only [rowsOf, of_apply, hl, ite_true]
      exact hz
    · simp [rowsOf,hl]
      change unrecord F (eraseCell i y 0) G = 0
      simp
  · have hz (w) : M w r l = 0 := by
      rw [← hM w]
      simp [pinch,ht]
    simp [hz]
    change unrecord F (eraseCell i y 0) G = 0
    simp

end
end Collision.CubeRoot.Physical
