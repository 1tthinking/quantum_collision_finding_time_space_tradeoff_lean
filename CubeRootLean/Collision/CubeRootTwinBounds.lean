module

public import Collision.CubeRootTwinRuns
public import Collision.CubeRootTapeError
import Mathlib.Tactic

/-! # Reading the two query costs off the physical difference

The visible update is outside the mask. Both oracles within a column
therefore agree with the corresponding table on every visible address,
and the two reference tables agree on all hidden addresses.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Circuit Matrix Finset Function
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} {r : ℝ}
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (B : Draw N → Fin N → Multiplier N k t)
    (F : Draw N → Fin N → Fin N → Multiplier N k t)
    (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r)
    (hN : 2 ≤ N) (p : AddressPair (Fin N)) (G : Table N) (y : Fin N)
    (h : Hist k t) (ω : TwinSample N) (hl : ω.2.1 p.left = true) (hr : ω.2.1 p.right = false)

include hN hl hr

theorem own_bound :
    let C := (runs L init B F).comparison L D init (twinLaw μ)
    let z := draw ω G y
    mass (C.own p G y h ω) ≤ 12 * (b : ℝ) * mass (col
      (Projectors.Q (sectorAt D P z.1) readAddr p.left
        (delta L D init P B F z p.right p.left)) (twinRight ω G) h) := by
  let u := runs L init B F
  let a := u.before ω G y p.left h
  let a' := u.after ω G y p h
  let m := ω.2.1
  let I := update G p.left y
  let J := update I p.right y
  have hg : ∀ j, m j = true → I j = J j := by
    intro j hj
    have hne : j ≠ p.right := by
      intro he
      subst j
      simp [m,hr] at hj
    exact (update_of_ne hne _ _).symm
  have hm := ownError_le D P I J (a.oracle m I) (a'.oracle m J) a.v a'.v m hN
    (fun _ _ hh => by simp [Runs.oracle, hh]) (fun _ _ hh => by simp [Runs.oracle, hh]) hg p.left
  intro C z
  apply hm.trans_eq
  let A := delta L D init P B F z p.right p.left
  have diff : tagged D P m J a' - tagged D P m I a =
      col A (twinRight ω G) h := diff_read L D init P B F ω G y h p hl
  apply congrArg (12 * (b : ℝ) * ·)
  unfold mass
  refine sum_congr rfl fun s _ => ?_
  erw [col_own D P ω G h p.left A s, ← diff]
  rfl

theorem other_bound :
    let C := (runs L init B F).comparison L D init (twinLaw μ)
    let z := draw ω G y
    mass (C.other p G y h ω) ≤ 12 * (b : ℝ) * mass (col
      (Projectors.P (sectorAt D P z.1) readAddr (wrong D P z) p.left
        (delta L D init P B F z p.right p.left)) (twinRight ω G) h) := by
  let u := runs L init B F
  let a := u.before ω G y p.left h
  let a' := u.after ω G y p h
  let m := ω.2.1
  let I := update G p.left y
  let J := update I p.right y
  have hg : ∀ j, m j = true → I j = J j := by
    intro j hj
    have hne : j ≠ p.right := by
      intro he
      subst j
      simp [m,hr] at hj
    exact (update_of_ne hne _ _).symm
  have hm := otherError_le D P I J (a.oracle m I) (a'.oracle m J) a.v a'.v m hN
    (fun _ _ hh => by simp [Runs.oracle, hh]) (fun _ _ hh => by simp [Runs.oracle, hh]) hg p.left
  intro C z
  apply hm.trans_eq
  let A := delta L D init P B F z p.right p.left
  have diff : tagged D P m J a' - tagged D P m I a =
      col A (twinRight ω G) h := diff_read L D init P B F ω G y h p hl
  apply congrArg (12 * (b : ℝ) * ·)
  unfold mass
  refine sum_congr rfl fun s _ => ?_
  erw [col_other D P ω G y h p.left A s, ← diff]
  rfl

end
end Collision.CubeRoot.Physical
