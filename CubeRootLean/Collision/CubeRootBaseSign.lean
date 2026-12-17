module

public import Collision.CubeRootEncodedRows
import Mathlib.Tactic

/-! # Sign support of the original trajectory columns

A nonpooled sector fixes the address, query slot and frequency. On
a single physical table, a nonzero row of that sector has the sign
determined by the table entry at this address.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix Circuit LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} (F : Mask N) (z : DB N)
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D)

def workTag (r : WorkRow d k b) : Bool :=
  ((workSector D P r).map fun q => q.2.2.2).getD false

theorem group_sign (r : WorkRow d k b) (u : Fin N × Fin b × Fin (2*N))
    (hg : hiddenSector (workGroup D P) F r = some u) :
    F u.1 = true ∧ fullSector D P F r = some (u.1,u.2.1,u.2.2,workTag D P r) := by
  simp only [fullSector, sectorAt, hiddenSector, workGroup, workTag, Option.bind_some] at *
  cases h : workSector D P r with
  | none => simp [h] at hg
  | some a =>
    rcases a with ⟨j,p,f,s⟩
    cases hj : F j <;> simp [h,hj,Option.filter] at hg
    subst u
    simp [hj, Option.filter]

theorem group_none (r : WorkRow d k b) (hg : hiddenSector (workGroup D P) F r = none) :
    fullSector D P F r = none := by
  simp only [fullSector, sectorAt, hiddenSector, workGroup, Option.bind_some] at *
  cases h : workSector D P r with
  | none => rfl
  | some a =>
    rcases a with ⟨j,p,f,s⟩
    cases hj : F j <;> simp [h,hj,Option.filter] at *

private theorem signTape_support
    (β : Fin b → (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (s : Fin b → Fin d → Fin N → Bool) (G : Table N) (v : Fin d → ℂ)
    (ok : ∀ u (w : Fin d → ℂ) q (y : Option (Fin N)),
      β u (fun j => if (D.addressAt u j).map G = y then w j else 0) q =
        if (D.addressAt u q).map G = y then β u w q else 0)
    (r : TapeRow Bool (Fin d) (Fin k) b) (u : Fin b) (q : Fin d) (w : Bool) (j : Fin N)
    (ht : tapeSlot r = some (u,q,w)) (ha : D.addressAt u q = some j)
    (hw : w ≠ s u q (G j)) :
    signTape (Fin N) (Fin d) (Fin k) b β s (D.tape v G) r = 0 := by
  induction D with
  | start => simp [tapeSlot] at ht
  | @step n D O K ih =>
    rcases r with r | ⟨o,q',y⟩
    · rw [tapeSlot] at ht
      cases he : tapeSlot r with
      | none => simp [he] at ht
      | some a =>
        rcases a with ⟨u',q',w'⟩
        simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl,rfl,rfl⟩ := ht
        rw [addressAt_castSucc] at ha
        exact ih (fun a => β a.castSucc) (fun a => s a.castSucc)
          (fun a => by simpa using ok a.castSucc) r u' he ha hw
    · cases y with
      | none => simp [tapeSlot] at ht
      | some y =>
        simp only [tapeSlot, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl,rfl,rfl⟩ := ht
        rw [addressAt_last] at ha
        have hok := ok (Fin.last n)
        simp only [addressAt_last] at hok
        rw [D.signTape_last O K β s v G hok]
        simp [ha, Ne.symm hw]

private theorem phase_sector_zero (v : Fin d → ℂ) (G : Table N) (r : WorkRow d k b)
    (j : Fin N) (a : Fin b) (f : Fin (2*N)) (w : Bool)
    (hg : workSector D P r = some (j,a,f,w)) (hw : w ≠ (P a).negative f (G j)) :
    phaseRows D P (D.trajectory v G) r = 0 := by
  rcases r with r | r
  · rw [workSector] at hg
    cases hs : tapeSlot r with
    | none => simp [hs] at hg
    | some x =>
      rcases x with ⟨u,q,s⟩
      cases ha : D.addressAt u q with
      | none => simp [hs,ha] at hg
      | some i =>
        simp [hs,ha] at hg
        obtain ⟨rfl,rfl,rfl,rfl⟩ := hg
        change tapeScale b r • signTape (Fin N) (Fin d) (Fin k) b
          (fun u => (P u).encode) (fun u => (P u).sign) (D.tape v G) r = 0
        rw [signTape_support D _ _ G v (fun u => (P u).sector G) r u q s i hs ha hw,
          smul_zero]
  · simp [workSector] at hg

theorem base_sign (r : WorkRow d k b) (u : Fin N × Fin b × Fin (2*N))
    (hg : hiddenSector (workGroup D P) F r = some u) (G : Table N) (h : Hist k t)
    (hw : workTag D P r ≠ (P u.2.1).negative u.2.2 (G u.1)) :
    slice F z (base L D init P) r (G,h) = 0 := by
  have hs := (group_sign F D P r u hg).2
  simp only [fullSector,sectorAt,hiddenSector,Option.bind_some] at hs
  have he : workSector D P r = some (u.1,u.2.1,u.2.2,workTag D P r) := by
    cases ho : workSector D P r with
    | none => simp [ho] at hs
    | some x => cases hF : F x.1 <;> simp [ho,hF,Option.filter] at hs ⊢
                exact hs
  have hv : trajectoryColumns L D init P G r h = 0 :=
    phase_sector_zero D P (L.run init G h) G r _ _ _ _ he hw
  simp [slice, restrictColumns, base, hv]

end
end Collision.CubeRoot.Physical
