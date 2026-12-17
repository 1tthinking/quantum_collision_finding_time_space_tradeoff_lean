module

public import Collision.CubeRootPhysicalRuns
public import Collision.CubeRootMaskLaw
import Mathlib.Tactic

/-! # Address support of the physical discrepancy

The computational coordinate of a discrepancy determines its address
independently of the mask. If that address is visible, each sum of runs
uses the shift of its own reference table. After separating the old
record, a nonzero discrepancy requires a third hidden address.
-/

@[expose] public section
namespace Collision
noncomputable section

variable {X Y Q B I J : Type} [Fintype I] [Fintype J]

namespace CubeRoot

theorem stepError_support (O : Query X Y Q) (G G' : X → Y)
    (H : I → X → Y) (H' : J → X → Y) (v : I → Q → ℂ) (v' : J → Q → ℂ)
    (m : X → Bool) (h : ∀ a i, m i = false → H a i = G i)
    (h' : ∀ a i, m i = false → H' a i = G' i) (q : Q)
    (hq : stepError O G G' H H' v v' q ≠ 0) :
    ∃ i, O.address q = some i ∧ m i = true := by
  rw [stepError_sub] at hq
  cases he : O.address q with
  | none =>
    simp [slotDefect, shiftAt, Query.perm, he] at hq
  | some i =>
    refine ⟨i, rfl, ?_⟩
    cases hm : m i with
    | true => rfl
    | false =>
      have hv (a) := h a i hm
      have hv' (a) := h' a i hm
      simp [slotDefect, shiftAt, Query.perm, he, hv, hv'] at hq

end CubeRoot

namespace Circuit
open CubeRoot

variable [Fintype Q] [Fintype B] {b : ℕ}

/-- Address read at a discrepancy coordinate, or none for a skip. -/
def errorAddress : {n : ℕ} → Circuit X Y Q B n → ErrorIndex B Q n → Option X
  | _, .start, j => Empty.elim j
  | _, .step D _ _, .inl j => D.errorAddress j
  | _, .step _ O _, .inr (_,q) => O.address q

variable (D : Circuit X Y Q B b)

theorem runError_support (G G' : X → Y) (H : I → X → Y) (H' : J → X → Y)
    (v : I → Q → ℂ) (v' : J → Q → ℂ) (m : X → Bool)
    (h : ∀ a i, m i = false → H a i = G i)
    (h' : ∀ a i, m i = false → H' a i = G' i) (j : ErrorIndex B Q b)
    (hj : D.runError G G' H H' v v' j ≠ 0) :
    ∃ i, D.errorAddress j = some i ∧ m i = true := by
  induction D with
  | start => exact Empty.elim j
  | step D O K ih =>
    rcases j with j | ⟨u,q⟩
    · exact ih j hj
    · exact stepError_support O G G' H H' (fun a => D.runSegment (v a) (H a) u)
        (fun a => D.runSegment (v' a) (H' a) u) m h h' q hj

variable [DecidableEq X]

/-- The part of a discrepancy supported at one fixed address. -/
def ownError (i : X) (e : ErrorIndex B Q b → ℂ) (j : ErrorIndex B Q b) :=
  if D.errorAddress j = some i then e j else 0

/-- The complementary part, with zero amplitude at the fixed address. -/
def otherError (i : X) (e : ErrorIndex B Q b → ℂ) (j : ErrorIndex B Q b) :=
  if D.errorAddress j = some i then 0 else e j

theorem ownError_add_otherError (i : X) (e : ErrorIndex B Q b → ℂ) :
    D.ownError i e + D.otherError i e = e := by
  funext j
  by_cases hj : D.errorAddress j = some i <;> simp [ownError, otherError, hj]

theorem runError_split (i : X) (G G' : X → Y) (H : I → X → Y) (H' : J → X → Y)
    (v : I → Q → ℂ) (v' : J → Q → ℂ) :
    D.runError G G' H H' v v' =
      D.ownError i (D.runError G G' H H' v v') +
      D.otherError i (D.runError G G' H H' v v') :=
  (D.ownError_add_otherError i _).symm

theorem ownError_mass_add_otherError_mass (i : X) (e : ErrorIndex B Q b → ℂ) :
    mass (D.ownError i e) + mass (D.otherError i e) = mass e := by
  simp only [mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : D.errorAddress j = some i <;> simp [ownError, otherError, hj]

variable {R U : Type} [Fintype X] [Fintype R] [Fintype U] {r : ℝ}

/-- The witness address for the support field of a comparison can be
chosen before drawing the mask. A skip has zero discrepancy for every
retained draw and may use the left address as an arbitrary witness. -/
theorem otherError_support (law : MaskLaw X R U r) (p : AddressPair X)
    (e : MaskSample X R U → ErrorIndex B Q b → ℂ)
    (he : ∀ ω, 0 < law.cond p ω → ∀ j, e ω j ≠ 0 →
      ∃ i, D.errorAddress j = some i ∧ ω.2.1 i = true) (j : ErrorIndex B Q b) :
    ∃ i, ∀ ω, 0 < law.cond p ω → D.otherError p.left (e ω) j ≠ 0 →
      i ≠ p.left ∧ i ≠ p.right ∧ ω.2.1 i = true := by
  refine ⟨(D.errorAddress j).getD p.left, ?_⟩
  intro ω hω hj
  have hleft : D.errorAddress j ≠ some p.left := by
    intro h
    simp [otherError, h] at hj
  rw [otherError, ite_eq_right hleft] at hj
  obtain ⟨i,hi,hm⟩ := he ω hω j hj
  rw [hi, Option.getD_some]
  refine ⟨fun h => hleft (hi.trans (congrArg some h)), ?_, hm⟩
  intro h
  rw [h, (law.cond_retained p ω hω).2] at hm
  contradiction

/-- Direct support for the complementary discrepancy of two sums of runs. -/
theorem otherRunError_support (law : MaskLaw X R U r) (p : AddressPair X)
    (G G' : X → Y) (H : MaskSample X R U → I → X → Y) (H' : MaskSample X R U → J → X → Y)
    (v : MaskSample X R U → I → Q → ℂ) (v' : MaskSample X R U → J → Q → ℂ)
    (h : ∀ ω, 0 < law.cond p ω → ∀ a i, ω.2.1 i = false → H ω a i = G i)
    (h' : ∀ ω, 0 < law.cond p ω → ∀ a i, ω.2.1 i = false → H' ω a i = G' i)
    (j : ErrorIndex B Q b) :
    ∃ i, ∀ ω, 0 < law.cond p ω →
      D.otherError p.left (D.runError G G' (H ω) (H' ω) (v ω) (v' ω)) j ≠ 0 →
      i ≠ p.left ∧ i ≠ p.right ∧ ω.2.1 i = true :=
  D.otherError_support law p (fun ω => D.runError G G' (H ω) (H' ω) (v ω) (v' ω))
    (fun ω hω => D.runError_support G G' (H ω) (H' ω) (v ω) (v' ω) ω.2.1 (h ω hω) (h' ω hω)) j

end Circuit
end
end Collision
