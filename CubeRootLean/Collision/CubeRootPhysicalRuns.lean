module

public import Collision.CubeRootForcing
public import Collision.CubeRootPhysicalStep
import Mathlib.Tactic

/-! # Subtracting two linear combinations of physical runs

The reference tables differ at the right address. Every query contributes
a discrepancy before its instrument, with one coordinate for each earlier
outcome history and each query basis element. The exact endpoint difference
obeys the corrected recurrence driven by those discrepancies.
-/

@[expose] public section
namespace Collision.Circuit
open Finset Function
noncomputable section

variable {X Y Q B I J A : Type} [Fintype Q] [Fintype B] [Fintype I] [Fintype J] {b : ℕ}

/-- The error vector for the entire interval in the original query basis. -/
def runError (G G' : X → Y) (H : I → X → Y) (H' : J → X → Y)
    (v : I → Q → ℂ) (v' : J → Q → ℂ) :
    {n : ℕ} → Circuit X Y Q B n → ErrorIndex B Q n → ℂ
  | _, .start, i => Empty.elim i
  | _, .step D _ _, .inl i => D.runError G G' H H' v v' i
  | _, .step D O _, .inr (u,q) =>
    CubeRoot.stepError O G G' H H'
      (fun a => D.runSegment (v a) (H a) u) (fun a => D.runSegment (v' a) (H' a) u) q

theorem runSegment_sum_step (D : Circuit X Y Q B b) (O : Query X Y Q) (K : Instrument Q Q B)
    (H : I → X → Y) (v : I → Q → ℂ) (u : Outcomes B b) (k : B) :
    (∑ a, (D.step O K).runSegment (v a) (H a) (u,k)) =
      K.map k (∑ a, shiftAt O (H a) (D.runSegment (v a) (H a) u)) := by
  rw [map_sum]
  rfl

/-- The supplied forcing input agrees with the first combination at every
cut immediately preceding an actual query. -/
def MatchesRuns (x : ResponseInput X Y Q B A) (p : AddressPair X) (G : X → Y)
    (z : Y) (h : A) (H : I → X → Y) (v : I → Q → ℂ) :
    {n : ℕ} → Circuit X Y Q B n → Prop
  | _, .start => True
  | _, .step D _ _ => D.MatchesRuns x p G z h H v ∧
    ∀ u, x _ D G z p.left (h,u) = ∑ a, D.runSegment (v a) (H a) u

variable (D : Circuit X Y Q B b) (x : ResponseInput X Y Q B A) (p : AddressPair X)
  (G : X → Y) (z : Y) (h : A) (H : I → X → Y) (H' : J → X → Y)
  (v : I → Q → ℂ) (v' : J → Q → ℂ)

theorem matchesRuns_of_forall (hx : ∀ n (D' : Circuit X Y Q B n) u,
    x n D' G z p.left (h,u) = ∑ a, D'.runSegment (v a) (H a) u) :
    D.MatchesRuns x p G z h H v := by
  induction D with
  | start => trivial
  | step D O K ih => exact ⟨ih, hx _ D⟩

variable [DecidableEq X]

theorem corrected_runError_of_matches (hx : D.MatchesRuns x p G z h H v) :
    D.corrected x p G z h ((∑ a, v' a) - ∑ a, v a)
      (D.runError (update G p.left z) (update (update G p.left z) p.right z) H H' v v') =
      fun u => ((∑ a, D.runSegment (v' a) (H' a) u.1) -
        ∑ a, D.runSegment (v a) (H a) u.1) u.2 := by
  induction D with
  | start => rfl
  | @step n D O K ih =>
    obtain ⟨hprev, hlast⟩ := hx
    funext ⟨⟨u,k⟩,q⟩
    rw [corrected, runSegment_sum_step, runSegment_sum_step, ← map_sub]
    refine congrFun (congrArg (K.map k) ?_) q
    let G₁ := update G p.left z
    let G₂ := update G₁ p.right z
    let w (a : I) := D.runSegment (v a) (H a) u
    let w' (a : J) := D.runSegment (v' a) (H' a) u
    change shiftAt O G₂ (fun j =>
      D.corrected x p G z h ((∑ a, v' a) - ∑ a, v a) (D.runError G₁ G₂ H H' v v') (u,j)) +
      changed O G₁ p.right z (x _ D G z p.left (h,u)) +
      CubeRoot.stepError O G₁ G₂ H H' w w' = _
    rw [ih hprev, hlast u]
    funext j
    simp only [CubeRoot.stepError, changed, w, w', Pi.sub_apply, Pi.add_apply, G₂, shiftAt]
    abel

/-- A forcing input defined by a physical combination on arbitrary
prefixes satisfies the corrected endpoint identity. -/
theorem corrected_runError (hx : ∀ n (D' : Circuit X Y Q B n) u,
    x n D' G z p.left (h,u) = ∑ a, D'.runSegment (v a) (H a) u) :
    D.corrected x p G z h ((∑ a, v' a) - ∑ a, v a)
      (D.runError (update G p.left z) (update (update G p.left z) p.right z) H H' v v') =
      fun u => ((∑ a, D.runSegment (v' a) (H' a) u.1) -
        ∑ a, D.runSegment (v a) (H a) u.1) u.2 :=
  D.corrected_runError_of_matches x p G z h H H' v v'
    (D.matchesRuns_of_forall x p G z h H v hx)

end
end Collision.Circuit
