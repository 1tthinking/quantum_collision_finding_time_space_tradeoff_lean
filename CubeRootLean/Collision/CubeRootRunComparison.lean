module

public import Collision.CubeRootPhysicalCost
public import Collision.CubeRootPhysicalSupport
import Mathlib.Tactic

/-! # Physical trajectories as a masked comparison

For a given old address the first combination is shared by all prospective
partners. Only hidden entries vary within each combination. At an old
address outside the mask the replacement input can be left unchanged.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Function Circuit
noncomputable section

variable {X Y Q B α : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [Fintype Q] [Fintype B] [Fintype α] {t b i j : ℕ} {r : ℝ}

/-- A linear combination of physical runs with a common visible table.
Scalar coefficients are included in the initial vectors. -/
structure Runs (X Y Q α : Type) where
  hidden : α → X → Y
  v : α → Q → ℂ

namespace Runs

def oracle (u : Runs X Y Q α) (m : X → Bool) (G : X → Y) (a : α) (q : X) :=
  if m q then u.hidden a q else G q

def atCut (u : Runs X Y Q α) (m : X → Bool) (G : X → Y) (D : Circuit X Y Q B b)
    (o : Outcomes B b) : Q → ℂ := ∑ a, D.runSegment (u.v a) (u.oracle m G a) o

end Runs

abbrev Sample (X : Type) (i j : ℕ) := MaskSample X (Fin i) (Fin j)

structure RunFamily (X Y Q B α : Type) (i j t : ℕ) where
  before : Sample X i j → (X → Y) → Y → X → History B t → Runs X Y Q α
  after : Sample X i j → (X → Y) → Y → AddressPair X → History B t → Runs X Y Q α

namespace RunFamily
variable (u : RunFamily X Y Q B α i j t)
    (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (law : MaskLaw X (Fin i) (Fin j) r)

def input (ω : Sample X i j) : ResponseInput X Y Q B (History B t) :=
  fun n P G z x h =>
    if ω.2.1 x then (u.before ω G z x h.1).atCut ω.2.1 (update G x z) P h.2
    else L.recordInput init n P G z x h

def start (p : AddressPair X) (G : X → Y) (z : Y) (h : History B t) (ω : Sample X i j) :=
  (∑ a, (u.after ω G z p h).v a) - ∑ a, (u.before ω G z p.left h).v a

def discrepancy (p : AddressPair X) (G : X → Y) (z : Y) (h : History B t) (ω : Sample X i j) :=
  let A := u.before ω G z p.left h
  let B' := u.after ω G z p h
  let H := update G p.left z
  let H' := update H p.right z
  D.runError H H' (A.oracle ω.2.1 H) (B'.oracle ω.2.1 H') A.v B'.v

def comparison : Comparison X Y Q B t b r where
  rates := i
  coins := j
  law := law
  x := u.input L init
  initial := u.start
  own p G z h ω := D.ownError p.left (u.discrepancy D p G z h ω)
  other p G z h ω := D.otherError p.left (u.discrepancy D p G z h ω)
  support := by
    intro p G z h l
    refine D.otherError_support law p (u.discrepancy D p G z h) ?_ l
    intro ω _ q hq
    exact D.runError_support _ _ _ _ _ _ ω.2.1
      (fun _ _ hm => by simp [Runs.oracle, hm])
      (fun _ _ hm => by simp [Runs.oracle, hm]) q hq

/-- Exact endpoint identity on every retained pair. -/
theorem last (p : AddressPair X) (G : X → Y) (z : Y) (h : History B t)
    (ω : Sample X i j) (hω : ω.2.1 p.left = true) :
    let H := update G p.left z
    let H' := update H p.right z
    (u.comparison L D init law).last D p G z h ω =
      fun o => ((u.after ω G z p h).atCut ω.2.1 H' D o.1 -
        (u.before ω G z p.left h).atCut ω.2.1 H D o.1) o.2 := by
  intro H H'
  let A := u.before ω G z p.left h
  let B' := u.after ω G z p h
  change D.corrected (u.input L init ω) p G z h (u.start p G z h ω)
    (D.ownError p.left (u.discrepancy D p G z h ω) +
      D.otherError p.left (u.discrepancy D p G z h ω)) = _
  rw [D.ownError_add_otherError]
  exact D.corrected_runError (u.input L init ω) p G z h
    (A.oracle ω.2.1 H) (B'.oracle ω.2.1 H') A.v B'.v
    (fun _ _ _ => by simp only [input, hω, ↓reduceIte]; rfl)

end RunFamily
end
end Collision.CubeRoot
