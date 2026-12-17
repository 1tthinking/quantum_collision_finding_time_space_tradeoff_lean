module

public import Collision.Cubic
public import Collision.CubeRootDecode
import Mathlib.Tactic

/-! # A sign basis for a query

A basis change within each address sector diagonalizes the oracle in
the XOR model. The frequency, together with the oracle value, determines
the sign. We allow up to twice as many frequencies as values.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
noncomputable section

variable {X Y Q Q' : Type} [Fintype Q] [Fintype Q'] [DecidableEq Y] {m : ℕ}

/-- A representation of one oracle slot in sectors labelled by a single bit.
It is enough to charge the frequency once per address and time. -/
structure PhaseBasis (O : Query X Y Q) (m : ℕ) where
  encode : (Q → ℂ) →ₗ[ℂ] (Q → ℂ)
  frequency : Q → Fin m
  negative : Fin m → Y → Bool
  iso : ∀ v, mass (encode v) = mass v
  sector : ∀ (H : X → Y) (v : Q → ℂ) (q : Q) (y : Option Y),
    encode (fun j => if (O.address j).map H = y then v j else 0) q =
    if (O.address q).map H = y then encode v q else 0
  diagonal : ∀ (H : X → Y) (v : Q → ℂ) (q : Q),
    encode (shiftAt O H v) q =
      (if ((O.address q).map H).map (negative (frequency q)) = some true
       then -1 else 1 : ℂ) * encode v q

namespace PhaseBasis
variable {O : Query X Y Q} (F : PhaseBasis O m)

def sign (q : Q) := F.negative (F.frequency q)

def label (H : X → Y) (q : Q) := ((O.address q).map H).map (F.sign q)

def tag (H : X → Y) (v : Q → ℂ) (q : Q) (y : Option Bool) : ℂ :=
  if F.label H q = y then F.encode v q else 0

/-- On a true run the two readouts are exactly the query input and
output, both in the same basis. -/
theorem read_tag (H : X → Y) (v : Q → ℂ) :
    tagSum (F.tag H v) = F.encode v ∧ tagDiff (F.tag H v) = F.encode (shiftAt O H v) := by
  refine ⟨tagSum_single (F.label H) (F.encode v), ?_⟩
  exact (tagDiff_single (F.label H) (F.encode v)).trans
    (funext fun q => (F.diagonal H v q).symm)

/-- The same identities for a linear combination of runs on different tables.
The output is the sum of the individual query outputs. -/
theorem read_combination {I : Type} [Fintype I] (a : I → ℂ)
    (H : I → X → Y) (v : I → Q → ℂ) :
    let u := ∑ i, a i • F.tag (H i) (v i)
    tagSum u = F.encode (∑ i, a i • v i) ∧
    tagDiff u = F.encode (∑ i, a i • shiftAt O (H i) (v i)) := by
  dsimp only
  rw [map_sum, map_sum]
  constructor
  · funext q
    simp only [tagSum, Finset.sum_apply, Pi.smul_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, ← (F.read_tag (H i) (v i)).1]
    simp only [tagSum, smul_add]
  · funext q
    simp only [tagDiff, Finset.sum_apply, Pi.smul_apply, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, ← (F.read_tag (H i) (v i)).2]
    simp only [tagDiff, smul_sub, smul_add]

theorem decode_bound {I : Type} [Fintype I] (a : I → ℂ)
    (H : I → X → Y) (v : I → Q → ℂ) :
    let u := ∑ i, a i • F.tag (H i) (v i)
    mass (∑ i, a i • v i) ≤ 2 * ∑ q, mass (u q) ∧
    mass (∑ i, a i • shiftAt O (H i) (v i)) ≤ 2 * ∑ q, mass (u q) := by
  intro u
  have h (q) : u q none = 0 ∨ u q (some false) = 0 ∧ u q (some true) = 0 := by
    cases he : O.address q with
    | none => right; simp [u, tag, label, he]
    | some i => left; simp [u, tag, label, he]
  obtain ⟨h₁,h₂⟩ := F.read_combination a H v
  rw [← F.iso (∑ i, a i • v i), ← h₁, ← F.iso (∑ i, a i • shiftAt O (H i) (v i)), ← h₂]
  exact ⟨mass_tagSum_le_of_separate u h, mass_tagDiff_le_of_separate u h⟩

/-- Relabelling the workspace, e.g. by a single finite ordinal,
preserves the sign representation and both norm identities. -/
def reindex (e : Q ≃ Q') : PhaseBasis (O.reindex e) m where
  encode :=
    { toFun := fun v q => F.encode (v ∘ e) (e.symm q)
      map_add' := by
        intro u v
        change F.encode (u ∘ e + v ∘ e) ∘ e.symm = _
        rw [map_add]
        rfl
      map_smul' := by
        intro a v
        change F.encode (a • (v ∘ e)) ∘ e.symm = _
        rw [map_smul]
        rfl }
  frequency := F.frequency ∘ e.symm
  negative := F.negative
  iso := by
    intro v
    exact (e.symm.sum_comp (fun q => ‖F.encode (v ∘ e) q‖^2)).trans
      ((F.iso (v ∘ e)).trans (e.sum_comp (fun q => ‖v q‖^2)))
  sector := by
    intro H v q y
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def, Query.reindex, e.symm_apply_apply] using!
      F.sector H (v ∘ e) (e.symm q) y
  diagonal := by
    intro H v q
    have he : (shiftAt (O.reindex e) H v) ∘ e = shiftAt O H (v ∘ e) := by
      funext j
      simp only [Function.comp_apply, shiftAt, Query.perm, Query.reindex,
        Equiv.coe_fn_symm_mk, e.symm_apply_apply]
      cases O.address j <;> simp
    change F.encode ((shiftAt (O.reindex e) H v) ∘ e) (e.symm q) = _
    rw [he]
    exact F.diagonal H (v ∘ e) (e.symm q)

end PhaseBasis
end
end Collision.CubeRoot
