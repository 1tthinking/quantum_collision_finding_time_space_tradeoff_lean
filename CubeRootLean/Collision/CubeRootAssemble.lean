module

public import Collision.CubeRootPartnerCircuit
public import Collision.CubeRootProjectors
public import Collision.CubeRootReindex
import Mathlib.Tactic

/-! # Turning the two changes into an interval sample

Keep all addresses, assigning zero operations to inactive indices.
Only the matrix dimensions are reindexed. This leaves the squared
norms and the individual and joint operator bounds unchanged.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix
open scoped BigOperators
noncomputable section

variable {I J L B : Type} [Fintype I] [Fintype J] [Fintype L] [DecidableEq B]
  {N : ℕ} {ε T H : ℝ}
  (g : I → B) (addr : B → Option (Fin N)) (negative : Fin N → B → L → Bool)
  (X X' : Matrix I J ℂ) (Y : Fin N → Matrix I L ℂ) (R : Fin N → Matrix J L ℂ)
  (W : Fin N → Matrix I J ℂ) (Z : Fin N → Matrix I I ℂ)
  (hr : RightCap R (H * ε⁻¹^2 * (ε^3 * T))) (hs' : SingleCap R (H * ε⁻¹^2))
  (hz : LeftCap Z (H * T)) (hp : ∀ k, pinch g (Z k) = Z k)

include hr hs' hz hp in
def assemble : ChangeSample ε T H :=
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  let l := Fintype.equivFin L
  let g' := g ∘ e.symm
  let neg' := fun i b => negative i b ∘ l.symm
  { hidden := N
    visible := N
    rows := Fintype.card I
    cols := Fintype.card J
    out := Fintype.card L
    X := Matrix.reindex e f X
    X' := Matrix.reindex e f X'
    Y := fun i => Matrix.reindex e l (Y i)
    R := fun i => Matrix.reindex f l (R i)
    W := fun i => Matrix.reindex e f (W i)
    Z := fun i => Matrix.reindex e e (Z i)
    P := Projectors.P g' addr neg'
    Q := Projectors.Q g' addr
    Q' := Projectors.Q' g' addr
    joint := hr.reindex (Equiv.refl _) f l
    single := hs'.reindex (Equiv.refl _) f l
    partner := hz.reindex (Equiv.refl _) e
    contraction := Projectors.contraction g' addr neg'
    preserve := fun i k => Projectors.preserve g' addr neg' i
      (show pinch g' (Matrix.reindex e e (Z k)) = _ from congrArg (Matrix.reindex e e) (hp k))
    disjoint := Projectors.disjoint g' addr
    commute := fun i A => Projectors.commute g' addr i A (Matrix.reindex f l (R i)) }

omit [DecidableEq B] [Fintype I] [Fintype L] in
theorem reindex_P {I' L' : Type} (e : I ≃ I') (l : L ≃ L') (i : Fin N) (A : Matrix I L ℂ) :
    Projectors.P (g ∘ e.symm) addr (fun i b => negative i b ∘ l.symm) i
      (Matrix.reindex e l A) = Matrix.reindex e l (Projectors.P g addr negative i A) := rfl

include hr hs' hz hp in
theorem assemble_costs :
    let s := assemble g addr negative X X' Y R W Z hr hs' hz hp
    s.recordError = ∑ i, hs (Y i - X * R i) ∧
    s.tagError = ∑ i, hs (Projectors.P g addr negative i (X * R i)) ∧
    s.inputChange = hs (X - X') ∧ s.partnerMass = ∑ k, hs (W k) ∧
    s.partnerError = ∑ k, hs (W k - Z k * X) ∧
    s.input = ∑ i, hs (Y i - X' * R i) ∧
    s.endpoints = ∑ k, ∑ i, hs (W k * R i) ∧
    s.own = ∑ k, ∑ i, hs (Projectors.Q g addr i (W k * R i)) ∧
    s.other = ∑ k, ∑ i, hs (Projectors.P g addr negative i (W k * R i)) := by
  have hq {I' L' : Type} (e : I ≃ I') (l : L ≃ L') (i : Fin N) (A : Matrix I L ℂ) :
      Projectors.Q (g ∘ e.symm) addr i (Matrix.reindex e l A) =
        Matrix.reindex e l (Projectors.Q g addr i A) := rfl
  dsimp only [ChangeSample.recordError, ChangeSample.tagError, ChangeSample.inputChange,
    ChangeSample.partnerMass, ChangeSample.partnerError, ChangeSample.input,
    ChangeSample.endpoints, ChangeSample.own, ChangeSample.other, assemble]
  simp only [Collision.CubeRoot.reindex_mul, reindex_sub, reindex_P, hq, hs_reindex, and_self]

end
end Collision.CubeRoot
