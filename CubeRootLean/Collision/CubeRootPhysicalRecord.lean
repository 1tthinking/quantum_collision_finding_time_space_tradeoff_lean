module

public import Collision.CubeRootTwinRuns
public import Collision.CubeRootReindex
import Mathlib.Tactic

/-! # Numbering physical draws and columns for the record reduction

The physical problem has one sample per draw and the same column type
for every message. Numbering these finite sets preserves the operator
caps and costs and both right-multiple identities.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Matrix Finset LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b T : ℕ} {ε H : ℝ}
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))

/-- The early right multipliers on the physical columns, indexed by the draw. -/
structure Early (T : ℕ) (H : ℝ) where
  R : Draw N → Fin N → Multiplier N k t
  joint : ∀ z, RightCap (R z) (H * ε⁻¹^2 * (ε^3 * T))
  single : ∀ z, SingleCap (R z) (H * ε⁻¹^2)
  records : drawMean μ (fun z => ∑ i,
    hs (target L D init P z i - X L D init P z * R z i)) ≤ H * ε * (ε^3 * T)
  tags : drawMean μ (fun z => ∑ i, hs (Projectors.P (sectorAt D P z.1) readAddr
    (wrong D P z) i (X L D init P z * R z i))) ≤ H * ε^3 / ε

namespace Early
variable {L D init P μ} (e : Early L D init P μ T H)

set_option linter.dupNamespace false in
/-- Physical comparison on the original draw and column types. -/
def Physical : Prop :=
  ∀ (X' : Draw N → Message N d k t b)
    (W : Draw N → Fin N → Message N d k t b),
    (∀ z, ∃ B, X' z = X L D init P z * B) →
    (∀ z j, ∃ B, X' z + W z j = Xnew L D init P z j * B) →
    ∃ C : Comparison (Fin N) (Fin N) (Fin d) (Fin k) t b (ε^3),
      4 * C.inputCost L D init ≤ H * b * drawMean μ
        (fun z => ∑ i, hs (target L D init P z i - X' z * e.R z i)) ∧
      2 * (C.cost (C.last D) + C.cost C.initial) ≤ H * drawMean μ
        (fun z => ∑ j, ∑ i, hs (W z j * e.R z i)) ∧
      C.cost C.own ≤ H * b * drawMean μ (fun z => ∑ j, ∑ i,
        hs (Projectors.Q (sectorAt D P z.1) readAddr i (W z j * e.R z i))) ∧
      C.cost C.other ≤ H * b * drawMean μ (fun z => ∑ j, ∑ i,
        hs (Projectors.P (sectorAt D P z.1) readAddr (wrong D P z) i (W z j * e.R z i)))


private theorem reindex_p {I B J K : Type} (f : J ≃ K)
    (g : I → B) (addr : B → Option (Fin N)) (neg : Fin N → B → J → Bool)
    (i : Fin N) (A : Matrix I J ℂ) :
    Projectors.P g addr (fun x l => neg x l ∘ f.symm) i
      (Matrix.reindex (Equiv.refl _) f A) =
      Matrix.reindex (Equiv.refl _) f (Projectors.P g addr neg i A) := rfl

private theorem reindex_q {I B J K : Type} (f : J ≃ K)
    (g : I → B) (addr : B → Option (Fin N)) (i : Fin N) (A : Matrix I J ℂ) :
    Projectors.Q g addr i (Matrix.reindex (Equiv.refl _) f A) =
      Matrix.reindex (Equiv.refl _) f (Projectors.Q g addr i A) := rfl

private theorem reindex_factor {I J K : Type} [Fintype J] [Fintype K] (f : J ≃ K)
    (A : Matrix I J ℂ) (B : Matrix K K ℂ) :
    Matrix.reindex (Equiv.refl _) f.symm (Matrix.reindex (Equiv.refl _) f A * B) =
      A * Matrix.reindex f.symm f.symm B := by
  rw [← Collision.CubeRoot.reindex_mul (Equiv.refl I) f.symm f.symm,
    show Matrix.reindex (Equiv.refl I) f.symm (Matrix.reindex (Equiv.refl I) f A) = A from
      reindex_roundtrip (Equiv.refl _) f A]

/-- The same record data numbered by finite ordinals. -/
def numbered (hi : ∑ j, mass (init j) ≤ 1) : RecordData L D init P μ T H :=
  let f := Fintype.equivFin (PhysicalCol N k t)
  let q := drawAt N
  { n := Fintype.card (Draw N)
    j := Fintype.card (PhysicalCol N k t)
    m := Fintype.card (PhysicalCol N k t)
    w := drawWeight μ
    hw := drawWeight_nonneg μ
    z := q
    law := drawWeight_mean μ
    U := fun a G => Matrix.reindex (Equiv.refl _) f (physicalColumns L D init P (q a).1 G)
    pure := fun a G => by
      rw [gram_reindex_columns]
      exact physicalColumns_purifies L D init P hi (q a).1 G
    Y := fun a i => Matrix.reindex (Equiv.refl _) f (target L D init P (q a) i)
    R := fun a i => Matrix.reindex f f (e.R (q a) i)
    wrong := fun a i l => wrong D P (q a) i l ∘ f.symm
    joint := fun a => (e.joint (q a)).reindex (Equiv.refl _) f f
    single := fun a => (e.single (q a)).reindex (Equiv.refl _) f f
    records := by
      have h := e.records
      rw [← drawWeight_mean] at h
      simp only [Collision.CubeRoot.reindex_mul, reindex_sub, hs_reindex]
      exact h
    tags := by
      have h := e.tags
      rw [← drawWeight_mean] at h
      simp only [Collision.CubeRoot.reindex_mul, reindex_p, hs_reindex]
      exact h }

set_option maxHeartbeats 1500000 in
theorem numbered_physical (hi : ∑ j, mass (init j) ≤ 1) (hphys : e.Physical) :
    (e.numbered hi).Physical := by
  let f := Fintype.equivFin (PhysicalCol N k t)
  let q := drawAt N
  dsimp only [RecordData.Physical, numbered]
  intro X' W hx hw
  let X₀ (z : Draw N) := Matrix.reindex (Equiv.refl (Row d k b)) f.symm (X' (q.symm z))
  let W₀ (z : Draw N) (j : Fin N) :=
    Matrix.reindex (Equiv.refl (Row d k b)) f.symm (W (q.symm z) j)
  have hx₀ (z : Draw N) : ∃ B, X₀ z = X L D init P z * B := by
    obtain ⟨a,rfl⟩ := q.surjective z
    obtain ⟨B,h⟩ := hx a
    refine ⟨Matrix.reindex f.symm f.symm B, ?_⟩
    unfold X₀
    rw [Equiv.symm_apply_apply, h]
    exact reindex_factor f (X L D init P (q a)) B
  have hw₀ (z : Draw N) (j : Fin N) : ∃ B, X₀ z + W₀ z j = Xnew L D init P z j * B := by
    obtain ⟨a,rfl⟩ := q.surjective z
    obtain ⟨B,h⟩ := hw a j
    refine ⟨Matrix.reindex f.symm f.symm B, ?_⟩
    unfold X₀ W₀
    rw [Equiv.symm_apply_apply]
    change Matrix.reindex (Equiv.refl _) f.symm (X' a + W a j) = _
    rw [h]
    exact reindex_factor f (Xnew L D init P (q a) j) B
  obtain ⟨C,h₁,h₂,h₃,h₄⟩ := hphys X₀ W₀ hx₀ hw₀
  have hx' (a) : X' a = Matrix.reindex (Equiv.refl _) f (X₀ (q a)) := by
    unfold X₀
    rw [Equiv.symm_apply_apply]
    exact ((Matrix.reindex (Equiv.refl _) f).apply_symm_apply _).symm
  have hw' (a j) : W a j = Matrix.reindex (Equiv.refl _) f (W₀ (q a) j) := by
    unfold W₀
    rw [Equiv.symm_apply_apply]
    exact ((Matrix.reindex (Equiv.refl _) f).apply_symm_apply _).symm
  rw [← drawWeight_mean] at h₁ h₂ h₃ h₄
  refine ⟨C,?_,?_,?_,?_⟩
  · simp only [hx', f, q, Collision.CubeRoot.reindex_mul, reindex_sub, hs_reindex]
    exact h₁
  · simp only [hw', f, q, Collision.CubeRoot.reindex_mul, hs_reindex]
    exact h₂
  · simp only [hw', f, q, Collision.CubeRoot.reindex_mul, reindex_q, hs_reindex]
    exact h₃
  · simp only [hw', f, q, Collision.CubeRoot.reindex_mul, reindex_p, hs_reindex]
    exact h₄

theorem toRecord (hi : ∑ j, mass (init j) ≤ 1) (hphys : e.Physical) :
    ∃ r : RecordData L D init P μ T H, r.Physical :=
  ⟨e.numbered hi, e.numbered_physical hi hphys⟩

end Early
end
end Collision.CubeRoot.Physical
