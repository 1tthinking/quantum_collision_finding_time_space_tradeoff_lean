module

public import Collision.CubeRootSylvester
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! # Changing the finite index types of a matrix estimate

Rows, input columns, output columns and address families can be numbered
independently. All sums and operator bounds below are unchanged, including
when a finite type is empty.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix
open scoped BigOperators
noncomputable section

variable {I I' J J' K K' : Type}

theorem reindex_mul [Fintype J] [Fintype J'] (e : I ≃ I') (f : J ≃ J') (g : K ≃ K')
    (X : Matrix I J ℂ) (Y : Matrix J K ℂ) :
    Matrix.reindex e f X * Matrix.reindex f g Y = Matrix.reindex e g (X * Y) :=
  Matrix.submatrix_mul_equiv X Y e.symm f.symm g.symm

theorem reindex_sub (e : I ≃ I') (f : J ≃ J') (X Y : Matrix I J ℂ) :
    Matrix.reindex e f X - Matrix.reindex e f Y = Matrix.reindex e f (X - Y) := rfl

theorem reindex_smul (e : I ≃ I') (f : J ≃ J') (r : ℝ) (X : Matrix I J ℂ) :
    r • Matrix.reindex e f X = Matrix.reindex e f (r • X) := rfl

theorem reindex_conjTranspose (e : I ≃ I') (f : J ≃ J') (X : Matrix I J ℂ) :
    (Matrix.reindex e f X)ᴴ = Matrix.reindex f e Xᴴ := rfl

@[simp] theorem reindex_roundtrip (e : I ≃ I') (f : J ≃ J') (X : Matrix I J ℂ) :
    Matrix.reindex e.symm f.symm (Matrix.reindex e f X) = X :=
  (Matrix.reindex e f).symm_apply_apply X

theorem LocalFit.gram_reindex [Fintype J] [Fintype J'] (e : I ≃ I') (f : J ≃ J')
    (X : Matrix I J ℂ) :
    LocalFit.gram (Matrix.reindex e f X) = Matrix.reindex e e (LocalFit.gram X) :=
  reindex_mul e f e X Xᴴ

theorem LocalFit.gram_reindex_columns [Fintype J] [Fintype J'] (f : J ≃ J') (X : Matrix I J ℂ) :
    LocalFit.gram (Matrix.reindex (Equiv.refl I) f X) = LocalFit.gram X :=
  LocalFit.gram_reindex (Equiv.refl I) f X

variable [Fintype J] [Fintype J'] [Fintype K] [Fintype K']

theorem mass_reindex (f : J ≃ J') (x : J' → ℂ) : mass (x ∘ f) = mass x :=
  f.sum_comp (fun j => ‖x j‖ ^ 2)

theorem hs_reindex (f : J ≃ J') (g : K ≃ K') (X : Matrix J K ℂ) :
    hs (Matrix.reindex f g X) = hs X := by
  change (∑ j, mass (X (f.symm j) ∘ g.symm)) = ∑ j, mass (X j)
  simp only [mass_reindex]
  exact f.symm.sum_comp (fun j => mass (X j))

omit [Fintype K] [Fintype K'] in
theorem vecMul_reindex (f : J ≃ J') (g : K ≃ K') (x : J' → ℂ) (X : Matrix J K ℂ) :
    x ᵥ* Matrix.reindex f g X = ((x ∘ f) ᵥ* X) ∘ g.symm := by
  funext k
  change (∑ j, x j * X (f.symm j) (g.symm k)) = ∑ j, x (f j) * X j (g.symm k)
  simpa only [Equiv.symm_apply_apply] using
    (f.sum_comp (fun j => x j * X (f.symm j) (g.symm k))).symm

omit [Fintype J] [Fintype J'] in
theorem mulVec_reindex (f : J ≃ J') (g : K ≃ K') (X : Matrix J K ℂ) (x : K' → ℂ) :
    Matrix.reindex f g X *ᵥ x = (X *ᵥ (x ∘ g)) ∘ f.symm :=
  Matrix.submatrix_mulVec_equiv X x f.symm g.symm

variable {R : I → Matrix J K ℂ} {Z : I → Matrix J J ℂ} {u : ℝ}

/-- Reindex the address and both column types of an individual cap. -/
theorem SingleCap.reindex (h : SingleCap R u) (e : I ≃ I') (f : J ≃ J') (g : K ≃ K') :
    SingleCap (fun i => Matrix.reindex f g (R (e.symm i))) u := by
  intro i x
  rw [vecMul_reindex, mass_reindex]
  simpa only [mass_reindex] using h (e.symm i) (x ∘ f)

theorem singleCap_reindex_iff (e : I ≃ I') (f : J ≃ J') (g : K ≃ K') :
    SingleCap (fun i => Matrix.reindex f g (R (e.symm i))) u ↔ SingleCap R u := by
  refine ⟨fun h => ?_, fun h => h.reindex e f g⟩
  simpa only [Equiv.symm_symm, Equiv.symm_apply_apply, reindex_roundtrip] using
    h.reindex e.symm f.symm g.symm

variable [Fintype I] [Fintype I']

/-- Renumbering all three index types preserves the joint right cap. -/
theorem RightCap.reindex (h : RightCap R u) (e : I ≃ I') (f : J ≃ J') (g : K ≃ K') :
    RightCap (fun i => Matrix.reindex f g (R (e.symm i))) u := by
  intro x
  simp only [vecMul_reindex, mass_reindex]
  refine le_trans (le_of_eq (e.symm.sum_comp (fun i => mass ((x ∘ f) ᵥ* R i)))) ?_
  simpa only [mass_reindex] using h (x ∘ f)

theorem rightCap_reindex_iff (e : I ≃ I') (f : J ≃ J') (g : K ≃ K') :
    RightCap (fun i => Matrix.reindex f g (R (e.symm i))) u ↔ RightCap R u := by
  refine ⟨fun h => ?_, fun h => h.reindex e f g⟩
  simpa only [Equiv.symm_symm, Equiv.symm_apply_apply, reindex_roundtrip] using
    h.reindex e.symm f.symm g.symm

/-- A partner map is reindexed on both sides by the work-row equivalence. -/
theorem LeftCap.reindex (h : LeftCap Z u) (e : I ≃ I') (f : J ≃ J') :
    LeftCap (fun i => Matrix.reindex f f (Z (e.symm i))) u := by
  intro x
  simp only [mulVec_reindex, mass_reindex]
  refine le_trans (le_of_eq (e.symm.sum_comp (fun i => mass (Z i *ᵥ (x ∘ f))))) ?_
  simpa only [mass_reindex] using h (x ∘ f)

theorem leftCap_reindex_iff (e : I ≃ I') (f : J ≃ J') :
    LeftCap (fun i => Matrix.reindex f f (Z (e.symm i))) u ↔ LeftCap Z u := by
  refine ⟨fun h => ?_, fun h => h.reindex e f⟩
  simpa only [Equiv.symm_symm, Equiv.symm_apply_apply, reindex_roundtrip] using
    h.reindex e.symm f.symm

end
end Collision.CubeRoot
