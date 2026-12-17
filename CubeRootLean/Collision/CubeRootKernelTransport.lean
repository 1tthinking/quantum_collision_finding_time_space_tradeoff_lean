module

public import Collision.CubeRootKernelComparison
public import Collision.CubeRootKernelMass
public import Collision.CubeRootKernelCollapse
import Mathlib.Tactic

/-! # The simultaneous spectral comparison

Each side of the comparison uses a different pair of outer resolutions.
After an isometric change of labels both sides contain the very same
full-state change. Subtraction then eliminates it.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B β : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {R A M m r : Matrix I I ℂ}

def leftTerm (M : Matrix I I ℂ) (E : Resolution m) (G : Resolution r) (V : Matrix I I ℂ)
    (i : I × I) := (blockRatio E G i)⁻¹ • (CFC.sqrt M * blockOp E G V i)

theorem transport_D (E : Resolution m) (F : Resolution R) (G : Resolution r)
    (H : Resolution M) (U V : Matrix I I ℂ) :
    energy (Sum.elim (ratio F G) (ratio H E))
        (Sum.elim (fun i => V * op F G i * CFC.sqrt R)
          (-(fun i => op H E i * U * CFC.sqrt R))) =
    energy (Sum.elim (blockRatio E G) (blockRatio H F))
        (Sum.elim (fun i => blockOp E G V i * CFC.sqrt R)
          (-(fun i => blockOp H F U i * CFC.sqrt R))) := by
  exact energy_move E F _ _ (ratio_pos F G) (ratio_pos H E)
    (· * ·) (fun _ _ => mul_pos) (fun _ _ _ => K_scale)
    _ _ _ _ (collapse_DV E F G V) (collapse_DU E F H U)

theorem transport_L (E : Resolution m) (F : Resolution R) (G : Resolution r)
    (H : Resolution M) (U V : Matrix I I ℂ) :
    energy (Sum.elim (ratio H E) (ratio F G))
        (Sum.elim (fun i => (ratio H E i • (op H E i)ᴴ) * V * CFC.sqrt r)
          (-(fun i => U * (ratio F G i • (op F G i)ᴴ) * CFC.sqrt r))) =
    energy (Sum.elim (blockRatio E G) (blockRatio H F))
        (Sum.elim (leftTerm M E G V) (-(fun i => blockOp H F U i * CFC.sqrt R))) := by
  refine energy_move H G _ _ (ratio_pos H E) (ratio_pos F G)
    (· / ·) (fun _ _ => div_pos) (fun _ _ _ => K_div)
    _ _ _ _ ?_ (collapse_LU F G H U)
  intro f
  rw [collapse_LV E G H V f]
  simp only [leftTerm, blockRatio, blockOp, smul_smul, div_eq_mul_inv]

variable (s : I → B) (hR : R.PosDef) (hA : A.PosDef)

/-- The two comparisons of (2), independent of the feature representation. -/
theorem transport_energy :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let F := spectral hR
    let G := sectorResolution s hR
    let H := spectral (coinMiddle_pd hR hA)
    let U := rootChange R A
    let V := rootChange (pinch s R) (pinch s A)
    let x := Sum.elim (blockRatio E G) (blockRatio H F)
    let Y := fun i => blockOp H F U i * CFC.sqrt R
    energy x (Sum.elim (fun i => blockOp E G V i * CFC.sqrt R) (-Y)) +
    energy x (Sum.elim (leftTerm (coinMiddle R A) E G V) (-Y)) ≤
      36 * coinLoss s R A := by
  intro E F G H U V x Y
  unfold x Y
  rw [← transport_D E F G H U V, ← transport_L E F G H U V]
  exact comparison_energy s hR hA

variable [Fintype β]

omit [DecidableEq I] in
theorem hs_slices (X : Matrix (β × I) I ℂ) :
    hs X = ∑ b, hs (X.submatrix (fun i => (b,i)) id) := by
  unfold hs
  rw [Fintype.sum_prod_type]
  rfl

omit [DecidableEq I] [Fintype β] in
theorem sliced_mul {ι : Type} [Fintype ι] (g : ι → β → ℝ)
    (D : ι → Matrix I I ℂ) (C : Matrix I I ℂ) (b : β) :
    (expand g D * C).submatrix (fun i => (b,i)) id =
      ∑ i, g i b • (D i * C) := by
  change (expand g D).submatrix (fun i => (b,i)) id * C = _
  rw [expand_slice, Matrix.sum_mul]
  simp only [Matrix.smul_mul]

/-- Equation (2) of SimplerProof.md for any common Gram realization.
There is no assumption on the dimension or the eigenvalue gaps. -/
theorem transport_bound (v u : I × I → β → ℝ)
    (hv : ∀ i j, pair (v i) (v j) =
      K (blockRatio (sectorResolution s (coinMiddle_pd hR hA)) (sectorResolution s hR) i)
        (blockRatio (sectorResolution s (coinMiddle_pd hR hA)) (sectorResolution s hR) j))
    (hu : ∀ i j, pair (u i) (u j) =
      K (blockRatio (spectral (coinMiddle_pd hR hA)) (spectral hR) i)
        (blockRatio (spectral (coinMiddle_pd hR hA)) (spectral hR) j))
    (hvu : ∀ i j, pair (v i) (u j) =
      K (blockRatio (sectorResolution s (coinMiddle_pd hR hA)) (sectorResolution s hR) i)
        (blockRatio (spectral (coinMiddle_pd hR hA)) (spectral hR) j)) :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let F := spectral hR
    let G := sectorResolution s hR
    let H := spectral (coinMiddle_pd hR hA)
    let V := rootChange (pinch s R) (pinch s A)
    let U := rootChange R A
    let C := CFC.sqrt R
    let Z := expand u (blockOp H F U) * C
    hs (expand v (blockOp E G V) * C - Z) +
      hs (expand (divided (blockRatio E G) v)
        (fun i => CFC.sqrt (coinMiddle R A) * blockOp E G V i) - Z) ≤ 36 * coinLoss s R A := by
  intro E F G H V U C Z
  have h := transport_energy s hR hA
  dsimp only at h
  rw [energy_diff (blockRatio_pos E G) (blockRatio_pos H F) hv hu hvu,
    energy_diff (blockRatio_pos E G) (blockRatio_pos H F) hv hu hvu] at h
  rw [hs_slices, hs_slices (expand _ _ - Z)]
  simpa only [submatrix_sub, Pi.sub_apply, Z, C, V, U, E, F, G, H, sliced_mul,
    expand_slice, leftTerm, smul_smul, divided, div_eq_mul_inv] using h

end
end Collision.CubeRoot.Kernel
