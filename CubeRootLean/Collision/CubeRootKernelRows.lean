module

public import Collision.CubeRootKernelStack
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-! # Splitting a common feature expansion into partner rows

Each coefficient occupies a single row block, while all blocks use the
same feature space. The three costs for the common correction therefore
split as sums of the individual partner costs.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset
noncomputable section

variable {κ ι β I J : Type} [DecidableEq κ] (V : κ → ι → Matrix I I ℂ)

/-- Place a coefficient in its own partner block of a vertical stack. -/
def embedRows (p : κ × ι) : Matrix (κ × I) I ℂ :=
  Matrix.of fun q j => if q.1 = p.1 then V q.1 p.2 q.2 j else 0

/-- The block diagonal matrix with the partner index first. -/
def rowBlocks (M : κ → Matrix I I ℂ) : Matrix (κ × I) (κ × I) ℂ :=
  (Matrix.blockDiagonal M).submatrix Prod.swap Prod.swap

theorem rowBlocks_hermitian (M : κ → Matrix I I ℂ) (hm : ∀ k, (M k)ᴴ = M k) :
    (rowBlocks M)ᴴ = rowBlocks M := by
  simp only [rowBlocks, Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose, hm]

variable [Fintype κ] [Fintype I]

theorem rowBlocks_mul_embedRows (M : κ → Matrix I I ℂ) (p : κ × ι) :
    rowBlocks M * embedRows V p = embedRows (fun k i => M k * V k i) p := by
  ext ⟨k,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · by_cases h : k = p.1 <;> simp [rowBlocks, embedRows, h, Matrix.mul_apply]
  · intro k' _ h
    simp [rowBlocks, Matrix.blockDiagonal_apply', Ne.symm h]
  · simp

variable [Fintype ι]

omit [Fintype I] in
theorem sum_embedRows (a : κ × ι → ℝ) :
    (∑ p, a p • embedRows V p) = Resolvent.stack (fun k => ∑ i, a (k,i) • V k i) := by
  ext ⟨k,i⟩ j
  rw [Fintype.sum_prod_type, Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [embedRows, Resolvent.stack, Matrix.sum_apply]
  · intro k' _ h
    simp [embedRows, Matrix.sum_apply, Ne.symm h]
  · simp

theorem embedRows_recovery [Fintype J] (a : κ × ι → ℝ) (U : κ → Matrix I I ℂ)
    (C : Matrix I J ℂ) :
    hs ((∑ p, a p • embedRows V p) * C - Resolvent.stack U * C) =
      ∑ k, hs ((∑ i, a (k,i) • V k i) * C - U k * C) := by
  rw [sum_embedRows, hs, Fintype.sum_prod_type]
  rfl

variable (F : κ × ι → β → ℝ)

omit [Fintype I] in
theorem expand_embedRows (b : β) (k : κ) (i j : I) :
    expand F (embedRows V) (b,k,i) j = expand (fun r => F (k,r)) (V k) (b,i) j := by
  unfold expand
  rw [Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [embedRows]
  · intro k' _ h
    simp [embedRows, Ne.symm h]
  · simp

variable [Fintype β]

theorem embedRows_hs [Fintype J] (C : Matrix I J ℂ) :
    hs (expand F (embedRows V) * C) =
      ∑ k, hs (expand (fun i => F (k,i)) (V k) * C) := by
  simp only [hs, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  congr 1
  funext j
  simp only [Matrix.mul_apply, expand_embedRows]

theorem embedRows_error (x : κ × ι → ℝ) (M : κ → Matrix I I ℂ) (C : Matrix I I ℂ) :
    hs (expand F (embedRows V) * C -
      expand (divided x F) (fun p => rowBlocks M * embedRows V p)) =
      ∑ k, hs (expand (fun i => F (k,i)) (V k) * C -
        expand (divided (fun i => x (k,i)) (fun i => F (k,i))) (fun i => M k * V k i)) := by
  simp only [rowBlocks_mul_embedRows, hs, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  congr 1
  funext j
  simp only [Matrix.sub_apply, Matrix.mul_apply, expand_embedRows]
  rfl

end
end Collision.CubeRoot.Kernel
