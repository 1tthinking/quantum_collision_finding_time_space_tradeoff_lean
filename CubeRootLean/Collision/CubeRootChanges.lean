module

public import Collision.Query
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! # Combining changes at the two addresses

These are the pointwise finite matrix estimates used after Lemmas `early` and
`late` in `Kewen/right.tex`. Fix a mask, visible data and label. The index
`i : I` ranges over hidden addresses and `k : K` over visible partners.
Rows carry the work space and tags, and columns carry histories.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix
open scoped BigOperators

variable {I K H J L : Type} [Fintype I] [Fintype K] [Fintype H] [Fintype J] [Fintype L]

/-- Squared Hilbert-Schmidt norm, with the weights already in the amplitudes. -/
noncomputable def hs (A : Matrix H J ℂ) : ℝ := ∑ h, mass (A h)

/-- The joint squared norm bound on the old-record multipliers at a fixed label. -/
def RightCap (R : I → Matrix J L ℂ) (u : ℝ) : Prop :=
  ∀ x : J → ℂ, ∑ i, mass (x ᵥ* R i) ≤ u * mass x

/-- The squared norm bound for each individual old-record multiplier. -/
def SingleCap (R : I → Matrix J L ℂ) (u' : ℝ) : Prop :=
  ∀ i (x : J → ℂ), mass (x ᵥ* R i) ≤ u' * mass x

/-- The joint squared norm bound on the partner changes on the work space. -/
def LeftCap (Z : K → Matrix H H ℂ) (v : ℝ) : Prop :=
  ∀ x : H → ℂ, ∑ k, mass (Z k *ᵥ x) ≤ v * mass x

variable {R : I → Matrix J L ℂ} {Z : K → Matrix H H ℂ} {u u' v : ℝ}

theorem hs_add_le (A B : Matrix H J ℂ) :
    hs (A + B) ≤ 2 * (hs A + hs B) := by
  simp only [hs, mass, Matrix.add_apply, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun h _ => sum_le_sum fun j _ => ?_
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A h j) (B h j)) 2,
    sq_nonneg (‖A h j‖ - ‖B h j‖)]

/-- Apply the joint bound to each row. This is the fixed-label form of (fresh). -/
theorem RightCap.hs_mul (hR : RightCap R u) (A : Matrix H J ℂ) :
    ∑ i, hs (A * R i) ≤ u * hs A := by
  unfold hs
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun h _ => hR (A h)

omit [Fintype I] in
theorem SingleCap.hs_mul (hR : SingleCap R u') (i : I) (A : Matrix H J ℂ) :
    hs (A * R i) ≤ u' * hs A := by
  unfold hs
  rw [mul_sum]
  exact sum_le_sum fun h _ => hR i (A h)

private theorem hs_columns (A : Matrix H J ℂ) :
    hs A = ∑ j, mass (fun h => A h j) := sum_comm

/-- The dual estimate applies the partner bound to each column. -/
theorem LeftCap.mul_hs (hZ : LeftCap Z v) (A : Matrix H J ℂ) :
    ∑ k, hs (Z k * A) ≤ v * hs A := by
  simp only [hs_columns]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun j _ => hZ (fun h => A h j)

/-- Charge the change of the common input only once for all visible partners. -/
theorem RightCap.input (hR : RightCap R u) (X X' : Matrix H J ℂ)
    (Y : I → Matrix H L ℂ) :
    ∑ i, hs (Y i - X' * R i) ≤
      2 * (∑ i, hs (Y i - X * R i)) + 2 * u * hs (X - X') := by
  have step (i : I) : hs (Y i - X' * R i) ≤
      2 * (hs (Y i - X * R i) + hs ((X - X') * R i)) := by
    have he : Y i - X' * R i = (Y i - X * R i) + (X - X') * R i := by
      rw [Matrix.sub_mul]
      abel
    rw [he]
    exact hs_add_le ..
  apply (sum_le_sum fun i _ => step i).trans
  rw [← mul_sum, sum_add_distrib, mul_add, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hR.hs_mul _) (by norm_num))

/-- Apply the old-record bound to both endpoints of each difference. -/
theorem RightCap.endpoint (hR : RightCap R u) (W : K → Matrix H J ℂ) :
    ∑ k, ∑ i, hs (W k * R i) ≤ u * ∑ k, hs (W k) := by
  rw [mul_sum]
  exact sum_le_sum fun k _ => hR.hs_mul (W k)

/-- At the retained address the projections select disjoint row sectors.
Their actions before and after the multiplication are denoted by `Q'` and `Q`. -/
theorem SingleCap.on_address (hR : SingleCap R u') (hu' : 0 ≤ u') (W : Matrix H J ℂ)
    (Q : I → Matrix H L ℂ → Matrix H L ℂ) (Q' : I → Matrix H J ℂ → Matrix H J ℂ)
    (hQ : ∀ A, ∑ i, hs (Q' i A) ≤ hs A)
    (hQR : ∀ i A, Q i (A * R i) = Q' i A * R i) :
    ∑ i, hs (Q i (W * R i)) ≤ u' * hs W := by
  simp_rw [hQR]
  apply (sum_le_sum fun i _ => hR.hs_mul i (Q' i W)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hQ W) hu'

/-- Away from the retained address, first replace `W k` by `Z k * X`.
Since partner changes preserve the tags, each old-record error can then
be summed over partners by the joint bound on the left. -/
theorem RightCap.off_address (hR : RightCap R u) (hZ : LeftCap Z v)
    (X : Matrix H J ℂ) (W : K → Matrix H J ℂ)
    (P : I → Matrix H L ℂ →ₗ[ℂ] Matrix H L ℂ)
    (hP : ∀ i A, hs (P i A) ≤ hs A)
    (hPZ : ∀ i k A, P i (Z k * A) = Z k * P i A) :
    ∑ k, ∑ i, hs (P i (W k * R i)) ≤
      2 * u * (∑ k, hs (W k - Z k * X)) + 2 * v * ∑ i, hs (P i (X * R i)) := by
  have step (k : K) (i : I) : hs (P i (W k * R i)) ≤
      2 * (hs ((W k - Z k * X) * R i) + hs (Z k * P i (X * R i))) := by
    have he : P i (W k * R i) =
        P i ((W k - Z k * X) * R i) + Z k * P i (X * R i) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (Z k), map_sub, hPZ, sub_add_cancel]
    rw [he]
    exact (hs_add_le ..).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hP _ _) le_rfl) (by norm_num))
  apply (sum_le_sum fun k _ => sum_le_sum fun i _ => step k i).trans
  have left : ∑ k, ∑ i, hs (Z k * P i (X * R i)) ≤ v * ∑ i, hs (P i (X * R i)) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun i _ => hZ.mul_hs _
  simp only [← mul_sum, sum_add_distrib]
  rw [mul_add, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hR.endpoint (fun k => W k - Z k * X))
    (by norm_num)) (mul_le_mul_of_nonneg_left left (by norm_num))

/-- The four error estimates at a fixed mask, visible table and label. -/
theorem change_bounds (X X' : Matrix H J ℂ) (Y : I → Matrix H L ℂ)
    (W : K → Matrix H J ℂ) (P : I → Matrix H L ℂ →ₗ[ℂ] Matrix H L ℂ)
    (Q : I → Matrix H L ℂ → Matrix H L ℂ) (Q' : I → Matrix H J ℂ → Matrix H J ℂ)
    (hR : RightCap R u) (hZ : LeftCap Z v) (hSingle : SingleCap R u') (hu' : 0 ≤ u')
    (hP : ∀ i A, hs (P i A) ≤ hs A)
    (hPZ : ∀ i k A, P i (Z k * A) = Z k * P i A)
    (hQ : ∀ A, ∑ i, hs (Q' i A) ≤ hs A)
    (hQR : ∀ i A, Q i (A * R i) = Q' i A * R i) :
    (∑ i, hs (Y i - X' * R i) ≤
      2 * (∑ i, hs (Y i - X * R i)) + 2 * u * hs (X - X')) ∧
    (∑ k, ∑ i, hs (W k * R i) ≤ u * ∑ k, hs (W k)) ∧
    (∑ k, ∑ i, hs (Q i (W k * R i)) ≤ u' * ∑ k, hs (W k)) ∧
    (∑ k, ∑ i, hs (P i (W k * R i)) ≤
      2 * u * (∑ k, hs (W k - Z k * X)) + 2 * v * ∑ i, hs (P i (X * R i))) := by
  refine ⟨hR.input X X' Y, hR.endpoint W, ?_, hR.off_address hZ X W P hP hPZ⟩
  rw [mul_sum]
  exact sum_le_sum fun k _ => hSingle.on_address hu' (W k) Q Q' hQ hQR

end Collision.CubeRoot
