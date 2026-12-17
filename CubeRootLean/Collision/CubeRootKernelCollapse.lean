module

public import Collision.CubeRootKernelShift
import Mathlib.Tactic

/-! # Collapsing spectral blocks after the isometric relabeling

The four identities apply to one real feature coordinate at a time.
When a pair of adjacent spectral factors has different eigenvalues,
their product vanishes. Equal eigenvalues cancel a factor in the new
label, after which the corresponding resolutions sum to the identity.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {m R r M : Matrix I I ℂ}

/-- The term with the pinched change acting on the first expansion. -/
theorem collapse_DV (E : Resolution m) (F : Resolution R) (G : Resolution r)
    (V : Matrix I I ℂ) (f : ℝ → ℝ) :
    (∑ z : (I × I) × I × I,
      f (√(E.val z.2.1) / √(F.val z.2.2) * ratio F G z.1) •
        (E.proj z.2.1 * (V * op F G z.1 * CFC.sqrt R) * F.proj z.2.2)) =
    ∑ i : I × I, f (√(E.val i.1) / √(G.val i.2)) •
      (E.proj i.1 * V * G.proj i.2 * CFC.sqrt R) := by
  let perm : ((I × I) × I × I) ≃ ((I × I) × I × I) :=
    ⟨fun z => ((z.1.2, z.2.1), z.1.1, z.2.2), fun z => ((z.2.1, z.1.1), z.1.2, z.2.2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← perm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ⟨k,a⟩ _ => ?_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ b, ∑ l, f (√(E.val k) / √(G.val a)) •
          (E.proj k * (V * (G.proj a * F.proj b) * CFC.sqrt R) * F.proj l) := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun l _ => ?_
      simp only [perm, Equiv.coe_fn_mk, ratio, op]
      by_cases h : F.val b = F.val l
      · have h0 := (sqrt_pos.mpr (F.pos l)).ne'
        rw [h, div_mul_div_cancel₀ h0]
      · have hz : F.proj b * (CFC.sqrt R * F.proj l) = 0 := by
          rw [F.sqrt_eig, Matrix.mul_smul, F.orth h, smul_zero]
        simp only [Matrix.mul_assoc, hz, Matrix.mul_zero, smul_zero]
    _ = _ := by
      simp only [← Finset.smul_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, F.total,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]

/-- The term with the full change applied before the first expansion. -/
theorem collapse_DU (E : Resolution m) (F : Resolution R) (H : Resolution M)
    (U : Matrix I I ℂ) (f : ℝ → ℝ) :
    (∑ z : (I × I) × I × I,
      f (√(E.val z.2.1) / √(F.val z.2.2) * ratio H E z.1) •
        (E.proj z.2.1 * (op H E z.1 * U * CFC.sqrt R) * F.proj z.2.2)) =
    ∑ i : I × I, f (√(H.val i.1) / √(F.val i.2)) •
      (H.proj i.1 * U * F.proj i.2 * CFC.sqrt R) := by
  let perm : ((I × I) × I × I) ≃ ((I × I) × I × I) :=
    ⟨fun z => ((z.2.1, z.1.1), z.2.2, z.1.2), fun z => ((z.1.2, z.2.2), z.1.1, z.2.1),
      fun _ => rfl, fun _ => rfl⟩
  rw [← perm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ⟨b,l⟩ _ => ?_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, ∑ k, f (√(H.val b) / √(F.val l)) •
          (E.proj k * (E.proj a * H.proj b * U * CFC.sqrt R) * F.proj l) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
      simp only [perm, Equiv.coe_fn_mk, ratio, op]
      by_cases h : E.val k = E.val a
      · have h0 := (sqrt_pos.mpr (E.pos a)).ne'
        rw [h, mul_comm, div_mul_div_cancel₀ h0]
      · simp only [← Matrix.mul_assoc, E.orth h, Matrix.zero_mul, smul_zero]
    _ = _ := by
      simp only [← Finset.smul_sum, ← Matrix.sum_mul, E.total,
        Matrix.one_mul]
      simp only [Matrix.mul_assoc, F.sqrt_eig, F.sqrt_right]

/-- On the adjoint side the square root moves to the left, leaving
one reciprocal spectral ratio on each coefficient. -/
theorem collapse_LV (E : Resolution m) (G : Resolution r) (H : Resolution M)
    (V : Matrix I I ℂ) (f : ℝ → ℝ) :
    (∑ z : (I × I) × I × I,
      f (√(H.val z.2.1) / √(G.val z.2.2) / ratio H E z.1) •
        (H.proj z.2.1 * ((ratio H E z.1 • (op H E z.1)ᴴ) * V * CFC.sqrt r) *
          G.proj z.2.2)) =
    ∑ i : I × I, (f (√(E.val i.1) / √(G.val i.2)) / (√(E.val i.1) / √(G.val i.2))) •
      (CFC.sqrt M * (E.proj i.1 * V * G.proj i.2)) := by
  let perm : ((I × I) × I × I) ≃ ((I × I) × I × I) :=
    ⟨fun z => ((z.1.1, z.2.1), z.2.2, z.1.2), fun z => ((z.1.1, z.2.2), z.1.2, z.2.1),
      fun _ => rfl, fun _ => rfl⟩
  rw [← perm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ⟨a,l⟩ _ => ?_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ b, ∑ k, (f (√(E.val a) / √(G.val l)) / (√(E.val a) / √(G.val l))) •
          (H.proj k * (CFC.sqrt M * H.proj b) * (E.proj a * V * G.proj l)) := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
      simp only [perm, Equiv.coe_fn_mk, ratio, op, conjTranspose_mul, H.herm, E.herm,
        H.sqrt_eig, Matrix.mul_assoc, G.sqrt_eig, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul]
      by_cases h : H.val k = H.val b
      · rw [h, div_div_div_cancel_left₀ _ _ (sqrt_pos.mpr (H.pos b)).ne']
        congr 1
        simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
        ring
      · simp only [← Matrix.mul_assoc, H.orth h, Matrix.zero_mul, smul_zero]
    _ = _ := by
      simp only [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, H.total,
        Matrix.one_mul, Matrix.mul_one]

/-- The full change on the adjoint side gives the same output as the
full change on the first side. -/
theorem collapse_LU (F : Resolution R) (G : Resolution r) (H : Resolution M)
    (U : Matrix I I ℂ) (f : ℝ → ℝ) :
    (∑ z : (I × I) × I × I,
      f (√(H.val z.2.1) / √(G.val z.2.2) / ratio F G z.1) •
        (H.proj z.2.1 * (U * (ratio F G z.1 • (op F G z.1)ᴴ) * CFC.sqrt r) *
          G.proj z.2.2)) =
    ∑ i : I × I, f (√(H.val i.1) / √(F.val i.2)) •
      (H.proj i.1 * U * F.proj i.2 * CFC.sqrt R) := by
  let perm : ((I × I) × I × I) ≃ ((I × I) × I × I) :=
    ⟨fun z => ((z.2.1, z.1.2), z.1.1, z.2.2), fun z => ((z.2.1, z.1.2), z.1.1, z.2.2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← perm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ⟨k,b⟩ _ => ?_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a, ∑ l, f (√(H.val k) / √(F.val b)) •
          (H.proj k * U * (F.proj b * CFC.sqrt R) * G.proj a * G.proj l) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
      simp only [perm, Equiv.coe_fn_mk, ratio, op, conjTranspose_mul, F.herm, G.herm,
        F.sqrt_right, Matrix.mul_assoc, G.sqrt_eig, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul]
      by_cases h : G.val a = G.val l
      · have h0 := (sqrt_pos.mpr (G.pos l)).ne'
        rw [h, div_div_div_cancel_right₀ h0, div_mul_cancel₀ _ h0]
      · simp only [G.orth h, Matrix.mul_zero, smul_zero]
    _ = _ := by
      simp only [← Finset.smul_sum, ← Matrix.mul_sum, G.total, Matrix.mul_one, Matrix.mul_assoc]

end
end Collision.CubeRoot.Kernel
