module

public import Collision.CubeRootSpectralData
import Mathlib.Tactic

/-! # The two spectral self terms of the kernel estimate

Homogeneity removes the common spectral value before summing the
corresponding resolution. Only different eigenvalues force a zero
product. No choice of basis inside repeated eigenspaces is required.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {S s : Matrix I I ℂ}

private theorem d_entry (P : Matrix I I ℂ) (F : Resolution S) (E : Resolution s)
    (a i b j : I) :
    H (ratio F E (a,i)) (ratio F E (b,j)) * dg P (op F E) (op F E) (a,i) (b,j) =
    H (√(F.val i)) (√(F.val j)) *
      (P * (F.proj i * (E.proj a * E.proj b) * F.proj j)).trace.re := by
  have he : dg P (op F E) (op F E) (a,i) (b,j) =
      (P * (F.proj i * (E.proj a * E.proj b) * F.proj j)).trace.re := by
    simp only [dg, op, conjTranspose_mul, E.herm, F.herm, Matrix.mul_assoc]
  rw [he]
  by_cases h : E.val a = E.val b
  · simp only [ratio, h, div_eq_inv_mul]
    rw [H_scale (inv_pos.mpr (sqrt_pos.mpr (E.pos b)))
      (sqrt_pos.mpr (F.pos i)) (sqrt_pos.mpr (F.pos j))]
  · simp [E.orth h]

/-- The `D` self contribution vanishes after summing the left resolution. -/
theorem weighted_H_dg (P : Matrix I I ℂ) (F : Resolution S) (E : Resolution s) :
    weighted H (ratio F E) (ratio F E) (dg P (op F E) (op F E)) = 0 := by
  simp only [weighted, Fintype.sum_prod_type, d_entry]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  simp_rw [sum_comm (f := fun b j => H (√(F.val i)) (√(F.val j)) *
    (P * (F.proj i * (E.proj _ * E.proj b) * F.proj j)).trace.re)]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp only [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.sum_mul, E.total, Matrix.mul_one]
  by_cases h : F.val i = F.val j
  · simp [h]
  · simp [F.orth h]

private def coeff (a b : ℝ) := K (√a)⁻¹ (√b)⁻¹ / (√a * √b)

private theorem coeff_entry {u a b : ℝ} (hu : 0 < u) (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    K (√u / √a) (√u / √b) * (√u / √a * (√u / √b) * r) =
      coeff a b * (u * r) := by
  rw [div_eq_mul_inv, div_eq_mul_inv,
    K_scale (sqrt_pos.mpr hu) (inv_pos.mpr (sqrt_pos.mpr ha))
      (inv_pos.mpr (sqrt_pos.mpr hb)), coeff]
  have he : √u * √u = u := Real.mul_self_sqrt hu.le
  rw [show √u * (√a)⁻¹ * (√u * (√b)⁻¹) = √u * √u * ((√a)⁻¹ * (√b)⁻¹) by ring, he]
  rw [div_eq_mul_inv, mul_inv]
  ring

private theorem l_entry (p : Matrix I I ℂ) (F : Resolution S) (E : Resolution s)
    (a i b j : I) :
    K (ratio F E (a,i)) (ratio F E (b,j)) *
      lg p (ratio F E) (ratio F E) (op F E) (op F E) (a,i) (b,j) =
    coeff (E.val a) (E.val b) *
      (p * E.proj a * ((F.val i • F.proj i) * F.proj j) * E.proj b).trace.re := by
  have he : (p * op F E (a,i) * (op F E (b,j))ᴴ).trace.re =
      (p * E.proj a * (F.proj i * F.proj j) * E.proj b).trace.re := by
    simp only [op, conjTranspose_mul, E.herm, F.herm, Matrix.mul_assoc]
  simp only [lg, he, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul]
  by_cases h : F.val i = F.val j
  · simp only [ratio, ← h]
    exact coeff_entry (F.pos i) (E.pos a) (E.pos b) _
  · simp [F.orth h]

private theorem coeff_cancel (p : Matrix I I ℂ) (E : Resolution s) (a b : I) :
    coeff (E.val a) (E.val b) * (p * E.proj a * s * E.proj b).trace.re =
      (p * E.proj a * E.proj b).trace.re := by
  rw [Matrix.mul_assoc _ s, E.eig, Matrix.mul_smul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul]
  by_cases h : E.val a = E.val b
  · rw [coeff, h, K_self, Real.mul_self_sqrt (E.pos b).le,
      one_div, inv_mul_cancel_left₀ (E.pos b).ne']
  · simp [Matrix.mul_assoc, E.orth h]

/-- The `L` self contribution is the original trace. After summing the
full resolution, the surviving factors are fixed by the pinching, so the
full state may be pinched under the trace. -/
theorem weighted_K_lg {B : Type} [DecidableEq B] (g : I → B)
    (P : Matrix I I ℂ) (F : Resolution S) (E : Resolution (pinch g S))
    (he : ∀ a, pinch g (E.proj a) = E.proj a) :
    weighted K (ratio F E) (ratio F E)
      (lg (pinch g P) (ratio F E) (ratio F E) (op F E) (op F E)) = P.trace.re := by
  let p := pinch g P
  have ht (a b : I) : (p * E.proj a * S * E.proj b).trace =
      (p * E.proj a * pinch g S * E.proj b).trace := by
    have hp : pinch g (p * E.proj a) = p * E.proj a := by
      rw [LocalFit.pinch_left g (LocalFit.fixed g P), he]
    rw [← pinch_trace g (p * E.proj a * S * E.proj b), LocalFit.pinch_right g (he b),
      LocalFit.pinch_left g hp]
  simp only [weighted, Fintype.sum_prod_type, l_entry]
  have hm : (∑ a, ∑ b, (p * E.proj a * E.proj b).trace.re) = P.trace.re := by
    simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
      E.total, Matrix.mul_one]
    exact congrArg Complex.re (pinch_trace g P)
  rw [← hm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.sum_mul, F.total, Matrix.mul_one, F.decomp]
  rw [ht, coeff_cancel]

end
end Collision.CubeRoot.Kernel
