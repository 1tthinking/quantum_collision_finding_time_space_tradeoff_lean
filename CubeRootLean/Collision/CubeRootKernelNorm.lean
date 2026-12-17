module

public import Collision.CubeRootSpectralData
public import Collision.CubeRootKernelStack
import Mathlib.Tactic

/-! # Matrix norms of the two spectral discrepancies

Real vectors realizing the common Gram kernel can be chosen in any
finite coordinate space. Expanding the two sums along those coordinates
converts the kernel estimates into Hilbert-Schmidt estimates.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix LocalFit
noncomputable section

variable {I J ι β : Type} [Fintype I] [Fintype J] [Fintype ι] [Fintype β]
    {P : Matrix I I ℂ} {x y : ι → ℝ} {g f : ι → β → ℝ}

/-- The mixed matrix contribution is a real trace pairing of the two
expanded families, after right multiplication by the state factor. -/
theorem weighted_dg (A B : ι → Matrix I I ℂ) (C : Matrix I J ℂ) (hc : C * Cᴴ = P)
    (hgf : ∀ i j, pair (g i) (f j) = K (x i) (y j)) :
    weighted K x y (dg P A B) = (expand f B * C * (expand g A * C)ᴴ).trace.re := by
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (expand f B) C,
    hc, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, expand_product]
  simp only [weighted, dg, hgf, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, Matrix.mul_assoc]

private theorem hs_diff {α : Type} [Fintype α] (U V : Matrix α J ℂ) :
    hs (U - V) = (U * Uᴴ).trace.re + (V * Vᴴ).trace.re - 2 * (V * Uᴴ).trace.re := by
  have he : (U * Vᴴ).trace.re = (V * Uᴴ).trace.re := by
    have h := congrArg Complex.re (Matrix.trace_conjTranspose (U * Vᴴ))
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_re] using h.symm
  simp only [hs_trace, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, he]
  ring

/-- The difference of the `D` expansions acts on any factor of `P`. -/
theorem difference_dg (A B : ι → Matrix I I ℂ) (C : Matrix I J ℂ) (hc : C * Cᴴ = P)
    (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j, pair (f i) (f j) = K (y i) (y j))
    (hgf : ∀ i j, pair (g i) (f j) = K (x i) (y j)) :
    difference K x y (dg P A A) (dg P B B) (dg P A B) =
      hs ((expand g A - expand f B) * C) := by
  rw [difference, weighted_dg A A C hc hg, weighted_dg B B C hc hf,
    weighted_dg A B C hc hgf, Matrix.sub_mul, hs_diff]

omit [Fintype ι] in
theorem lg_eq_dg (P : Matrix I I ℂ) (x y : ι → ℝ) (A B : ι → Matrix I I ℂ) :
    lg P x y A B = dg P (fun i => x i • (A i)ᴴ) (fun j => y j • (B j)ᴴ) := by
  funext i j
  simp only [lg, dg, conjTranspose_smul, star_trivial, conjTranspose_conjTranspose,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  ring

/-- The `L` expansions use the adjoints of the same matrix coefficients,
weighted by their positive spectral ratios. -/
theorem difference_lg (A B : ι → Matrix I I ℂ) (C : Matrix I J ℂ) (hc : C * Cᴴ = P)
    (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j, pair (f i) (f j) = K (y i) (y j))
    (hgf : ∀ i j, pair (g i) (f j) = K (x i) (y j)) :
    difference K x y (lg P x x A A) (lg P y y B B) (lg P x y A B) =
      hs ((expand g (fun i => x i • (A i)ᴴ) - expand f (fun i => y i • (B i)ᴴ)) * C) := by
  rw [lg_eq_dg, lg_eq_dg, lg_eq_dg]
  exact difference_dg _ _ C hc hg hf hgf

end
end Collision.CubeRoot.Kernel
