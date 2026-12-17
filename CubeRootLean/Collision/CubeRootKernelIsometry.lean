module

public import Collision.CubeRootKernelNorm
import Mathlib.Tactic

/-! # Isometric spectral changes of the feature labels

Splitting a coefficient into spectral blocks preserves the energy
provided the feature Gram entries are unchanged on pairs of blocks
sharing the same eigenvalues. The feature spaces may be different.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
noncomputable section

variable {I J ι κ β γ : Type} [Fintype I] [Fintype J] [Fintype ι]
    [Fintype κ] [Fintype β] [Fintype γ]

theorem hs_expand (g : ι → β → ℝ) (A : ι → Matrix I J ℂ) :
    hs (expand g A) =
      ∑ i, ∑ j, pair (g i) (g j) * ((A i)ᴴ * A j).trace.re := by
  rw [hs_trace, Matrix.trace_mul_comm, expand_product]
  simp only [Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.smul_re,
    smul_eq_mul]

/-- A refinement of the coefficient family may arbitrarily change Gram
entries multiplying vanishing trace pairings. -/
theorem hs_expand_refine (A : ι → Matrix I J ℂ) (B : ι → κ → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × κ → γ → ℝ} (hB : ∀ i, ∑ k, B i k = A i)
    (h : ∀ i j k l, pair (f (i,k)) (f (j,l)) = pair (g i) (g j) ∨
      ((B i k)ᴴ * B j l).trace = 0) :
    hs (expand f (fun z => B z.1 z.2)) = hs (expand g A) := by
  simp only [hs_expand, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← hB i, ← hB j, conjTranspose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rcases h i j k l with hp|hz
  · rw [hp]
  · simp [hz]

variable {P : Matrix I I ℂ} {Q : Matrix J J ℂ}

private theorem left_zero [DecidableEq I] (E : Resolution P) (A B : Matrix I J ℂ)
    {k l : I} (h : E.val k ≠ E.val l) :
    ((E.proj k * A)ᴴ * (E.proj l * B)).trace = 0 := by
  rw [conjTranspose_mul, E.herm, Matrix.mul_assoc, ← Matrix.mul_assoc (E.proj k),
    E.orth h, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]

private theorem right_zero [DecidableEq J] (F : Resolution Q) (A B : Matrix I J ℂ)
    {k l : J} (h : F.val k ≠ F.val l) :
    ((A * F.proj k)ᴴ * (B * F.proj l)).trace = 0 := by
  rw [Matrix.trace_mul_comm, conjTranspose_mul, F.herm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (F.proj l), F.orth (Ne.symm h), Matrix.zero_mul, Matrix.mul_zero,
    Matrix.trace_zero]

theorem hs_expand_left [DecidableEq I] (E : Resolution P) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × I → γ → ℝ}
    (h : ∀ i j k l, E.val k = E.val l → pair (f (i,k)) (f (j,l)) = pair (g i) (g j)) :
    hs (expand f (fun z => E.proj z.2 * A z.1)) = hs (expand g A) := by
  apply hs_expand_refine A (fun i k => E.proj k * A i)
  · intro i
    rw [← Matrix.sum_mul, E.total, Matrix.one_mul]
  · intro i j k l
    by_cases he : E.val k = E.val l
    · exact Or.inl (h i j k l he)
    · exact Or.inr (left_zero E _ _ he)

theorem hs_expand_right [DecidableEq J] (F : Resolution Q) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × J → γ → ℝ}
    (h : ∀ i j k l, F.val k = F.val l → pair (f (i,k)) (f (j,l)) = pair (g i) (g j)) :
    hs (expand f (fun z => A z.1 * F.proj z.2)) = hs (expand g A) := by
  apply hs_expand_refine A (fun i k => A i * F.proj k)
  · intro i
    rw [← Matrix.mul_sum, F.total, Matrix.mul_one]
  · intro i j k l
    by_cases he : F.val k = F.val l
    · exact Or.inl (h i j k l he)
    · exact Or.inr (right_zero F _ _ he)

/-- Simultaneous refinement into output and input eigenspaces.
No orthogonality is assumed within a repeated eigenvalue. -/
theorem hs_expand_blocks [DecidableEq I] [DecidableEq J] (E : Resolution P)
    (F : Resolution Q) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × I × J → γ → ℝ}
    (h : ∀ i j k l a b, E.val k = E.val l → F.val a = F.val b →
      pair (f (i,k,a)) (f (j,l,b)) = pair (g i) (g j)) :
    hs (expand f (fun z => E.proj z.2.1 * A z.1 * F.proj z.2.2)) = hs (expand g A) := by
  apply hs_expand_refine A (fun i (p : I × J) => E.proj p.1 * A i * F.proj p.2)
  · intro i
    simp only [Fintype.sum_prod_type, ← Matrix.mul_sum, F.total, Matrix.mul_one,
      ← Matrix.sum_mul, E.total, Matrix.one_mul]
  · rintro i j ⟨k, a⟩ ⟨l, b⟩
    by_cases he : E.val k = E.val l
    · by_cases hf : F.val a = F.val b
      · exact Or.inl (h i j k l a b he hf)
      · exact Or.inr (right_zero F _ _ hf)
    · right
      simp only [Matrix.mul_assoc]
      exact left_zero E _ _ he

/-- Homogeneity and symmetry together imply inversion invariance. -/
theorem K_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    K x⁻¹ y⁻¹ = K x y := by
  have he : x*y*x⁻¹ = y := by field_simp
  have hf : x*y*y⁻¹ = x := by field_simp
  rw [← K_scale (mul_pos hx hy) (inv_pos.mpr hx) (inv_pos.mpr hy),
    he, hf, K_symm hy hx]

theorem K_div {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    K (a/x) (a/y) = K x y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, K_scale ha (inv_pos.mpr hx) (inv_pos.mpr hy),
    K_inv hx hy]

theorem hs_expand_left_scale [DecidableEq I] (E : Resolution P) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × I → γ → ℝ} {x : ι → ℝ}
    (s : ℝ → ℝ) (hs' : ∀ i, 0 < s (E.val i)) (hx : ∀ i, 0 < x i)
    (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j k l, pair (f (i,k)) (f (j,l)) =
      K (s (E.val k) * x i) (s (E.val l) * x j)) :
    hs (expand f (fun z => E.proj z.2 * A z.1)) = hs (expand g A) := by
  refine hs_expand_left E A fun i j k l he => ?_
  rw [hf, hg, he, K_scale (hs' l) (hx i) (hx j)]

theorem hs_expand_left_inv [DecidableEq I] (E : Resolution P) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × I → γ → ℝ} {x : ι → ℝ}
    (s : ℝ → ℝ) (hs' : ∀ i, 0 < s (E.val i)) (hx : ∀ i, 0 < x i)
    (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j k l, pair (f (i,k)) (f (j,l)) =
      K (s (E.val k) / x i) (s (E.val l) / x j)) :
    hs (expand f (fun z => E.proj z.2 * A z.1)) = hs (expand g A) := by
  refine hs_expand_left E A fun i j k l he => ?_
  rw [hf, hg, he, K_div (hs' l) (hx i) (hx j)]

theorem hs_expand_right_scale [DecidableEq J] (E : Resolution Q) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × J → γ → ℝ} {x : ι → ℝ}
    (s : ℝ → ℝ) (hs' : ∀ i, 0 < s (E.val i)) (hx : ∀ i, 0 < x i)
    (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j k l, pair (f (i,k)) (f (j,l)) =
      K (s (E.val k) * x i) (s (E.val l) * x j)) :
    hs (expand f (fun z => A z.1 * E.proj z.2)) = hs (expand g A) := by
  refine hs_expand_right E A fun i j k l he => ?_
  rw [hf, hg, he, K_scale (hs' l) (hx i) (hx j)]

theorem hs_expand_right_inv [DecidableEq J] (E : Resolution Q) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × J → γ → ℝ} {x : ι → ℝ}
    (s : ℝ → ℝ) (hs' : ∀ i, 0 < s (E.val i)) (hx : ∀ i, 0 < x i)
    (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j k l, pair (f (i,k)) (f (j,l)) =
      K (s (E.val k) / x i) (s (E.val l) / x j)) :
    hs (expand f (fun z => A z.1 * E.proj z.2)) = hs (expand g A) := by
  refine hs_expand_right E A fun i j k l he => ?_
  rw [hf, hg, he, K_div (hs' l) (hx i) (hx j)]

theorem hs_expand_blocks_scale [DecidableEq I] [DecidableEq J] (E : Resolution P)
    (F : Resolution Q) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × I × J → γ → ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j k l a b, pair (f (i,k,a)) (f (j,l,b)) =
      K (√(E.val k) / √(F.val a) * x i) (√(E.val l) / √(F.val b) * x j)) :
    hs (expand f (fun z => E.proj z.2.1 * A z.1 * F.proj z.2.2)) = hs (expand g A) := by
  refine hs_expand_blocks E F A fun i j k l a b he hf' => ?_
  rw [hf, hg, he, hf', K_scale (div_pos (sqrt_pos.mpr (E.pos l)) (sqrt_pos.mpr (F.pos b)))
    (hx i) (hx j)]

theorem hs_expand_blocks_inv [DecidableEq I] [DecidableEq J] (E : Resolution P)
    (F : Resolution Q) (A : ι → Matrix I J ℂ)
    {g : ι → β → ℝ} {f : ι × I × J → γ → ℝ} {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j k l a b, pair (f (i,k,a)) (f (j,l,b)) =
      K (√(E.val k) / √(F.val a) / x i) (√(E.val l) / √(F.val b) / x j)) :
    hs (expand f (fun z => E.proj z.2.1 * A z.1 * F.proj z.2.2)) = hs (expand g A) := by
  refine hs_expand_blocks E F A fun i j k l a b he hf' => ?_
  rw [hf, hg, he, hf', K_div (div_pos (sqrt_pos.mpr (E.pos l)) (sqrt_pos.mpr (F.pos b)))
    (hx i) (hx j)]

end
end Collision.CubeRoot.Kernel
