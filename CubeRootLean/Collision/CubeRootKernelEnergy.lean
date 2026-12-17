module

public import Collision.CubeRootKernelIsometry
public import Collision.CubeRootKernelShift
import Mathlib.Tactic

/-! # Transport of kernel energies

Each coefficient has a positive real label. Equality after every scalar
test permits regrouping even when eigenvalues coincide. On a spectral
block one can rescale or invert the labels with no change in energy.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
noncomputable section

variable {ι κ β I J : Type} [Fintype ι] [Fintype κ] [Fintype β] [Fintype I] [Fintype J]

def energy (x : ι → ℝ) (A : ι → Matrix I J ℂ) :=
  ∑ i, ∑ j, K (x i) (x j) * ((A i)ᴴ * A j).trace.re

theorem energy_expand {x : ι → ℝ} {g : ι → β → ℝ}
    (h : ∀ i j, pair (g i) (g j) = K (x i) (x j)) (A : ι → Matrix I J ℂ) :
    energy x A = hs (expand g A) := by simp only [hs_expand, energy, h]

theorem energy_slices {x : ι → ℝ} {g : ι → β → ℝ}
    (h : ∀ i j, pair (g i) (g j) = K (x i) (x j)) (A : ι → Matrix I J ℂ) :
    energy x A = ∑ b, hs (∑ i, g i b • A i) := by
  rw [energy_expand h]
  simp_rw [← expand_slice]
  unfold hs
  rw [Fintype.sum_prod_type]
  rfl

theorem energy_regroup {x : ι → ℝ} {y : κ → ℝ} {A : ι → Matrix I J ℂ}
    {B : κ → Matrix I J ℂ}
    (h : ∀ f : ℝ → ℝ, ∑ i, f (x i) • A i = ∑ k, f (y k) • B k) :
    energy x A = energy y B := by
  unfold energy
  calc
    _ = ∑ i, ∑ k, K (x i) (y k) * ((A i)ᴴ * B k).trace.re := by
      refine sum_congr rfl fun i _ => ?_
      have he := congrArg (fun Z => ((A i)ᴴ * Z).trace.re) (h (K (x i)))
      simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        Complex.re_sum, Complex.smul_re, smul_eq_mul] using he
    _ = _ := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have he := congrArg (fun Z => (Zᴴ * B k).trace.re) (h (fun t => K t (y k)))
      simpa only [conjTranspose_sum, conjTranspose_smul, star_trivial, Matrix.sum_mul,
        Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum,
        Complex.smul_re, smul_eq_mul] using he

variable [DecidableEq I] [DecidableEq J] {P : Matrix I I ℂ} {Q : Matrix J J ℂ}

theorem energy_blocks (E : Resolution P) (F : Resolution Q) (A : ι → Matrix I J ℂ)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i)
    (t : ℝ → ℝ → ℝ) (ht : ∀ a x, 0 < a → 0 < x → 0 < t a x)
    (htK : ∀ a x y, 0 < a → 0 < x → 0 < y → K (t a x) (t a y) = K x y) :
    energy x A =
      energy (fun z : ι × I × J => t (√(E.val z.2.1) / √(F.val z.2.2)) (x z.1))
        (fun z => E.proj z.2.1 * A z.1 * F.proj z.2.2) := by
  let y (z : ι × I × J) := t (√(E.val z.2.1) / √(F.val z.2.2)) (x z.1)
  have ha (i j) := div_pos (sqrt_pos.mpr (E.pos i)) (sqrt_pos.mpr (F.pos j))
  obtain ⟨g,_,_,hg,_⟩ := mixed_exists x hx
  obtain ⟨f,_,_,hf,_⟩ := mixed_exists y (fun z => ht _ _ (ha _ _) (hx z.1))
  rw [energy_expand hg, energy_expand hf]
  symm
  refine hs_expand_blocks E F A fun i j k l a b he hf' => ?_
  rw [hf,hg]
  simp only [y, he, hf', htK _ _ _ (ha l b) (hx i) (hx j)]

/-- After the two coefficient families have been shifted, their signed
difference can be tested against arbitrary functions of the new ratio. -/
theorem energy_move (E : Resolution P) (F : Resolution Q) (A B : ι → Matrix I J ℂ)
    {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (t : ℝ → ℝ → ℝ) (ht : ∀ a x, 0 < a → 0 < x → 0 < t a x)
    (htK : ∀ a x y, 0 < a → 0 < x → 0 < y → K (t a x) (t a y) = K x y)
    (u v : κ → ℝ) (C D : κ → Matrix I J ℂ)
    (hA : ∀ f : ℝ → ℝ, ∑ z : ι × I × J,
      f (t (√(E.val z.2.1) / √(F.val z.2.2)) (x z.1)) •
        (E.proj z.2.1 * A z.1 * F.proj z.2.2) = ∑ i, f (u i) • C i)
    (hB : ∀ f : ℝ → ℝ, ∑ z : ι × I × J,
      f (t (√(E.val z.2.1) / √(F.val z.2.2)) (y z.1)) •
        (E.proj z.2.1 * B z.1 * F.proj z.2.2) = ∑ i, f (v i) • D i) :
    energy (Sum.elim x y) (Sum.elim A (-B)) =
    energy (Sum.elim u v) (Sum.elim C (-D)) := by
  have hxy : ∀ i, 0 < Sum.elim x y i := by rintro (i|i); exact hx i; exact hy i
  rw [energy_blocks E F _ hxy t ht htK]
  apply energy_regroup
  intro f
  have h := congrArg₂ (fun X Y : Matrix I J ℂ => X - Y) (hA f) (hB f)
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul, smul_neg, sum_neg_distrib,
    ← sub_eq_add_neg] at h ⊢
  exact h

omit [DecidableEq I] [DecidableEq J] in
theorem energy_diff {x y : ι → ℝ} {g f : ι → β → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hg : ∀ i j, pair (g i) (g j) = K (x i) (x j))
    (hf : ∀ i j, pair (f i) (f j) = K (y i) (y j))
    (hgf : ∀ i j, pair (g i) (f j) = K (x i) (y j)) (A B : ι → Matrix I J ℂ) :
    energy (Sum.elim x y) (Sum.elim A (-B)) =
      ∑ b, hs ((∑ i, g i b • A i) - (∑ i, f i b • B i)) := by
  have h : ∀ i j, pair (Sum.elim g f i) (Sum.elim g f j) =
      K (Sum.elim x y i) (Sum.elim x y j) := by
    rintro (i|i) (j|j)
    · exact hg i j
    · exact hgf i j
    · have hcomm : pair (f i) (g j) = pair (g j) (f i) := by simp [pair, mul_comm]
      exact hcomm.trans ((hgf j i).trans (K_symm (hx j) (hy i)))
    · exact hf i j
  rw [energy_slices h]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    smul_neg, sum_neg_distrib, sub_eq_add_neg]

end
end Collision.CubeRoot.Kernel
