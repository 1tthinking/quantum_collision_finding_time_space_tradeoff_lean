module

public import Collision.SharpHiddenGrowth
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic

@[expose] public section
namespace Collision.HiddenLift
open Finset Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Matrix

noncomputable section


variable {I Y : Type} [Fintype I] [Fintype Y] [Nonempty Y]

private def combine {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : I → E) : (I → ℂ) →ₗ[ℂ] E where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp [add_smul, sum_add_distrib]
  map_smul' c d := by simp [smul_sum, smul_smul]

omit [Nonempty Y] in
/-- A finite family with smaller Gram matrix is the contractive image of
the original family, even when the original vectors are dependent. -/
theorem contractGram {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    (v : I → E) (w : I → F) (h : gram ℂ w ≤ gram ℂ v) :
    ∃ L : E →L[ℂ] F, ‖L‖ ≤ 1 ∧ ∀ i, L (v i) = w i := by
  classical
  let A := combine v
  let B := combine w
  have less (c : I → ℂ) : ‖B c‖ ≤ ‖A c‖ := by
    have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg c
    rw [sub_mulVec, dotProduct_sub, star_dotProduct_gram_mulVec, star_dotProduct_gram_mulVec] at hp
    change 0 ≤ inner ℂ (A c) (A c) - inner ℂ (B c) (B c) at hp
    have he := (Complex.nonneg_iff.mp hp).1
    rw [Complex.sub_re] at he
    change 0 ≤ RCLike.re (inner ℂ (A c) (A c)) - RCLike.re (inner ℂ (B c) (B c)) at he
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at he
    exact le_of_sq_le_sq (sub_nonneg.mp he) (norm_nonneg _)
  have hs : A.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective hs
  have hsc (x : A.range) : A (S x) = (x:E) :=
    congrArg Subtype.val (LinearMap.congr_fun hS x)
  let L := (B.comp S).toContinuousLinearMap.comp A.range.orthogonalProjectionOnto
  refine ⟨L, L.opNorm_le_bound zero_le_one ?_, ?_⟩
  · intro x
    rw [one_mul]
    apply (less (S (A.range.orthogonalProjectionOnto x))).trans
    rw [hsc]
    exact A.range.norm_orthogonalProjectionOnto_apply_le x
  · have hBA (c : I → ℂ) : L (A c) = B c := by
      change B (S (A.range.orthogonalProjectionOnto (A.rangeRestrict c : E))) = _
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      have he := less (S (A.rangeRestrict c) - c)
      rw [map_sub A, hsc, show (A.rangeRestrict c : E) = A c from rfl, sub_self, norm_zero,
        norm_le_zero_iff, map_sub, sub_eq_zero] at he
      exact he
    intro i
    simpa [A, B, combine, Pi.single_apply] using hBA (Pi.single i 1)

omit [Fintype I] in
private theorem reciprocalPsD (M : Matrix I I ℂ) (hm : M.PosSemidef)
    (lt : ∀ i j, ‖M i j‖ < 1) :
    (Matrix.of fun i j => (1 - M i j)⁻¹).PosSemidef := by
  let a (n : ℕ) := Matrix.of fun i j => M i j ^ n
  have hs : HasSum a (Matrix.of fun i j => (1 - M i j)⁻¹) := by
    apply Pi.hasSum.mpr
    intro i
    apply Pi.hasSum.mpr
    intro j
    exact hasSum_geometric_of_norm_lt_one (lt i j)
  apply PosSemidef.of_hasSum hs
  intro n
  induction n with
  | zero =>
    have he : a 0 = Matrix.gram ℂ (fun _ : I => (1:ℂ)) := by
      ext i j
      simp [a]
    rw [he]
    exact Matrix.posSemidef_gram ..
  | succ n ih =>
    have he : a (n+1) = a n ⊙ M := by ext i j; simp [a, pow_succ]
    rw [he]
    exact ih.hadamard hm

omit [Nonempty Y] in
/-- A finite family of geometric kernels. There is no completion or
infinite collection of coefficient indices in this representation. -/
theorem kernelVectors (v : I → EuclideanSpace ℂ Y) (hv : ∀ i, ‖v i‖ < 1) :
    ∃ k : I → EuclideanSpace ℂ I, ∀ i j,
      inner ℂ (k i) (k j) = (1 - inner ℂ (v i) (v j))⁻¹ := by
  classical
  have hp := reciprocalPsD _ (Matrix.posSemidef_gram ℂ v)
    (fun i j => (norm_inner_le_norm _ _).trans_lt
      (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hv j).le) (hv i)))
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  refine ⟨fun i => WithLp.toLp 2 fun j => B j i, ?_⟩
  intro i j
  have he := congrArg (fun M : Matrix I I ℂ => M i j) hB
  simpa only [PiLp.inner_apply, PiLp.toLp_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Matrix.conjTranspose_apply, of_apply, RCLike.inner_apply, gram_apply, Complex.star_def, mul_comm] using he.symm

abbrev Feature (I : Type) := EuclideanSpace ℂ I
abbrev Row (Y I : Type) := PiLp 2 (fun _ : Y => Feature I)

/-- Only the prescribed evaluation points are needed. Their Gram kernel is
the reciprocal of one minus the Gram matrix of the centered weights. -/
structure Frame (r : I → Y → ℝ) (ρ : ℝ) where
  k : I → Feature I
  k_bound : ∀ i, ‖k i‖ ^ 2 ≤ (1 - ρ^2)⁻¹
  initial : Feature I
  initial_le : ‖initial‖ ≤ 1
  initial_read : ∀ i, inner ℂ (k i) initial = 1
  pick : Row Y I →L[ℂ] Feature I
  pick_le : ‖pick‖ ≤ 1
  pick_read : ∀ i f, inner ℂ (k i) (pick f) =
    ∑ y, (((r i y / Real.sqrt (Fintype.card Y : ℝ)) : ℝ) : ℂ) * inner ℂ (k i) (f y)

omit [Nonempty Y] in
private theorem gram_decompose (v : I → EuclideanSpace ℂ Y) (hv : ∀ i, ‖v i‖ < 1)
    (k : I → Feature I) (h : ∀ i j, inner ℂ (k i) (k j) = (1 - inner ℂ (v i) (v j))⁻¹) :
    gram ℂ k = gram ℂ (fun _ : I => (1:ℂ)) +
      gram ℂ (fun i => (WithLp.toLp 2 fun y => v i y • k i : Row Y I)) := by
  ext i j
  rw [Matrix.add_apply, gram_apply, gram_apply, gram_apply, h]
  conv_rhs => rhs; rw [PiLp.inner_apply]
  simp only [inner_smul_left, inner_smul_right, ← mul_assoc,
    ← Finset.sum_mul, h]
  have eq : (∑ y, v j y * conj (v i y)) = inner ℂ (v i) (v j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [eq]
  have hn : 1 - inner ℂ (v i) (v j) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro ee
    have hl := (norm_inner_le_norm (𝕜 := ℂ) (v i) (v j)).trans_lt
      (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hv j).le) (hv i))
    simp [← ee] at hl
  rw [show inner ℂ (1:ℂ) 1 = 1 by simp]
  field_simp
  ring

/-- Construction of the finite evaluation and row operators. -/
theorem frameExists (r : I → Y → ℝ) {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1)
    (hr : ∀ i, ∑ y, r i y ^ 2 ≤ (Fintype.card Y : ℝ) * ρ^2) :
    Nonempty (Frame r ρ) := by
  classical
  let n : ℝ := Fintype.card Y
  let v (i : I) : EuclideanSpace ℂ Y := WithLp.toLp 2 fun y => ((r i y / √n : ℝ) : ℂ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hv (i : I) : ‖v i‖^2 ≤ ρ^2 := by
    simp only [v, PiLp.norm_sq_eq_of_L2, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, div_pow, Real.sq_sqrt hn.le, ← Finset.sum_div]
    exact (div_le_iff₀ hn).mpr ((hr i).trans_eq (mul_comm n _))
  have hl' (i : I) : ‖v i‖ < 1 := (le_of_sq_le_sq (hv i) hp.le).trans_lt hl
  obtain ⟨k,hk⟩ := kernelVectors v hl'
  let W (i : I) : Row Y I := WithLp.toLp 2 fun y => v i y • k i
  let C := fun _ : I => (1:ℂ)
  have hd : gram ℂ k = gram ℂ C + gram ℂ W := gram_decompose v hl' k hk
  obtain ⟨L,hl₁,hl₂⟩ := contractGram k W (hd.symm ▸ le_add_of_nonneg_left (posSemidef_gram ℂ C).nonneg :
    gram ℂ W ≤ gram ℂ k)
  obtain ⟨T,ht₁,ht₂⟩ := contractGram k C (hd.symm ▸ le_add_of_nonneg_right (posSemidef_gram ℂ W).nonneg :
    gram ℂ C ≤ gram ℂ k)
  refine ⟨⟨k, ?_, (ContinuousLinearMap.adjoint T) 1, ?_, ?_, ContinuousLinearMap.adjoint L,
    by rwa [ContinuousLinearMap.adjoint.norm_map], ?_⟩⟩
  · intro i
    have he := hk i i
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
    have hh : ‖k i‖ ^ 2 = (1 - ‖v i‖ ^ 2)⁻¹ := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one] using! he
    rw [hh]
    exact inv_anti₀ (by nlinarith) (by linarith [hv i])
  · have he := (ContinuousLinearMap.adjoint T).le_opNorm 1
    simpa [ContinuousLinearMap.adjoint.norm_map] using he.trans
      (mul_le_mul_of_nonneg_right (show ‖ContinuousLinearMap.adjoint T‖ ≤ 1 by
        rwa [ContinuousLinearMap.adjoint.norm_map]) (norm_nonneg _))
  · intro i
    rw [ContinuousLinearMap.adjoint_inner_right, ht₂]
    simp [C]
  · intro i f
    rw [ContinuousLinearMap.adjoint_inner_right, hl₂, PiLp.inner_apply]
    simp only [W, v, n, inner_smul_left, Complex.conj_ofReal]

end
end Collision.HiddenLift
