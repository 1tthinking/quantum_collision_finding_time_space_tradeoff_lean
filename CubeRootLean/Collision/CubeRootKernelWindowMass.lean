module

public import Collision.CubeRootKernelMass
public import Collision.CubeRootKernelSum
import Mathlib.Tactic

/-! # The recovery window applied to a matrix

Collecting all spectral blocks with a given ratio gives a nonnegative
mass, even if the resolution splits a repeated eigenspace into pieces
which are not themselves projections. The three moments of these masses
have direct matrix expressions.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {M R : Matrix I I ℂ}
  (E : Resolution M) (F : Resolution R) (U : Matrix I I ℂ)

def blockFilter (g : ℝ → ℝ) :=
  ∑ i, g (blockRatio E F i) • blockOp E F U i

theorem blockFilter_one : blockFilter E F U (fun _ => 1) = U := by
  simp only [blockFilter, one_smul, blockOp_sum]

theorem blockRatio_shift (i : I × I) :
    blockRatio E F i • (blockOp E F U i * CFC.sqrt R) =
      CFC.sqrt M * blockOp E F U i := by
  rw [blockOp, Matrix.mul_assoc, F.sqrt_right, Matrix.mul_smul, smul_smul,
    blockRatio, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (F.pos i.2)).ne',
    ← Matrix.mul_assoc (CFC.sqrt M), ← Matrix.mul_assoc (CFC.sqrt M),
    E.sqrt_eig, Matrix.smul_mul, Matrix.smul_mul]

theorem blockFilter_id :
    blockFilter E F U id * CFC.sqrt R = CFC.sqrt M * U := by
  simp only [blockFilter, Matrix.sum_mul, id_eq, Matrix.smul_mul, blockRatio_shift,
    ← Matrix.mul_sum, blockOp_sum]

theorem blockFilter_inv (hM : M.PosDef) :
    blockFilter E F U (fun x => x⁻¹) * CFC.sqrt R = (CFC.sqrt M)⁻¹ * U * R := by
  have hu : IsUnit (CFC.sqrt M) :=
    (CFC.isUnit_sqrt_iff M hM.posSemidef.nonneg).mpr hM.isUnit
  apply hu.mul_right_inj.mp
  rw [← Matrix.mul_assoc (CFC.sqrt M) ((CFC.sqrt M)⁻¹ * U),
    ← Matrix.mul_assoc (CFC.sqrt M) (CFC.sqrt M)⁻¹,
    Matrix.mul_nonsing_inv _ ((CFC.sqrt M).isUnit_iff_isUnit_det.mp hu), Matrix.one_mul]
  have he (i : I × I) :
      CFC.sqrt M * ((blockRatio E F i)⁻¹ • blockOp E F U i * CFC.sqrt R) =
        blockOp E F U i * R := by
    rw [← Matrix.mul_assoc, Matrix.mul_smul, ← blockRatio_shift, inv_smul_smul₀
      (blockRatio_pos E F i).ne', Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ F.posSemidef.nonneg]
  rw [blockFilter, Matrix.sum_mul, Matrix.mul_sum]
  simp only [he, ← Matrix.sum_mul, blockOp_sum]

theorem blockFilter_mass (g : ℝ → ℝ) :
    hs (blockFilter E F U g * CFC.sqrt R) =
      ∑ i, g (blockRatio E F i)^2 *
        (F.val i.2 * ((blockOp E F U i)ᴴ * U).trace.re) := by
  let v : I × I → Unit → ℝ := fun i _ => g (blockRatio E F i)
  have hv (i j : I × I) (he : E.val i.1 = E.val j.1) (hf : F.val i.2 = F.val j.2) :
      v i = v j := by simp only [v, blockRatio, he, hf]
  have h :
      hs (blockFilter E F U g * CFC.sqrt R) =
        hs (expand v (blockOp E F U) * CFC.sqrt R) := by
    simp only [hs, Fintype.sum_prod_type, Fintype.sum_unique]
    refine sum_congr rfl fun i _ => ?_
    have eh : blockFilter E F U g =
        (expand v (blockOp E F U)).submatrix (fun i => ((),i)) id :=
      (expand_slice v (blockOp E F U) ()).symm
    rw [eh]
    rfl
  rw [h, block_mass E F U v hv, blockMass]
  refine sum_congr rfl fun i _ => ?_
  simp only [pair, v, Fintype.sum_unique]
  ring

/-- A nonnegative scalar measure supported on the finite set of ratios. -/
theorem blockFilter_measure :
    ∃ w : Set.range (blockRatio E F) → ℝ, (∀ y, 0 ≤ w y) ∧
      ∀ g : ℝ → ℝ, hs (blockFilter E F U g * CFC.sqrt R) =
        ∑ y, g y.val ^ 2 * w y := by
  classical
  let x := blockRatio E F
  let f (i : I × I) : Set.range x := ⟨x i, i, rfl⟩
  let w (y : Set.range x) := ∑ i, if f i = y then
    F.val i.2 * ((blockOp E F U i)ᴴ * U).trace.re else 0
  have he (g : ℝ → ℝ) :
      hs (blockFilter E F U g * CFC.sqrt R) = ∑ y : Set.range x, g y.val ^ 2 * w y := by
    rw [blockFilter_mass]
    simp only [w, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm (f := fun y i => if f i = y then _ else (0:ℝ))]
    simp [f, x]
  refine ⟨w,?_,he⟩
  intro y
  let g : ℝ → ℝ := fun t => if t = y.val then 1 else 0
  have hn : 0 ≤ hs (blockFilter E F U g * CFC.sqrt R) := by unfold hs mass; positivity
  rw [he] at hn
  have hg (z : Set.range x) : g z.val ^ 2 * w z = if z = y then w z else 0 := by
    simp [g, Subtype.ext_iff]
  simpa only [hg, Finset.sum_ite_eq', mem_univ, ite_true] using hn

theorem window_mass (hM : M.PosDef) {L : ℝ} (hL : 1 ≤ L) :
    hs ((∑ i, window L (blockRatio E F i) • blockOp E F U i) * CFC.sqrt R -
      U * CFC.sqrt R) ≤
      (24 * exp 1 * L^2 * exp (-L))^2 * (hs (U * CFC.sqrt R) + hs (CFC.sqrt M * U) +
        hs ((CFC.sqrt M)⁻¹ * U * R)) := by
  classical
  obtain ⟨w,hw,hm⟩ := blockFilter_measure E F U
  have hx : ∀ i : Set.range (blockRatio E F), 0 < i.val := by
    rintro ⟨_,i,rfl⟩
    exact blockRatio_pos E F i
  have ha := hm (fun _ => 1)
  simp only [blockFilter_one, one_pow, one_mul] at ha
  have hb := hm id
  rw [blockFilter_id] at hb
  have hc := hm (fun x => x⁻¹)
  rw [blockFilter_inv E F U hM] at hc
  have he := hm (fun x => window L x - 1)
  simp only [blockFilter, sub_smul, one_smul, Finset.sum_sub_distrib, blockOp_sum,
    Matrix.sub_mul] at he
  rw [he]
  exact window_sum _ w hx hw hL ha.ge hb.ge hc.ge

end
end Collision.CubeRoot.Kernel
