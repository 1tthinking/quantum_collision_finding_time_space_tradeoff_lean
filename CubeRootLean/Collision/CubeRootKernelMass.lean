module

public import Collision.CubeRootKernelShift
public import Collision.CubeRootKernelIsometry
import Mathlib.Tactic

/-! # The weighted spectral mass identity

Both matrix expressions in equation (4) of SimplerProof.md have the same
squared norm. In a repeated eigenspace the individual parts of a pinched
resolution need not be projections. We therefore use a trace pairing
with the whole matrix rather than squaring the norm of each part.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real LocalFit
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {I B β : Type} [Fintype I] [DecidableEq I] [Fintype β]
  {M R V : Matrix I I ℂ}

def blockOp (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (i : I × I) := E.proj i.1 * V * F.proj i.2

def blockRatio (E : Resolution M) (F : Resolution R) (i : I × I) :=
  √(E.val i.1) / √(F.val i.2)

def blockMass (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (v : I × I → β → ℝ) :=
  ∑ i, F.val i.2 * pair (v i) (v i) * ((blockOp E F V i)ᴴ * V).trace.re

theorem blockRatio_pos (E : Resolution M) (F : Resolution R) (i : I × I) :
    0 < blockRatio E F i :=
  div_pos (Real.sqrt_pos.mpr (E.pos _)) (Real.sqrt_pos.mpr (F.pos _))

theorem blockOp_sum (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ) :
    ∑ i, blockOp E F V i = V := by
  simp only [blockOp, Fintype.sum_prod_type, ← Matrix.mul_sum, F.total,
    Matrix.mul_one, ← Matrix.sum_mul, E.total, Matrix.one_mul]

theorem blockOp_orth (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (i j : I × I) :
    ((blockOp E F V i)ᴴ * blockOp E F V j).trace = 0 ∨
      E.val i.1 = E.val j.1 ∧ F.val i.2 = F.val j.2 := by
  by_cases he : E.val i.1 = E.val j.1
  · by_cases hf : F.val i.2 = F.val j.2
    · exact Or.inr ⟨he,hf⟩
    · left
      rw [blockOp, blockOp, Matrix.trace_mul_comm, conjTranspose_mul, F.herm,
        Matrix.mul_assoc, ← Matrix.mul_assoc (F.proj j.2), F.orth (Ne.symm hf),
        Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
  · left
    simp only [blockOp, conjTranspose_mul, E.herm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E.proj i.1), E.orth he]
    simp

theorem blockOp_eig (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (i : I × I) :
    M * blockOp E F V i = E.val i.1 • blockOp E F V i := by
  rw [blockOp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, E.eig, Matrix.smul_mul, Matrix.smul_mul]

theorem blockOp_adj_eig (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (i : I × I) :
    R * (blockOp E F V i)ᴴ = F.val i.2 • (blockOp E F V i)ᴴ := by
  rw [blockOp, conjTranspose_mul, F.herm, ← Matrix.mul_assoc, F.eig, Matrix.smul_mul]

private theorem right_sum (hR : R.PosSemidef) (A : I × I → Matrix I I ℂ)
    (v : I × I → β → ℝ) :
    hs (expand v A * CFC.sqrt R) =
      ∑ i, ∑ j, pair (v i) (v j) * (R * (A i)ᴴ * A j).trace.re := by
  have h : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [hs_trace, conjTranspose_mul, h, ← Matrix.mul_assoc, Matrix.mul_assoc (expand v A),
    CFC.sqrt_mul_sqrt_self _ hR.nonneg, Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
    expand_product]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul, Matrix.mul_assoc]

theorem block_mass (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (v : I × I → β → ℝ)
    (hv : ∀ i j : I × I, E.val i.1 = E.val j.1 → F.val i.2 = F.val j.2 → v i = v j) :
    hs (expand v (blockOp E F V) * CFC.sqrt R) = blockMass E F V v := by
  rw [right_sum F.posSemidef, blockMass]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ j, F.val i.2 * pair (v i) (v i) *
        ((blockOp E F V i)ᴴ * blockOp E F V j).trace.re := by
      refine sum_congr rfl fun j _ => ?_
      rw [blockOp_adj_eig, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
        smul_eq_mul]
      rcases blockOp_orth E F V i j with h|⟨he,hf⟩
      · simp [h]
      · rw [hv i j he hf]; ring
    _ = _ := by
      rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum,
        ← Matrix.mul_sum, blockOp_sum]

private theorem block_total (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ) :
    hs (V * CFC.sqrt R) =
      ∑ i, F.val i.2 * ((blockOp E F V i)ᴴ * V).trace.re := by
  have h : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [hs_trace, conjTranspose_mul, h, ← Matrix.mul_assoc, Matrix.mul_assoc V,
    CFC.sqrt_mul_sqrt_self _ F.posSemidef.nonneg, Matrix.trace_mul_cycle,
    Matrix.trace_mul_cycle]
  have ha : Vᴴ = ∑ i, (blockOp E F V i)ᴴ := by rw [← conjTranspose_sum, blockOp_sum]
  rw [ha, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [blockOp_adj_eig, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul]

/-- The bound only needs positivity of an auxiliary squared norm. Individual
trace coefficients can have either sign within a repeated eigenspace. -/
theorem block_mass_le (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (v : I × I → β → ℝ)
    (hv : ∀ i j : I × I, E.val i.1 = E.val j.1 → F.val i.2 = F.val j.2 → v i = v j)
    {D : ℝ} (hd : ∀ i, pair (v i) (v i) ≤ D) :
    blockMass E F V v ≤ D * hs (V * CFC.sqrt R) := by
  let w : I × I → Unit → ℝ := fun i _ => √(D - pair (v i) (v i))
  have hw (i j : I × I) (he : E.val i.1 = E.val j.1) (hf : F.val i.2 = F.val j.2) :
      w i = w j := by simp only [w, hv i j he hf]
  have hpair (i : I × I) : pair (w i) (w i) = D - pair (v i) (v i) := by
    simpa only [pair, w, Fintype.sum_unique] using Real.mul_self_sqrt (sub_nonneg.mpr (hd i))
  have hn : 0 ≤ hs (expand w (blockOp E F V) * CFC.sqrt R) := by
    unfold hs mass
    positivity
  rw [block_mass _ _ _ _ hw] at hn
  apply sub_nonneg.mp
  apply hn.trans_eq
  rw [block_total E F V, blockMass, blockMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hpair]
  ring

private theorem divided_entry (E : Resolution M) (F : Resolution R) (V : Matrix I I ℂ)
    (v : I × I → β → ℝ) (i j : I × I) :
    pair (divided (blockRatio E F) v i) (divided (blockRatio E F) v j) *
      (M * blockOp E F V j * (blockOp E F V i)ᴴ).trace.re =
    pair (v i) (v j) * (R * (blockOp E F V i)ᴴ * blockOp E F V j).trace.re := by
  rw [blockOp_eig, blockOp_adj_eig, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul, Matrix.trace_mul_comm (blockOp E F V j)]
  rcases blockOp_orth E F V i j with h|⟨he,hf⟩
  · simp [h]
  have hx : blockRatio E F i = blockRatio E F j := by rw [blockRatio, blockRatio, he, hf]
  have hpair : pair (divided (blockRatio E F) v i) (divided (blockRatio E F) v j) =
      pair (v i) (v j) / (blockRatio E F j)^2 := by
    simp only [pair, divided, hx, div_mul_div_comm, sq, Finset.sum_div]
  have hr : (blockRatio E F j)^2 = E.val j.1 / F.val j.2 := by
    rw [blockRatio, div_pow, Real.sq_sqrt (E.pos j.1).le, Real.sq_sqrt (F.pos j.2).le]
  rw [hpair, hr, hf]
  have hm := E.pos j.1
  have hR := F.pos j.2
  field_simp

variable [DecidableEq B] (s : I → B)

omit [Fintype I] [DecidableEq I] in
theorem fixed_adj (h : pinch s V = V) : pinch s Vᴴ = Vᴴ := by
  rw [← h]
  ext i j
  by_cases he : s i = s j <;> simp [pinch, he, Ne.symm]

variable (E : Resolution (pinch s M)) (F : Resolution (pinch s R))
  (hE : ∀ i, pinch s (E.proj i) = E.proj i)
  (hF : ∀ i, pinch s (F.proj i) = F.proj i)
  (hV : pinch s V = V)

include hE hF hV

theorem blockOp_fixed (i : I × I) :
    pinch s (blockOp E F V i) = blockOp E F V i := by
  rw [blockOp, pinch_right s (hF i.2), pinch_left s (hE i.1), hV]

/-- The first form of the mass, with the unpinched root on the right. -/
theorem block_mass_right (hR : R.PosSemidef) (v : I × I → β → ℝ)
    (hv : ∀ i j : I × I, E.val i.1 = E.val j.1 → F.val i.2 = F.val j.2 → v i = v j) :
    hs (expand v (blockOp E F V) * CFC.sqrt R) = blockMass E F V v := by
  rw [← block_mass E F V v hv, right_sum hR, right_sum F.posSemidef]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hi := fixed_adj s (blockOp_fixed s E F hE hF hV i)
  have hj := blockOp_fixed s E F hE hF hV j
  have h : pinch s ((blockOp E F V i)ᴴ * blockOp E F V j) =
      (blockOp E F V i)ᴴ * blockOp E F V j := by rw [pinch_left s hi, hj]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_pinch_of_fixed s h]

/-- The second form, with divided features and the unpinched root on the left. -/
theorem block_mass_left (hM : M.PosSemidef) (v : I × I → β → ℝ)
    (hv : ∀ i j : I × I, E.val i.1 = E.val j.1 → F.val i.2 = F.val j.2 → v i = v j) :
    hs (expand (divided (blockRatio E F) v) (fun i => CFC.sqrt M * blockOp E F V i)) =
      blockMass E F V v := by
  rw [← block_mass E F V v hv, right_sum F.posSemidef, hs_expand]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hi := fixed_adj s (blockOp_fixed s E F hE hF hV i)
  have hj := blockOp_fixed s E F hE hF hV j
  have h : pinch s (blockOp E F V j * (blockOp E F V i)ᴴ) =
      blockOp E F V j * (blockOp E F V i)ᴴ := by rw [pinch_left s hj, hi]
  have hm : (CFC.sqrt M)ᴴ = CFC.sqrt M := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [conjTranspose_mul, hm, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt M),
    CFC.sqrt_mul_sqrt_self _ hM.nonneg, Matrix.trace_mul_comm, Matrix.mul_assoc M,
    ← trace_pinch_of_fixed s h, ← Matrix.mul_assoc, divided_entry]

end
end Collision.CubeRoot.Kernel
