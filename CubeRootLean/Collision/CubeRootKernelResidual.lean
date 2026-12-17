module

public import Collision.CubeRootKernelTransport
import Mathlib.Tactic

/-! # The unweighted partner error and moment growth

Use the two transported estimates to cancel the full-state change.
For higher moments, a bounded feature norm suffices because both
squared matrix norms are the same weighted spectral mass.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B β : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {R A M : Matrix I I ℂ} (s : I → B)

theorem sqrt_fixed (hR : R.PosDef) :
    pinch s (CFC.sqrt (pinch s R)) = CFC.sqrt (pinch s R) := by
  let G := sectorResolution s hR
  have he : CFC.sqrt (pinch s R) = ∑ i, √(G.val i) • G.proj i := by
    simp_rw [← G.sqrt_eig, ← Matrix.mul_sum, G.total, Matrix.mul_one]
  rw [he]
  ext i j
  by_cases h : s i = s j
  · simp [pinch, h]
  · have hz (a) : G.proj a i j = 0 := by
      rw [show G.proj a = pinch s (G.proj a) from (fixed s _).symm]
      simp [pinch, h]
    simp [pinch, h, Matrix.sum_apply, hz]

theorem change_fixed (hR : R.PosDef) (hA : A.PosDef) :
    pinch s (rootChange (pinch s R) (pinch s A)) = rootChange (pinch s R) (pinch s A) := by
  have h := (rootChange_roots (pinch_pd s hR) (pinch_pd s hA)).change
  rw [← pinch_coinMiddle] at h
  have hM := coinMiddle_pd hR hA
  have hu : IsUnit (CFC.sqrt (pinch s (coinMiddle R A))) := by
    rw [← isUnit_mul_self_iff, CFC.sqrt_mul_sqrt_self _ (pinch_pd s hM).posSemidef.nonneg]
    exact (pinch_pd s hM).isUnit
  apply hu.mul_left_inj.mp
  rw [← pinch_right s (sqrt_fixed s hM), h]
  have hsub (X Y : Matrix I I ℂ) : pinch s (X-Y) = pinch s X - pinch s Y := by
    ext i j
    by_cases h' : s i = s j <;> simp [pinch, h']
  rw [hsub, sqrt_fixed s hA, sqrt_fixed s hM]

def residual (R M : Matrix I I ℂ) (E : Resolution (pinch s M))
    (G : Resolution (pinch s R)) (V : Matrix I I ℂ) (i : I × I) :=
  blockOp E G V i * CFC.sqrt R - leftTerm M E G V i

variable [Fintype β]

omit [Fintype B] [Fintype β] in
theorem expand_residual (E : Resolution (pinch s M)) (G : Resolution (pinch s R))
    (V : Matrix I I ℂ) (v : I × I → β → ℝ) :
    expand v (residual s R M E G V) = expand v (blockOp E G V) * CFC.sqrt R -
      expand (divided (blockRatio E G) v) (fun i => CFC.sqrt M * blockOp E G V i) := by
  ext ⟨b,i⟩ j
  have h : (expand v (residual s R M E G V)).submatrix (fun k => (b,k)) id =
      (expand v (blockOp E G V) * CFC.sqrt R).submatrix (fun k => (b,k)) id -
      (expand (divided (blockRatio E G) v)
        (fun a => CFC.sqrt M * blockOp E G V a)).submatrix (fun k => (b,k)) id := by
    rw [sliced_mul, expand_slice, expand_slice]
    simp only [residual, leftTerm, smul_sub, smul_smul, sum_sub_distrib, divided, div_eq_mul_inv]
  exact congrFun (congrFun h i) j

theorem residual_energy (hR : R.PosDef) (hA : A.PosDef) :
    let E := sectorResolution s (coinMiddle_pd hR hA)
    let G := sectorResolution s hR
    let V := rootChange (pinch s R) (pinch s A)
    energy (blockRatio E G) (residual s R (coinMiddle R A) E G V) ≤ 72 * coinLoss s R A := by
  intro E G V
  let H := spectral (coinMiddle_pd hR hA)
  let F := spectral hR
  let x := Sum.elim (blockRatio E G) (blockRatio H F)
  have hx : ∀ i, 0 < x i := by
    rintro (i|i) <;> exact blockRatio_pos _ _ i
  obtain ⟨g,_,_,hg,_⟩ := mixed_exists x hx
  let v := fun i => g (.inl i)
  let u := fun i => g (.inr i)
  have hv : ∀ i j, pair (v i) (v j) = K (blockRatio E G i) (blockRatio E G j) :=
    fun _ _ => hg _ _
  have h := transport_bound s hR hA v u hv (fun _ _ => hg _ _) (fun _ _ => hg _ _)
  let Z := expand u (blockOp H F (rootChange R A)) * CFC.sqrt R
  have hd (X Y : Matrix (_ × I) I ℂ) : hs (X - Y) ≤ 2 * (hs (X-Z) + hs (Y-Z)) := by
    rw [show X - Y = (X-Z) - (Y-Z) by abel]
    exact Resolvent.hs_sub_le _ _
  rw [energy_expand hv, expand_residual]
  exact (hd _ _).trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

omit [Fintype B] in
theorem residual_mass (E : Resolution (pinch s M)) (G : Resolution (pinch s R))
    (hE : ∀ i, pinch s (E.proj i) = E.proj i) (hG : ∀ i, pinch s (G.proj i) = G.proj i)
    {V : Matrix I I ℂ} (hV : pinch s V = V) (hR : R.PosSemidef) (hM : M.PosSemidef)
    (v : I × I → β → ℝ)
    (hv : ∀ i j : I × I, E.val i.1 = E.val j.1 → G.val i.2 = G.val j.2 → v i = v j)
    (hd : ∀ i, pair (v i) (v i) ≤ 1) :
    hs (expand v (residual s R M E G V)) ≤ 4 * hs (V * CFC.sqrt (pinch s R)) := by
  rw [expand_residual]
  apply (Resolvent.hs_sub_le _ _).trans
  rw [block_mass_right s E G hE hG hV hR v hv, block_mass_left s E G hE hG hV hM v hv]
  linarith only [block_mass_le E G V v hv hd]

end
end Collision.CubeRoot.Kernel
