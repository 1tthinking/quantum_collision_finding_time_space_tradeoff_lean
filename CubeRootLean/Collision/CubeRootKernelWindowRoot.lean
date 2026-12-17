module

public import Collision.CubeRootKernelWindowMass
public import Collision.CubeRootKernelPartner
import Mathlib.Tactic

/-! # Window recovery for the midpoint change

For subnormalized inputs the three spectral moments sum to at most
36. The inverse moment uses the adjoint equation and the bounded
factor of the input square root through the midpoint square root.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Matrix Finset Real
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem adjoint_cap {U : Matrix I J ℂ} {d : ℝ} (hd : 0 < d)
    (hu : ∀ y, mass (U *ᵥ y) ≤ d * mass y) (x : I → ℂ) :
    mass (Uᴴ *ᵥ x) ≤ d * mass x := by
  let y := Uᴴ *ᵥ x
  have he : (star (U *ᵥ y) ⬝ᵥ x).re = mass y := by
    rw [star_mulVec, ← dotProduct_mulVec]
    change (star y ⬝ᵥ y).re = mass y
    simp only [dotProduct, mass, Complex.re_sum, Pi.star_apply, Complex.star_def]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h (z : I → ℂ) : 2 * d * (star z ⬝ᵥ x).re ≤ mass z + d^2 * mass x := by
    simp only [dotProduct, Complex.re_sum, mass, Finset.mul_sum, ← Finset.sum_add_distrib,
      Pi.star_apply]
    refine sum_le_sum fun i _ => ?_
    apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity : 0 ≤ 2*d)).trans
    rw [norm_mul, norm_star]
    nlinarith only [sq_nonneg (‖z i‖ - d * ‖x i‖)]
  have hz := h (U *ᵥ y)
  rw [he] at hz
  change mass y ≤ d * mass x
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [hz, hu y]

variable [DecidableEq I] {R A : Matrix I I ℂ}

private theorem hs_sqrt_eq (hr : R.PosSemidef) : hs (CFC.sqrt R) = R.trace.re := by
  have he : (CFC.sqrt R)ᴴ = CFC.sqrt R := (CFC.sqrt_nonneg _).isSelfAdjoint
  rw [hs_trace, he, CFC.sqrt_mul_sqrt_self _ hr.nonneg]

theorem rootChange_moments (hR : R.PosDef) (hA : A.PosDef)
    (hr : R.trace.re ≤ 1) (ha : A.trace.re ≤ 1) :
    let U := rootChange R A
    let S := CFC.sqrt (coinMiddle R A)
    hs (U * CFC.sqrt R) + hs (S * U) + hs (S⁻¹ * U * R) ≤ 36 := by
  intro U S
  let C := CFC.sqrt R
  have hm := coinMiddle_pd hR hA
  have hM : (coinMiddle R A).trace.re ≤ 1 := by
    have he := congrArg (fun P => (Matrix.trace P).re) (coinMiddle_twice R A)
    simp only [Matrix.trace_add, Complex.add_re] at he
    linarith
  have hU : PartnerRoots (CFC.sqrt A) S C U := rootChange_roots hR hA
  have hu : IsUnit S := (CFC.isUnit_sqrt_iff _ hm.posSemidef.nonneg).mpr hm.isUnit
  have hcap := adjoint_cap (by norm_num : (0:ℝ) < 9) hU.cap
  obtain ⟨N,hn,hN⟩ := hU.factor
  have hn' := adjoint_cap (by norm_num : (0:ℝ) < 2) hN
  rw [conjTranspose_conjTranspose] at hn'
  have he : S⁻¹ * U * R = Uᴴ * (N * C) := by
    apply hu.mul_right_inj.mp
    rw [← Matrix.mul_assoc S (S⁻¹ * U), ← Matrix.mul_assoc S S⁻¹,
      S.mul_nonsing_inv (S.isUnit_iff_isUnit_det.mp hu), Matrix.one_mul,
      ← Matrix.mul_assoc S Uᴴ, hU.adjoint, Matrix.mul_assoc U,
      ← Matrix.mul_assoc S N, hn]
    exact congrArg (fun X => U * X) (CFC.sqrt_mul_sqrt_self _ hR.posSemidef.nonneg).symm
  have hc : hs C ≤ 1 := (hs_sqrt_eq hR.posSemidef).trans_le hr
  have hs' : hs S ≤ 1 := (hs_sqrt_eq hm.posSemidef).trans_le hM
  rw [he]
  change hs (U * C) + hs (S * U) + hs (Uᴴ * (N * C)) ≤ 36
  linarith only [Resolvent.hs_left hU.cap C, Resolvent.hs_right hcap S,
    Resolvent.hs_left hcap (N * C), Resolvent.hs_left hn' C, hc, hs']

/-- The error for a single full change is independent of the matrix size. -/
theorem window_root (hR : R.PosDef) (hA : A.PosDef)
    (hr : R.trace.re ≤ 1) (ha : A.trace.re ≤ 1) {L : ℝ} (hL : 1 ≤ L) :
    hs ((∑ i, window L (blockRatio (spectral (coinMiddle_pd hR hA)) (spectral hR) i) •
          blockOp (spectral (coinMiddle_pd hR hA)) (spectral hR) (rootChange R A) i) *
          CFC.sqrt R - rootChange R A * CFC.sqrt R) ≤
      (24 * exp 1 * L^2 * exp (-L))^2 * 64 := by
  apply (window_mass _ _ _ (coinMiddle_pd hR hA) hL).trans
  exact mul_le_mul_of_nonneg_left ((rootChange_moments hR hA hr ha).trans (by norm_num))
    (sq_nonneg _)

end
end Collision.CubeRoot.Kernel
