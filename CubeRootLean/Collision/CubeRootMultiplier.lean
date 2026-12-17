module

public import Collision.CubeRootSylvester
import Mathlib.Tactic

/-! # Bounded local multipliers

The Sylvester equation controls the largest squared singular value
of the multiplier, including for rectangular X and Y. The scale u
is the square root of the conditional probability after clipping.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix
open scoped ComplexOrder BigOperators
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

private theorem quad (x : J → ℂ) : (star x ⬝ᵥ x).re = mass x := by
  simp only [dotProduct, mass, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem quarter (x y : J → ℂ) : (star x ⬝ᵥ y).re ≤ mass x / 4 + mass y := by
  simp only [dotProduct, Complex.re_sum, mass, sum_div, ← sum_add_distrib, Pi.star_apply]
  refine sum_le_sum fun i _ => ?_
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_star]
  nlinarith only [sq_nonneg (‖x i‖ - 2 * ‖y i‖)]

private theorem adjoint (X : Matrix I J ℂ) (x : J → ℂ) (y : I → ℂ) :
    star x ⬝ᵥ (Xᴴ *ᵥ y) = star (X *ᵥ x) ⬝ᵥ y := by rw [star_mulVec, dotProduct_mulVec]

private theorem adjoint' (R : Matrix J K ℂ) (x : J → ℂ) (y : K → ℂ) :
    star x ⬝ᵥ (R *ᵥ y) = star (Rᴴ *ᵥ x) ⬝ᵥ y := by
  simpa only [conjTranspose_conjTranspose] using adjoint Rᴴ x y

private theorem mass_zero {x : J → ℂ} (h : mass x = 0) : x = 0 := by
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h i (mem_univ _)))

variable (X : Matrix I J ℂ) (Y : Matrix I K ℂ) {s : ℝ}

private theorem eigen_bound {R : Matrix J K ℂ} {W : Matrix I I ℂ}
    (hr : R = Xᴴ * W * Y)
    (he : s • ((Xᴴ * X) * R) + R * (Yᴴ * Y) = Xᴴ * Y)
    (x : J → ℂ) (hx : x ≠ 0) (l : ℝ) (hl : (R * Rᴴ) *ᵥ x = l • x) :
    s * l ≤ 1/4 := by
  let y := Rᴴ *ᵥ x
  have hxy : R *ᵥ y = l • x := by unfold y; rwa [mulVec_mulVec]
  have h := congrArg (fun M => (star x ⬝ᵥ (M *ᵥ y)).re) he
  simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, hxy, mulVec_smul,
    dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul] at h
  rw [adjoint X, adjoint' R, adjoint Y, adjoint X, quad, quad] at h
  by_cases hz : mass (X *ᵥ x) = 0
  · have hz' : y = 0 := by
      unfold y
      rw [hr, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        ← mulVec_mulVec, ← mulVec_mulVec, mass_zero hz, mulVec_zero, mulVec_zero]
    rw [hz', mulVec_zero, eq_comm, smul_eq_zero] at hxy
    rw [hxy.resolve_right hx]
    norm_num
  have hp : 0 < mass (X *ᵥ x) :=
    lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hz)
  apply (mul_le_mul_iff_left₀ hp).mp
  change s * (l * mass (X *ᵥ x)) + mass (Y *ᵥ y) =
    (star (X *ᵥ x) ⬝ᵥ (Y *ᵥ y)).re at h
  linarith only [h, quarter (X *ᵥ x) (Y *ᵥ y)]

variable [DecidableEq J]

private theorem cap_of_eigen (R : Matrix J K ℂ)
    (h : ∀ x : J → ℂ, x ≠ 0 → ∀ l : ℝ, (R * Rᴴ) *ᵥ x = l • x → s*l ≤ 1/4)
    (x : J → ℂ) : s * mass (x ᵥ* R) ≤ mass x / 4 := by
  let hp := posSemidef_self_mul_conjTranspose R
  let U := (basis hp).val
  have he (i : J) : s * eigen hp i ≤ 1/4 := by
    apply h _ _ _ (hp.isHermitian.mulVec_eigenvectorBasis i)
    intro hz
    exact hp.isHermitian.eigenvectorBasis.orthonormal.ne_zero i (by
      ext j
      exact congrFun hz j)
  have hn : ((1/4 : ℝ) • (1 : Matrix J J ℂ) - s • (R * Rᴴ)).PosSemidef := by
    have hd : (diagonal (fun i => (↑(1/4 - s * eigen hp i : ℝ) : ℂ))).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (he i),rfl⟩
    have hv := hd.mul_mul_conjTranspose_same U
    have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self (basis hp)
    have hh : U * diagonal (fun i => (eigen hp i : ℂ)) * Uᴴ = R * Rᴴ :=
      hp.isHermitian.spectral_theorem.symm
    have eq : (fun i => (↑(1/4 - s * eigen hp i : ℝ) : ℂ)) =
        fun i => (1/4:ℝ) • (1:ℂ) - s • (eigen hp i : ℂ) := by
      funext i
      simp [Complex.real_smul]
    rw [eq, ← diagonal_sub, ← Pi.smul_def, ← Pi.smul_def, diagonal_smul, diagonal_one,
      diagonal_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hu, hh] at hv
    exact hv
  have hh := (hn.dotProduct_mulVec_nonneg (star x)).1
  rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, adjoint' R, Complex.sub_re, Complex.smul_re,
    Complex.smul_re, quad, quad, ← star_vecMul] at hh
  have hm {A : Type} [Fintype A] (z : A → ℂ) : mass (star z) = mass z := by
    simp [mass]
  simp only [hm, smul_eq_mul, Complex.zero_re] at hh
  linarith

variable [DecidableEq I]

theorem right_bound (hs : 0 < s) (x : J → ℂ) :
    s * mass (x ᵥ* right X Y s) ≤ mass x / 4 :=
  cap_of_eigen _ (eigen_bound X Y rfl (right_equation X Y hs)) x

/-- The scaled multiplier, with a free positive resolvent parameter a. -/
def multiplier (a u : ℝ) := ((1+a) * u^2) • right X Y (a*u^2)

omit [DecidableEq J] in
theorem multiplier_output {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    X * multiplier X Y a u = ((1+a)/a) •
      (Y - fit (gram_pos X) (gram_pos Y) (a*u^2) * Y) := by
  rw [← output X Y (by positivity : 0 < a*u^2), smul_smul, multiplier, Matrix.mul_smul]
  congr 1
  field_simp

theorem multiplier_cap {a u : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2) (hu : 0 ≤ u) (x : J → ℂ) :
    mass (x ᵥ* multiplier X Y a u) ≤ 3 * u^2 * mass x := by
  rcases hu.eq_or_lt with h|h
  · simp [← h, multiplier, mass]
  have hpos : 0 < a*u^2 := by positivity
  have hb := right_bound X Y hpos x
  have hle : (1+a)^2 ≤ 12*a := by nlinarith
  rw [multiplier, vecMul_smul]
  have hm (v : K → ℂ) (c : ℝ) : mass (c • v) = c^2 * mass v := by
    simp only [mass, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]
  rw [hm]
  have hn : 0 ≤ mass (x ᵥ* right X Y (a*u^2)) := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right hle (mul_nonneg
    (show 0 ≤ u^4 by positivity) hn), mul_le_mul_of_nonneg_left hb (show 0 ≤ 12*u^2 by positivity)]

end
end Collision.CubeRoot.LocalFit
