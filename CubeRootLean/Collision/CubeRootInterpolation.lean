module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Interpolating the norm of a logarithmic derivative

If `h j` is the norm of the j-th derivative under a skew operator, then
integration by parts and Cauchy–Schwarz give `h (j+1)^2 ≤ h j * h (j+2)`.
These inequalities propagate any strict lower bound on the initial
growth rate. No division by a norm is needed, so the argument also
covers sequences with vanishing entries.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real
noncomputable section

variable {k : ℕ} {M δ A B : ℝ} (h : ℕ → ℝ)

/-- Finite-order log-convex interpolation in a form with no roots.
Only the inequalities strictly between the endpoints are used. -/
theorem interpolation_finite (hk : 0 < k) (ha : 0 ≤ A) (h0 : h 0 ≤ B)
    (hn : ∀ j, 0 ≤ h j)
    (hc : ∀ j, j+1 < k → h (j+1)^2 ≤ h j * h (j+2))
    (hu : h k ≤ A^k * B) : h 1 ≤ A * B := by
  by_contra! h1
  have hstep (j : ℕ) (hj : j < k) :
      A * h j < h (j+1) ∧ A^(j+1) * B < h (j+1) := by
    induction j with
    | zero => exact ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left h0 ha) h1,
        by simpa using h1⟩
    | succ j ih =>
      obtain ⟨hr,hu'⟩ := ih (by omega)
      have hp : 0 < h (j+1) := lt_of_le_of_lt (mul_nonneg ha (hn j)) hr
      have hs : A * h (j+1) < h (j+2) := by
        apply lt_of_mul_lt_mul_left _ (hn j)
        calc
          _ = (A * h j) * h (j+1) := by ring
          _ < h (j+1)^2 := by rw [sq]; exact mul_lt_mul_of_pos_right hr hp
          _ ≤ _ := hc j hj
      refine ⟨hs, ?_⟩
      rw [pow_succ', mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu'.le ha) hs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact hu.not_gt (hstep j (by omega)).2

/-- A high-order derivative bound with a slack factor of `exp k`
gives a first-order bound with just one factor of `exp 1`. -/
theorem interpolation (hk : 0 < k) (hd : 0 < δ)
    (hn : ∀ j, 0 ≤ h j)
    (hc : ∀ j, h (j+1)^2 ≤ h j * h (j+2))
    (hu : h k ≤ (2*(k:ℝ))^k * M) (hM : M ≤ exp (k:ℝ) * δ) :
    h 1 ≤ 2*k*exp 1 * max (h 0) δ := by
  apply interpolation_finite h hk (by positivity) (le_max_left _ _) hn (fun j _ => hc j)
  calc
    h k ≤ (2*(k:ℝ))^k * (exp (k:ℝ) * δ) :=
      hu.trans (mul_le_mul_of_nonneg_left hM (by positivity))
    _ = (2*(k:ℝ)*exp 1)^k * δ := by
      rw [mul_pow _ (exp 1), ← exp_nat_mul, mul_one, mul_assoc]
    _ ≤ _ := mul_le_mul le_rfl (le_max_right _ _) hd.le (by positivity)

/-- Squared form for the norm of `H - 2 D H` when `D` is skew. -/
theorem interpolation_weighted_sq (hk : 0 < k) (hd : 0 < δ)
    (hn : ∀ j, 0 ≤ h j)
    (hc : ∀ j, h (j+1)^2 ≤ h j * h (j+2))
    (hu : h k ≤ (2*(k:ℝ))^k * M) (hM : M ≤ exp (k:ℝ) * δ) :
    h 0 ^ 2 + 4 * h 1 ^ 2 ≤ (1 + 16*((k:ℝ)*exp 1)^2) * (h 0 ^ 2 + δ^2) := by
  have hb : max (h 0) δ ^ 2 ≤ h 0 ^ 2 + δ^2 := by
    rcases le_total (h 0) δ with ht|ht
    · rw [max_eq_right ht]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left ht]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have h1 := pow_le_pow_left₀ (hn 1) (interpolation h hk hd hn hc hu hM) 2
  rw [mul_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  linarith only [h2, sq_nonneg δ]

/-- Choose a positive order even when `M ≤ δ`. -/
def interpolationOrder (M δ : ℝ) : ℕ := ⌊log (max (M/δ) 1)⌋₊ + 1

theorem interpolationOrder_bounds (M : ℝ) (hd : 0 < δ) :
    0 < interpolationOrder M δ ∧
    M ≤ exp (interpolationOrder M δ : ℝ) * δ ∧
    (interpolationOrder M δ : ℝ) ≤ 1 + log (max (M/δ) 1) := by
  have hl : 0 ≤ log (max (M/δ) 1) := log_nonneg (le_max_right _ _)
  refine ⟨Nat.succ_pos _, (div_le_iff₀ hd).mp ?_, ?_⟩
  · apply (le_max_left (M/δ) 1).trans
    rw [← log_le_iff_le_exp (by positivity)]
    simpa [interpolationOrder] using (Nat.lt_floor_add_one (log (max (M/δ) 1))).le
  · unfold interpolationOrder
    push_cast
    linarith only [Nat.floor_le hl]

/-- The order can be chosen logarithmically in the ratio of the growth
bound to the allowed additive error. -/
theorem interpolation_log (hd : 0 < δ)
    (hn : ∀ j, 0 ≤ h j)
    (hc : ∀ j, h (j+1)^2 ≤ h j * h (j+2))
    (hu : ∀ j : ℕ, 0 < j → h j ≤ (2*(j:ℝ))^j * M) :
    h 1 ≤ 2 * (1 + log (max (M/δ) 1)) * exp 1 * max (h 0) δ := by
  obtain ⟨hk,hM,hk'⟩ := interpolationOrder_bounds M hd
  apply (interpolation h hk hd hn hc (hu _ hk) hM).trans
  have hh : 0 ≤ max (h 0) δ := hd.le.trans (le_max_right _ _)
  gcongr

/-- Polynomial growth and an inverse-polynomial tolerance give only
a logarithmic factor. The exponent of the tolerance is arbitrary. -/
theorem interpolation_polylog {N : ℝ} {C : ℕ} (a : ℕ) (hN : 1 ≤ N)
    (hn : ∀ j, 0 ≤ h j)
    (hc : ∀ j, h (j+1)^2 ≤ h j * h (j+2))
    (hu : ∀ j : ℕ, 0 < j → h j ≤ (2*(j:ℝ))^j * M) (hM : M ≤ N^C) :
    h 1 ≤ 2 * (1 + (C+a : ℕ) * log N) * exp 1 * max (h 0) (N^a)⁻¹ := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hb : max (M/(N^a)⁻¹) 1 ≤ N^(C+a) := by
    apply max_le _ (one_le_pow₀ hN)
    rw [div_inv_eq_mul, pow_add]
    exact mul_le_mul_of_nonneg_right hM (by positivity)
  have hl := log_le_log (by positivity) hb
  rw [log_pow] at hl
  apply (interpolation_log h (by positivity : 0 < (N^a)⁻¹) hn hc hu).trans
  have hh : 0 ≤ max (h 0) (N^a)⁻¹ := (hn 0).trans (le_max_left _ _)
  gcongr

end
end Collision.CubeRoot.Kernel
