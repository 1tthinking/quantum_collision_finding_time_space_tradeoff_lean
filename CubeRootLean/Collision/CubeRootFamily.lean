module

public import Collision.CubeRootPaper
public import Collision.CubeRootLimit
import Mathlib.Tactic

/-! # Asymptotic form of the deduction from the tradeoff

The constants in the success threshold and in the tradeoff are uniform
in the size of the oracle. The query and workspace sequences are unrelated.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Asymptotics Filter
noncomputable section

variable {T S : ℕ → ℕ}
  (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
  {p C : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))

private theorem no_queries {n s : ℕ} [NeZero n]
    (A : Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) 0 s) :
    (n:ℝ) * collisionSuccess A ≤ 2 := by
  have he : √((n:ℝ) * collisionSuccess A) ≤ √2 + A.circuit.diagonal A.init := by
    simpa only [collisionSuccess, Fintype.card_fin] using A.extract_diagonal id
  have hz (D : Circuit (Fin n) (Fin n) (Fin A.dim) (Fin A.branches) 0) :
      D.diagonal A.init = 0 := by cases D; exact Circuit.diagonal_start _
  rw [hz, add_zero] at he
  simpa using (Real.sqrt_le_iff.mp he).2

include hp success

theorem eventually_queries : ∀ᶠ n in atTop, 1 ≤ T n := by
  filter_upwards [success, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/p))] with n hs hn h
  let : NeZero n := ⟨by omega⟩
  have h' : 2 < (n:ℝ) * collisionSuccess (alg n) :=
    (div_lt_iff₀ hp |>.mp h).trans_le (mul_le_mul_of_nonneg_left hs (by positivity))
  by_contra! hzero
  have hall (t : ℕ) (A : Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) t (S n))
      (ht : t = 0) : (n:ℝ) * collisionSuccess A ≤ 2 := by
    subst t
    exact no_queries A
  exact h'.not_ge (hall _ (alg n) (by omega))

/-- The query lower bound needs only a fixed positive success threshold. -/
theorem query_omega :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ)) := by
  have h : 0 < (p/2) ^ (1/3:ℝ) := by positivity
  refine isBigO_iff.mpr ⟨((p/2) ^ (1/3:ℝ))⁻¹, ?_⟩
  filter_upwards [success, eventually_queries alg hp success, eventually_ge_atTop 2]
    with n hs ht hn
  let : NeZero n := ⟨by omega⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ h]
  exact collision_query_cube_root ht (alg n) hp hs

variable (hc : 1 ≤ C) (d : ℕ)
  (paper : ∀ᶠ n in atTop, T n ≤ n →
    (n:ℝ) * collisionSuccess (alg n) ≤ C * (1 + log (2 * (n:ℝ)))^d *
      (1 + epsilon (S n) (T n) * (T n:ℝ)^3))

include hc paper

/-- Optimal query time forces cube-root workspace up to a power of the
logarithm. A loss of d powers in the success estimate costs 9d here. -/
theorem space_omega_of_paper
    (time : (fun n => (T n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ))) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / (1 + log (2 * (n:ℝ)))^(9*d)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  obtain ⟨A,ha,time⟩ := isBigO_iff'.mp time
  obtain ⟨c,hc',h⟩ := collision_optimal_space_of_paper_tradeoff hp ha hc d
  refine isBigO_iff.mpr ⟨c⁻¹, ?_⟩
  filter_upwards [success, eventually_queries alg hp success, eventually_ge_atTop 2,
    paper, time] with n hs ht hn hpaper htime
  let : NeZero n := ⟨by omega⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_nonneg (show 1 ≤ 2 * (n:ℝ) by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at htime
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ hc', ← mul_div_assoc]
  exact (h n (S n) (T n) hn ht htime (alg n) hs hpaper).1

/-- The exponent formulation of the theorem in Kewen/right.tex. The
one-sided assumption on T suffices because of the query lower bound. -/
theorem space_exponent_of_paper
    (time : ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, (T n:ℝ) ≤ (n:ℝ) ^ (1/3 + a : ℝ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (1/3 - δ : ℝ) ≤ (S n:ℝ) := by
  intro δ hδ
  filter_upwards [success, eventually_queries alg hp success, eventually_ge_atTop 2,
    paper, time (δ/100) (by positivity),
    eventually_space_of_tradeoff hp (by linarith : 0 < 2*C) d hδ]
    with n hs ht hn hpaper htime h
  let : NeZero n := ⟨by omega⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ 1 + log (2 * (n:ℝ)) := le_add_of_nonneg_right (log_nonneg (by linarith))
  apply h (S n) (T n) ht htime (alg n) hs
  rw [mul_assoc 2 C]
  exact ninth_power_of_paper (alg n) ht
    (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hl)) hpaper

end
end Collision.CubeRoot
