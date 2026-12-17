module

public import Collision.Query
import Mathlib.Tactic

/-! # Averaging a response over masks

Fix the two addresses and condition on retaining their ordered pair. The true
response and the map propagating discrepancies are then independent of the
mask. Averaging before squaring gains the conditional inclusion probability
on every other hidden address, as in the sparse estimate in Kewen/right.tex.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
open scoped BigOperators

variable {Ω Q J : Type} [Fintype Ω] [Fintype Q] [Fintype J]

/-- Each coordinate may have its own support, of weight at most `p`. -/
theorem sparse_average (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (v : Ω → J → ℂ)
    (p : ℝ) (hs : ∀ j, (∑ ω, if v ω j = 0 then 0 else w ω) ≤ p) :
    mass (∑ ω, w ω • v ω) ≤ p * ∑ ω, w ω * mass (v ω) := by
  unfold mass
  simp only [Finset.sum_apply, Pi.smul_apply, mul_sum]
  rw [sum_comm (s := univ (α := Ω))]
  apply sum_le_sum
  intro j _
  let u (ω : Ω) := if v ω j = 0 then 0 else w ω
  have hu (ω) : 0 ≤ u ω := by unfold u; split <;> simp [hw]
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun ω => w ω * ‖v ω j‖) (f := u) (g := fun ω => w ω * ‖v ω j‖^2)
    (fun ω _ => hu ω) (fun ω _ => mul_nonneg (hw ω) (sq_nonneg _))
    (fun ω _ => by
      by_cases h : v ω j = 0
      · simp [h, u]
      · rw [show u ω = w ω from ite_eq_right h]
        exact le_of_eq (by ring))
  calc
    _ ≤ (∑ ω, ‖w ω • v ω j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
    _ = (∑ ω, w ω * ‖v ω j‖)^2 := by simp [abs_of_nonneg, hw]
    _ ≤ p * ∑ ω, w ω * ‖v ω j‖^2 := hc.trans
      (mul_le_mul_of_nonneg_right (hs j) (sum_nonneg fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)))
    _ = _ := by rw [mul_sum]

private theorem mass_average (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (v : Ω → Q → ℂ) :
    mass (∑ ω, w ω • v ω) ≤ ∑ ω, w ω * mass (v ω) := by
  rw [← one_mul (∑ ω, w ω * mass (v ω))]
  refine sparse_average w hw v 1 fun j => ?_
  exact (sum_le_sum fun ω _ => by split <;> [exact hw ω; exact le_rfl]).trans_eq h1

private theorem mass_two (u v : Q → ℂ) :
    mass (u + v) ≤ 2 * (mass u + mass v) := by
  simp only [mass, ← sum_add_distrib, mul_sum, Pi.add_apply]
  exact sum_le_sum fun q _ => by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u q) (v q)) 2,
      sq_nonneg (‖u q‖ - ‖v q‖)]

private theorem mass_four (a b c d : Q → ℂ) :
    mass (a + b + c + d) ≤ 4 * (mass a + mass b + mass c + mass d) := by
  rw [add_assoc (a+b) c d]
  linarith only [mass_two (a+b) (c+d), mass_two a b, mass_two c d]

/-- The first three terms represent input error, endpoint error, and the
discrepancy at the retained address. The remaining discrepancies are sparse
before propagation by the fixed contraction `F`. -/
theorem mask_average (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (r : ℝ) (z : Q → ℂ) (a b c : Ω → Q → ℂ) (e : Ω → J → ℂ)
    (F : (J → ℂ) →ₗ[ℝ] (Q → ℂ)) (hF : ∀ v, mass (F v) ≤ mass v)
    (hdec : ∀ ω, 0 < w ω → z = a ω + b ω + c ω + F (e ω))
    (hs : ∀ j, (∑ ω, if e ω j = 0 then 0 else w ω) ≤ 2*r) :
    mass z ≤ 4 * ((∑ ω, w ω * mass (a ω)) + (∑ ω, w ω * mass (b ω)) +
      (∑ ω, w ω * mass (c ω)) + 2*r * ∑ ω, w ω * mass (e ω)) := by
  have hz : z = (∑ ω, w ω • a ω) + (∑ ω, w ω • b ω) + (∑ ω, w ω • c ω) +
      F (∑ ω, w ω • e ω) := by
    calc
      z = ∑ ω, w ω • z := by rw [← sum_smul, h1, one_smul]
      _ = ∑ ω, w ω • (a ω + b ω + c ω + F (e ω)) := by
        refine sum_congr rfl fun ω _ => ?_
        rcases (hw ω).eq_or_lt with h | h
        · simp [← h]
        · rw [hdec ω h]
      _ = _ := by simp only [smul_add, sum_add_distrib, map_sum, map_smul]
  rw [hz]
  apply (mass_four ..).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (mass_average w hw h1 a) (mass_average w hw h1 b))
      (mass_average w hw h1 c)) ((hF _).trans (sparse_average w hw e (2*r) hs))) (by norm_num)

end Collision.CubeRoot
