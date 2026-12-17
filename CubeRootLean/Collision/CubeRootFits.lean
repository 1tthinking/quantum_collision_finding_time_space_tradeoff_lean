module

public import Collision.CubeRootCircuit
public import Collision.CubeRootEstimates
import Mathlib.Tactic

/-! # Averaging the partner fits for a real circuit

The estimates on individual partner fits use the coin information and
its loss for the specified visible table and replacement label. This
module derives the three mean estimates in (lateeq) from those pointwise
bounds. The existence of the fits is separate.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Function
open scoped BigOperators Classical
noncomputable section

variable {N d k t b T : ℕ} {ε H K : ℝ}
  (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
  (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

abbrev Draw (N : ℕ) := (Fin N → Bool) × (Fin N → Fin N) × Fin N

/-- A sum over all visible addresses with the same fresh label. -/
def drawCost (f : (Fin N → Bool) → Matrix (Option (WorkRow d k b)) (Option (WorkRow d k b)) ℂ →
    Matrix (Option (WorkRow d k b)) (Option (WorkRow d k b)) ℂ → ℝ) (z : Draw N) : ℝ :=
  let R := mixed (message L D init P) z.1
  ∑ i, if z.1 i then 0 else f z.1 (R z.2.1) (R (update z.2.1 i z.2.2))

def drawInfo := drawCost L D init P (fun _ => coinInfo)

def drawLoss := drawCost L D init P (fun m =>
  coinLoss (hiddenSector (fun u => u.bind (workSector D P)) m))

theorem drawInfo_mean (m : Fin N → Bool) :
    (𝔼 G, 𝔼 y, drawInfo L D init P (m,G,y)) = infoAt L D init P m := by
  simp only [drawInfo, drawCost, infoAt, visibleInfo, partnerInfo, expect_sum_comm]
  exact sum_congr rfl fun i _ => by cases hm : m i <;> simp

theorem drawLoss_mean (m : Fin N → Bool) :
    (𝔼 G, 𝔼 y, drawLoss L D init P (m,G,y)) = lossAt L D init P m := by
  simp only [drawLoss, drawCost, lossAt, visibleLoss, Sampling.visibleCost, partnerLoss,
    expect_sum_comm]
  exact sum_congr rfl fun i _ => by cases hm : m i <;> simp

/-- Early mean estimates and pointwise partner estimates. The distribution
identity permits extra independent randomness in an individual fit. -/
structure Fits (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    (M : ChangeFamily ε T H) (K : ℝ) where
  draw : Fin M.size → Draw N
  distribution : ∀ f : Draw N → ℝ, ∑ a, M.weight a * f (draw a) =
    ∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, f (ω.2.1,G,y)
  record_le : ∑ a, M.weight a * (M.sample a).recordError ≤ H * ε * (ε^3 * T)
  tag_le : ∑ a, M.weight a * (M.sample a).tagError ≤ H * ε^3 / ε
  input : ∀ a, T * (M.sample a).inputChange ≤ K * drawInfo L D init P (draw a)
  mass : ∀ a, (M.sample a).partnerMass ≤ K * drawInfo L D init P (draw a)
  residual : ∀ a, (M.sample a).partnerError ≤ K * (drawLoss L D init P (draw a) + 1)

variable {L D init P} {μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3)}
  {M : ChangeFamily ε T H}

/-- Average (sim1), (energy), (sim2) using the two information budgets. -/
def Fits.changes [NeZero N] (F : Fits L D init P μ M K)
    (hT : 1 ≤ T) (hK : 0 ≤ K) (he : 0 < ε)
    (hH : 64*K*(1+log (2*N)) ≤ H)
    (hi : (∑ ω, μ.weight ω * infoAt L D init P ω.2.1) ≤ 16 * log (2*N) * ε^6 * T)
    (hl : (∑ ω, μ.weight ω * lossAt L D init P ω.2.1) ≤ 48 * log (2*N)) :
    Changes ε T H := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.one_le : 1 ≤ N)
  have hp := log_nonneg (show 1 ≤ 2 * (N:ℝ) by linarith)
  have h1 : K * (16 * log (2*N)) ≤ H := by
    apply le_trans _ hH
    nlinarith only [hK, mul_nonneg hK hp]
  have h2 : K * (48 * log (2*N) + 1) ≤ H := by
    apply le_trans _ hH
    nlinarith only [hK, mul_nonneg hK hp]
  have hw : (∑ a, M.weight a * (K * drawInfo L D init P (F.draw a))) ≤ H * ε^6 * T := by
    simp only [mul_left_comm (M.weight _) K, ← mul_sum, F.distribution (drawInfo L D init P),
      drawInfo_mean]
    apply (mul_le_mul_of_nonneg_left hi hK).trans
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
      (Nat.cast_nonneg T)
  refine { toChangeFamily := M, record_le := F.record_le, tag_le := F.tag_le,
           input_le := ?_, mass_le := ?_, partner_le := ?_ }
  · apply (mul_le_mul_iff_left₀ (by positivity : 0 < (T:ℝ))).mp
    apply le_trans _ hw
    rw [sum_mul]
    refine sum_le_sum fun a _ => ?_
    rw [mul_assoc, mul_comm _ (T:ℝ)]
    exact mul_le_mul_of_nonneg_left (F.input a) (M.nonneg _)
  · exact (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (F.mass a) (M.nonneg _)).trans hw
  · apply (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (F.residual a) (M.nonneg _)).trans
    have hw' : ∑ a, M.weight a = 1 := by
      simpa only [Fintype.expect_const, mul_one, μ.weight_sum] using F.distribution (fun _ => 1)
    simp only [mul_left_comm (M.weight _) K, ← mul_sum]
    simp only [mul_add (M.weight _), mul_one, sum_add_distrib,
      hw', F.distribution (drawLoss L D init P), drawLoss_mean]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hl 1) hK).trans h2

end
end Collision.CubeRoot
