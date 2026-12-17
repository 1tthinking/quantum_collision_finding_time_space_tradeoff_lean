module

public import Collision.CubeRootLoss
public import Collision.CubeRootSector
public import Collision.CubeRootFlag
import Mathlib.Tactic

/-! # Both information estimates for a query interval

Specialize the common sampling law to normalized trajectory matrices.
The two costs are respectively the expectations of χ*/2 and d*/2
in (budget) of Kewen/right.tex. Non-pooled sectors carry an address
and any auxiliary tag, with the number of such pairs at most 4 N³.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Sampling
open scoped BigOperators ComplexOrder
noncomputable section

variable {N d k b S : ℕ} [NeZero N] {J R U : Type} [Fintype J] [Fintype R]
  [DecidableEq R] [Fintype U] [DecidableEq U]

theorem sector_budget (M : (Fin N → Fin N) → Matrix R R ℂ)
    (hp : ∀ H, (M H).PosSemidef) (ht : ∀ H, (M H).trace = 1)
    {A : ℝ} (hA : 0 < A) (ha : ∀ m, hiddenEntropy M m ≤ A)
    (a : R → Option (Fin N × U)) (hu : Fintype.card (Fin N × U) ≤ 4*N^3)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) (hrN : 1/(N:ℝ) ≤ 4*r) :
    ∃ L : MaskLaw (Fin N) (Fin 1) (Fin 1) r,
      (∑ ω, L.weight ω * visibleInfo M ω.2.1) ≤
        2*A/r ∧
      (∑ ω, L.weight ω * visibleLoss M (hiddenSector a) ω.2.1) ≤ 48 * log (2 * N) := by
  have hn : 1 ≤ N := NeZero.one_le
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hl := log_pos (show 1 < 2 * (N:ℝ) by linarith)
  rw [show 48 * log (2 * (N:ℝ)) = 2 * (24 * log (2 * N)) by ring]
  apply joint_information M hp ht (hiddenSector a) (fun h => hiddenSector_refines a h)
    hr hr' hA (by positivity) ha
  · have h := expect_le (s := univ) univ_nonempty (fun H _ =>
      sector_entropy a (hp H) (ht H) hn hu hr hr' hrN)
    simp only [mean, sectorBound, expect_sum_comm, ← mul_expect] at h ⊢
    exact h

/-- One sampling distribution controls both terms, including a logarithmic
bound on the loss independent of the dimension of the computation. -/
theorem trajectory_budget
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) (hd : d ≤ 2^S)
    (v : (Fin N → Fin N) → J → Fin d → ℂ)
    (F : (Circuit.TrajectoryRow (Fin N) (Fin d) (Fin k) b → ℂ) →ₗ[ℂ] (R → ℂ))
    (a : R → Option (Fin N × U)) (hu : Fintype.card (Fin N × U) ≤ 4*N^3)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) (hrN : 1/(N:ℝ) ≤ 4*r) :
    let V := fun G => D.trajectoryMatrix (v G) (fun _ => G) F
    let M := fun G => V G * (V G).conjTranspose
    (∀ G, (M G).trace = 1) →
    ∃ L : MaskLaw (Fin N) (Fin 1) (Fin 1) r,
      (∑ ω, L.weight ω * visibleInfo M ω.2.1) ≤
        2 * (S * log 2 + b * log ((N:ℝ)^2 + 1) + 1) / r ∧
      (∑ ω, L.weight ω * visibleLoss M (hiddenSector a) ω.2.1) ≤ 48 * log (2 * N) := by
  intro V M ht
  have hp : ∀ H, (M H).PosSemidef := fun _ => Matrix.posSemidef_self_mul_conjTranspose _
  have hl' := log_nonneg (show 1 ≤ (N:ℝ)^2 + 1 by nlinarith [sq_nonneg (N:ℝ)])
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  refine sector_budget M hp ht (by positivity) ?_ a hu hr hr' hrN
  have ht' (H) : (M H).trace.re ≤ 1 := by rw [ht]; exact le_rfl
  exact fun m => expect_le univ_nonempty fun H _ => trajectory_entropy D hd v F m H ht'

set_option maxHeartbeats 600000 in
/-- The same estimates for a trace-decreasing computation. The extra
row is a single failure outcome, pooled with the unmeasured rows. -/
theorem flagged_budget
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) (hd : d ≤ 2^S)
    (v : (Fin N → Fin N) → J → Fin d → ℂ)
    (F : (Circuit.TrajectoryRow (Fin N) (Fin d) (Fin k) b → ℂ) →ₗ[ℂ] (R → ℂ))
    (a : R → Option (Fin N × U)) (hu : Fintype.card (Fin N × U) ≤ 4*N^3)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4) (hrN : 1/(N:ℝ) ≤ 4*r) :
    let V := fun G => D.trajectoryMatrix (v G) (fun _ => G) F
    let M := fun G => V G * (V G).conjTranspose
    (∀ G, (M G).trace.re ≤ 1) →
    ∃ L : MaskLaw (Fin N) (Fin 1) (Fin 1) r,
      (∑ ω, L.weight ω * visibleInfo (fun G => withFailure (M G)) ω.2.1) ≤
        2 * (S * log 2 + b * log ((N:ℝ)^2 + 1) + 2) / r ∧
      (∑ ω, L.weight ω * visibleLoss (fun G => withFailure (M G))
        (hiddenSector (fun u => u.bind a)) ω.2.1) ≤ 48 * log (2 * N) := by
  intro V M ht
  have hp : ∀ H, (M H).PosSemidef := fun _ => Matrix.posSemidef_self_mul_conjTranspose _
  have hl' := log_nonneg (show 1 ≤ (N:ℝ)^2 + 1 by nlinarith [sq_nonneg (N:ℝ)])
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  refine sector_budget (A := S * log 2 + b * log ((N:ℝ)^2 + 1) + 2)
    (fun G => withFailure (M G)) (fun G => withFailure_pos (hp G) (ht G))
    (fun G => withFailure_trace _) (by positivity) ?_ (fun u : Option R => u.bind a) hu hr hr' hrN
  intro m
  refine expect_le univ_nonempty fun H _ => ?_
  have hf : mixed (fun G => withFailure (M G)) m H = withFailure (mixed M m H) :=
    withFailure_expect (fun G : Fin N → Fin N => M (fun i => if m i then G i else H i))
  rw [hf]
  apply (withFailure_entropy (mixed_pos hp m H) (mixed_trace ht m H)).trans
  have hs : entropy (mixed M m H) ≤ _ := trajectory_entropy D hd v F m H ht
  linarith only [hs]

end
end Collision.CubeRoot
