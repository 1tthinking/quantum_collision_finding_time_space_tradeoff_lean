module

public import Collision.CubeRootTrajectorySign
public import Collision.CubeRootEarlyChoice
public import Collision.CubeRootSectorRefit
import Mathlib.Tactic

/-! # The remaining change of column coordinates

All terms on the right are explicit costs in the recording basis. The
two inequalities below concern a fixed choice of hidden and sampled
addresses, before averaging either mask. They carry no information
estimates or asymptotic hypotheses.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Real Matrix LocalFit Sampling PartialCompression
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ}
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (ε : ℝ) (T : ℕ)

def recordCharge (F U : Fin N → Bool) :=
  let A := Records.trajectoryPrefix L D init P
  (∑ z, (Records.mixtureReveal A F z).fitError (ε⁻¹^2) (ε^3*T) U) +
    ∑ E : Database (Fin N) (Fin N),
      (∑ h, ∑ r, ‖A F r (E,h)‖^2) * Records.nSample ((U,F),E)

def tagCharge (F U : Fin N → Bool) :=
  ∑ z, Records.signChange L D init P (ε⁻¹^2) (ε^3*T) F z U

/-- The deterministic decoding statement. For each pair of masks use
the same physical right multipliers for both errors. -/
def Decodes : Prop :=
  ∀ F U : Fin N → Bool,
    ∃ R : Table N → Fin N → Fin N → PlainMultiplier N k t,
    (∀ G y, RightCap (R G y) (3 * ε⁻¹^2 * (ε^3*T))) ∧
    (∀ G y, SingleCap (R G y) (3 * ε⁻¹^2)) ∧
    (𝔼 G, 𝔼 y, ∑ i, hs (plainTarget L D init P (F,G,y) i -
      plainX L D init P (F,G,y) * R G y i)) ≤ 2 * recordCharge L D init P ε T F U ∧
    (𝔼 G, 𝔼 y, ∑ i, hs (Projectors.P (plainSector D P (F,G,y)) readAddr
      (plainWrong D P (F,G,y)) i (plainX L D init P (F,G,y) * R G y i))) ≤
        2 * tagCharge L D init P ε T F U

theorem mean_charge (ρ : ℝ) (U : Fin N → Bool) :
    mean (fun F => recordCharge L D init P ε T F U) ρ =
      Records.mixtureFitError (Records.trajectoryPrefix L D init P) ρ (ε⁻¹^2) (ε^3*T) U +
      Records.mixtureSampledMass (Records.trajectoryPrefix L D init P) ρ U := by
  simp only [mean, recordCharge, Records.mixtureFitError, Records.mixtureSampledMass,
    mul_add, sum_add_distrib]

theorem factor_large (hn : 2 ≤ N) :
    3 ≤ intervalFactor N ∧ 30000 * log (2*N) ≤ intervalFactor N := by
  have hh := logBudget_one (by omega : 1 ≤ N)
  have h₅ : logBudget N ^ 1 ≤ logBudget N ^ (4+1) :=
    pow_le_pow_right₀ hh (by decide)
  rw [pow_one] at h₅
  unfold intervalFactor
  unfold logBudget at *
  constructor <;> linarith

theorem rate_lower {S T : ℕ} {ε : ℝ} (hb : 1 ≤ b) (htn : T ≤ N) (he : 0 < ε)
    (he' : ε < 1/2) (hscale : ε^9 * T = (S:ℝ) + b) :
    1/(N:ℝ) ≤ ε^3 := by
  have ht : 1 ≤ ε^9 * (T:ℝ) :=
    hscale.symm ▸ le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hb)
  have ht' : 0 < (T:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le ht) (by positivity)
  have hn : (T:ℝ) ≤ (N:ℝ) := by exact_mod_cast htn
  exact (div_le_iff₀ (ht'.trans_le hn)).mpr (ht.trans
    (mul_le_mul (pow_le_pow_of_le_one he.le (by linarith) (by decide)) hn
      (by positivity) (by positivity)))

end
end Collision.CubeRoot.Physical
