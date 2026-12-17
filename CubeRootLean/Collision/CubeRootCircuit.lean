module

public import Collision.CubeRootBudget
public import Collision.CubeRootSignTape
public import Collision.CubeRootXor
public import Collision.CubeRootParameters
import Mathlib.Tactic

/-! # The two information budgets on an executed circuit

The query rows are labelled by address, time, frequency and sign. Pool skips,
endpoints and the failure flag. Only the current address label is read,
so the number of sectors is independent of the size of a branch history.
-/

@[expose] public section
namespace Collision.CubeRoot
open Circuit Finset Real
open scoped BigOperators Classical ComplexOrder
noncomputable section

variable {N d k t b S T : ℕ}
  (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
  (init : Fin k → Fin d → ℂ)

abbrev WorkRow (d k b : ℕ) := TrajectoryRow Bool (Fin d) (Fin k) b

/-- The Walsh sign representation is available for XOR queries via
`xorBasisFin`. We need no representation of the prefix before the cut. -/
abbrev IntervalBasis := ∀ u, PhaseBasis (D.queryAt u) (2*N)

variable (P : IntervalBasis D)

/-- The time and coordinate of an active query. Endpoints and skips
do not have a sector label. -/
def tapeSlot : {n : ℕ} → TapeRow Bool (Fin d) (Fin k) n → Option (Fin n × Fin d × Bool)
  | 0, _ => none
  | _+1, .inl j => (tapeSlot j).map fun (i,q,y) => (i.castSucc,q,y)
  | n+1, .inr (_,q,y) => y.map fun s => (Fin.last n,q,s)

def workSector : WorkRow d k b → Option (Fin N × Fin b × Fin (2*N) × Bool)
  | .inr _ => none
  | .inl row => do
    let (u,q,s) ← tapeSlot row
    let i ← D.addressAt u q
    return (i,u,(P u).frequency q,s)

def phaseRows :=
  signRows (Fin N) (Fin d) (Fin k) b (fun u => (P u).encode) (fun u => (P u).sign)

/-- Tagged trajectory state conditioned on the full oracle, with the
weight missing from unreported outcomes in its own one-dimensional block. -/
def message (G : Fin N → Fin N) :
    Matrix (Option (WorkRow d k b)) (Option (WorkRow d k b)) ℂ :=
  let A := D.trajectoryMatrix (L.run init G) (fun _ => G)
    (phaseRows D P)
  withFailure (A * A.conjTranspose)

theorem message_trace (G : Fin N → Fin N) : (message L D init P G).trace = 1 :=
  withFailure_trace _

theorem message_pos (hi : ∑ j, mass (init j) ≤ 1) (G : Fin N → Fin N) :
    (message L D init P G).PosSemidef :=
  withFailure_pos (Matrix.posSemidef_self_mul_conjTranspose _)
    (D.signRows_trace (fun u => (P u).encode) (fun u => (P u).sign)
      (fun u => (P u).iso) (fun u => (P u).sector) _ ((L.run_mass_le init G).trans hi) G)

/-- Half of the expected sum χ* over the visible partners. -/
def infoAt (m : Fin N → Bool) := visibleInfo (message L D init P) m

/-- Half of the expected loss d* when the hidden sectors are read. -/
def lossAt (m : Fin N → Bool) :=
  visibleLoss (message L D init P) (hiddenSector (fun u => u.bind (workSector D P))) m

/-- The two estimates (budget), at the parameters of (target). They hold
for the same law, with no hypotheses about the two changes of state. -/
theorem circuit_budget [NeZero N]
    (hd : d ≤ 2^S) (hi : ∑ j, mass (init j) ≤ 1)
    (hb : 1 ≤ b) (hend : t+b ≤ T) (htn : T ≤ N)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) (hscale : ε^9*T = (S:ℝ) + b) :
    ∃ μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3),
      (∑ ω, μ.weight ω * infoAt L D init P ω.2.1) ≤ 16 * log (2*N) * ε^6 * T ∧
      (∑ ω, μ.weight ω * lossAt L D init P ω.2.1) ≤ 48 * log (2*N) := by
  obtain ⟨hr,hr',hrN,h⟩ := budget_parameters (by omega : 1 ≤ T) htn hb he he' hscale
  have hu : Fintype.card (Fin N × Fin b × Fin (2*N) × Bool) ≤ 4*N^3 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    calc
      _ ≤ N * (N * (2*N * 2)) := by gcongr; omega
      _ = 4*N^3 := by ring
  have hv (G : Fin N → Fin N) := D.signRows_trace (fun u => (P u).encode) (fun u => (P u).sign)
      (fun u => (P u).iso) (fun u => (P u).sector) _ ((L.run_mass_le init G).trans hi) G
  obtain ⟨μ,h₁,h₂⟩ := flagged_budget D hd (fun G => L.run init G)
    (phaseRows D P) (workSector D P) hu hr hr' hrN hv
  exact ⟨μ,h₁.trans h,h₂⟩

end
end Collision.CubeRoot
