module

public import Collision.CubeRootXorInterval
public import Collision.CubeRootPrefixBudget
public import Collision.CubeRootTradeoff
import Mathlib.Tactic

/-! # Unconditional estimates at a cut of an algorithm

These bounds have no fitted-map or tradeoff hypothesis. The first
uses an executed prefix. The second uses the tagged interval message
of an XOR circuit. The two estimates still need a common construction
on physical trajectories to give a space lower bound.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix LocalFit Real Records
open scoped BigOperators Classical
noncomputable section

variable {N S T t b : ℕ} [NeZero N]
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
    (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b)

/-- The old-record fit on an executed prefix, at the scale of (earlyeq).
The prefix need only have the prescribed work dimension and length. -/
theorem algorithm_prefix_fit (hT : 1 ≤ T) (ht : t ≤ T+1)
    {ρ : ℝ} (he' : epsilon S T ≤ 1/2) (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*(epsilon S T)^3) :
    let ε := epsilon S T
    let m := ε^3 * T
    sampleCost ε (sampleFitError L A.init ρ (ε⁻¹^2) m) ≤
      8200 * (1 + log (2*N)) * (ε*m) := by
  intro ε m
  obtain ⟨he, h₉, _⟩ := epsilon_spec S T hT
  change 0 < ε at he
  change ε^9 * T = _ at h₉
  change ε ≤ 1/2 at he'
  have hb : (1:ℝ) ≤ ⌈√(T:ℝ)⌉₊ := by
    exact_mod_cast (Nat.ceil_pos.mpr (by positivity : 0 < √(T:ℝ)))
  have ht' : 1 ≤ ε^9 * T := by rw [h₉]; exact hb.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨e⟩ := A.address_register hT
  let _ : Nonempty (Fin A.dim) := ⟨e 0⟩
  have hdim : log (Fintype.card (Fin A.dim)) ≤ (S:ℝ) := by
    have hpos : 0 < (Fintype.card (Fin A.dim) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hs : (Fintype.card (Fin A.dim) : ℝ) ≤ (2:ℝ)^S := by
      rw [Fintype.card_fin]
      exact_mod_cast A.space
    apply (log_le_log hpos hs).trans
    rw [log_pow]
    exact mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hle : log (Fintype.card (Fin A.dim)) / ε ≤ ε * m := by
    rw [div_le_iff₀ he]
    calc
      _ ≤ ε^9 * T := hdim.trans (by rw [h₉]; exact le_add_of_nonneg_right (by positivity))
      _ ≤ ε^5 * T := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one he.le
        (by linarith only [he']) (by decide)) (Nat.cast_nonneg _)
      _ = _ := by unfold m; ring
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.one_le : 1 ≤ N)
  have hl : 0 ≤ log (2*N) := log_nonneg (by linarith only [hn])
  apply (prefix_fit_budget L A.init rfl A.init_mass ht he he' ht' (rfl : m = ε^3*T)
    hr hr').trans
  rw [Fintype.card_fin (n := N)]
  have hm : 0 ≤ ε*m := by unfold m; positivity
  linarith only [hle,hm,mul_nonneg hl hm]

/-- One common mask law for the change energy and the error of the
sector approximation on the actual tagged message. The joint cap
on the partner maps is not part of this conclusion. -/
theorem xor_partner_estimates (hx : XorCircuit A.circuit)
    (hp : IsPrefix A.circuit (L.append D)) (hb : 1 ≤ b) (hend : t+b ≤ T) (htn : T ≤ N)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) (hscale : ε^9*T = (S:ℝ) + b) :
    ∃ (P : IntervalBasis D)
      (F : (Fin N → Bool) → Table N → Matrix (Row A.dim A.branches b) (Row A.dim A.branches b) ℂ),
      (∀ m, Purifies L D A.init P m (F m)) ∧
      let W := fun (w : Collision.CubeRoot.Draw N) (i : Fin N) =>
        fullChange (F w.1 w.2.1) (changed w (F w.1) i) * F w.1 w.2.1
      let V := fun (w : Collision.CubeRoot.Draw N) (i : Fin N) =>
        sectorChange (sectorAt D P w.1) (F w.1 w.2.1) (changed w (F w.1) i)
      ∃ μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3),
        (∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, ∑ i, hs (W (ω.2.1,G,y) i)) ≤
          576 * Real.log (2*N) * ε^6 * T ∧
        (∑ ω, μ.weight ω * 𝔼 G, 𝔼 y, ∑ i, hs (W (ω.2.1,G,y) i -
          V (ω.2.1,G,y) i * F ω.2.1 G)) ≤ 1728 * Real.log (2*N) := by
  obtain ⟨P⟩ := xor_interval_basis A hx L D hp
  choose F hf using exists_purification L D A.init P A.init_mass
  exact ⟨P,F,hf,circuit_partner_budget L D A.init P A.space A.init_mass hb hend htn
    he he' hscale F hf⟩

end
end Collision.CubeRoot
