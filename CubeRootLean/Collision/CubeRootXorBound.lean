module

public import Collision.CubeRootDecoded
public import Collision.CubeRootFittedRecords
public import Collision.CubeRootFittedTags
public import Collision.CubeRootVisibleLift
import Mathlib.Tactic

/-! # Optimal-time collision finding with XOR queries

The physical multipliers are constructed for each pair of masks. They
give the two estimates simultaneously. No record, partner or decoding
hypothesis remains in the tradeoff.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Filter Asymptotics Kernel
noncomputable section

namespace Physical
variable {N d k t b : ℕ} [NeZero N]

theorem decodes (L : Block N d k t) (D : Block N d k b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D) {ε : ℝ} (he : 0 < ε) (T : ℕ) :
    Decodes L D init P ε T := by
  apply decodes_of_slice L D init P ε T
  intro F U
  have h (z : DB N) (y : Fin N) :=
    fitted_caps F U L D init P z (ε⁻¹^2) (ε^3*T) (by positivity) (by positivity) y
  exact ⟨fun z y => fitted F U L D init P z (ε⁻¹^2) (ε^3*T) y,
    fun z y => (h z y).2, fun z y => (h z y).1,
    all_records L D init P ε T F U, all_tags L D init P ε T F U⟩
end Physical

section
variable {N T S : ℕ} (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)

theorem has_decoder (hn : 2 ≤ N) : HasDecoder A := by
  let : NeZero N := ⟨by omega⟩
  intro ε he _ _ t L D _ _ P
  exact Physical.decodes L D A.init P he T

theorem xor_fits (hn : 2 ≤ N) (ht : 1 ≤ T) (htn : T ≤ N)
    (hs : 0 < collisionSuccess A) (hx : XorCircuit A.circuit) :
    HasFits A (partnerConstant N) (intervalFactor N) := by
  apply fits_of_record_data A (by omega) ht hx
  exact records_of_early A hn (early_of_decoder A hn ht htn hs (has_decoder A hn))

theorem xor_tradeoff (hn : 2 ≤ N) (ht : 1 ≤ T) (htn : T ≤ N)
    (hs : 0 < collisionSuccess A) (hx : XorCircuit A.circuit) :
    ((N:ℝ) * collisionSuccess A)^9 ≤
      (2048 * intervalFactor N ^ 3)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
  let : NeZero N := ⟨by omega⟩
  have hH : 1 ≤ intervalFactor N := le_trans (by norm_num) (Physical.factor_large hn).1
  apply tradeoff_of_changes A ht hH
  apply changes_of_fits A ht htn (K := partnerConstant N) _ _ (xor_fits A hn ht htn hs hx)
  · unfold partnerConstant
    positivity
  · unfold intervalFactor partnerConstant logBudget
    rw [pow_succ]
    exact le_of_eq (by ring)

end

variable {T S : ℕ → ℕ}
  (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
  {p : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))

include hp success

theorem xor_space_tilde {a : ℕ}
    (time : (fun n => (T n:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a))
    (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 135)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  apply space_tilde_of_decoder alg hp success time xor
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact has_decoder _ hn

theorem xor_tilde (time : TildeTime T) (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit) :
    TildeSpace S ∧ ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  obtain ⟨a,ha⟩ := time
  exact ⟨⟨26*a + 135,xor_space_tilde alg hp success ha xor⟩, query_omega alg hp success⟩

end
end Collision.CubeRoot
