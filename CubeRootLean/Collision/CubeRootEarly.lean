module

public import Collision.CubeRootPhysicalLink
import Mathlib.Tactic

/-! # Optimal-time space from the old-record estimate alone

The right multipliers act on a fixed explicit set of columns. All
comparisons, changes of purification and visible partner estimates
are supplied by the proof.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Asymptotics Filter
noncomputable section

section
variable {N S T : ℕ} (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)

/-- The two norm bounds and two mean error estimates for the old records
of the full interval, with the actual table and history columns. -/
def HasEarly : Prop :=
  let b := ⌈√(T:ℝ)⌉₊
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ε^9 * T = (S:ℝ) + b →
    ∀ {t : ℕ} (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
      (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b),
      t + b ≤ T → IsPrefix A.circuit (L.append D) →
      ∀ P : IntervalBasis D, ∀ μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3),
        Nonempty (Physical.Early L D A.init P μ T (intervalFactor N))

theorem records_of_early (hn : 2 ≤ N) (he : HasEarly A) : HasRecords A := by
  intro ε hε hε' heq t L D hb hpre P μ
  obtain ⟨e⟩ := he ε hε hε' heq L D hb hpre P μ
  apply e.records_physical hn _ A.init_mass
  unfold intervalFactor
  have hl := one_le_pow₀ (logBudget_one (by omega : 1 ≤ N)) (n := 4+1)
  linarith

end

variable {T S : ℕ → ℕ}
  (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
  {p : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))

include hp success

theorem space_tilde_of_early {a : ℕ}
    (time : (fun n => (T n:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a))
    (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit)
    (early : ∀ᶠ n in atTop, HasEarly (alg n)) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 135)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  apply space_tilde_of_records alg hp success time xor
  filter_upwards [eventually_ge_atTop 2, early] with n hn he
  exact records_of_early (alg n) hn he

theorem tilde_of_early (time : TildeTime T)
    (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit)
    (early : ∀ᶠ n in atTop, HasEarly (alg n)) :
    TildeSpace S ∧ ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  obtain ⟨a,ha⟩ := time
  exact ⟨⟨26*a + 135,space_tilde_of_early alg hp success ha xor early⟩,
    query_omega alg hp success⟩

end
end Collision.CubeRoot
