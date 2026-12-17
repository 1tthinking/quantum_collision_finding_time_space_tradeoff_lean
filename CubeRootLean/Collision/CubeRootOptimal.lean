module

public import Collision.CubeRootRecords
import Mathlib.Tactic

/-! # Independent polylogarithmic budgets

The numerical implication applies to arbitrary algorithm families.
The interval reduction uses sign bases and the two explicit requirements
on records. The simultaneous partner construction has no remaining
hypothesis in this reduction.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Asymptotics Filter Kernel
noncomputable section

/-- Time at most a cube root times a fixed polylogarithm. -/
def TildeTime (T : ℕ → ℕ) : Prop :=
  ∃ a : ℕ, (fun n => (T n : ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a)

/-- Space at least a cube root divided by a fixed polylogarithm. -/
def TildeSpace (S : ℕ → ℕ) : Prop :=
  ∃ b : ℕ, (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ b) =O[atTop]
    (fun n => (S n:ℝ))

/-- A sufficient size of the constant in the interval estimates. -/
def intervalFactor (n : ℕ) := 64 * (10:ℝ)^9 * logBudget n ^ (4+1)

section
variable {N S T : ℕ} (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)

/-- What remains to prove for the recorded columns. Only the small-ε
regime and full intervals that actually occur are needed. -/
def HasRecords : Prop :=
  let b := ⌈√(T:ℝ)⌉₊
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ε^9 * T = (S:ℝ) + b →
    ∀ {t : ℕ} (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
      (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b),
      t + b ≤ T → IsPrefix A.circuit (L.append D) →
      ∀ P : IntervalBasis D, ∀ μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3),
        ∃ r : RecordData L D A.init P μ T (intervalFactor N), r.Physical

theorem fits_of_record_data (hn : 1 ≤ N) (ht : 1 ≤ T)
    (xor : XorCircuit A.circuit) (h : HasRecords A) :
    HasFits A (partnerConstant N) (intervalFactor N) := by
  intro ε he he' heq t L D hb hpre
  obtain ⟨P⟩ := xor_interval_basis A xor L D hpre
  refine ⟨P,fun μ => ?_⟩
  obtain ⟨r,phys⟩ := h ε he he' heq L D hb hpre P μ
  have hl := logBudget_one hn
  have hl' := zero_lt_one.trans_le hl
  have hH : partnerConstant N ≤ intervalFactor N := by
    unfold partnerConstant intervalFactor
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hl (by decide))
      (by positivity) (by norm_num)
  exact r.fits ht hn hH phys

end

variable {T S : ℕ → ℕ}
  (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
  {p : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))

include hp success

/-- Tilde notation for the implication from the tradeoff of Kewen/right.tex. -/
theorem tilde_of_paper (time : TildeTime T)
    (tradeoff : ∃ (C : ℝ) (d : ℕ), 1 ≤ C ∧ ∀ᶠ n in atTop, T n ≤ n →
      (n:ℝ) * collisionSuccess (alg n) ≤ C * logBudget n ^ d *
        (1 + epsilon (S n) (T n) * (T n:ℝ)^3)) :
    TildeSpace S ∧ ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  obtain ⟨a,ha⟩ := time
  obtain ⟨C,d,hc,h⟩ := tradeoff
  exact ⟨⟨26*a+9*d,space_tilde_of_paper alg hp success ha hc d h⟩,query_omega alg hp success⟩

/-- Directly accept the paper's implicit constant and a power of log (2n).
The additive one in the success estimate is retained. -/
theorem tilde_of_success_bound (time : TildeTime T)
    (bound : ∃ d : ℕ, (fun n : ℕ => (n:ℝ) * collisionSuccess (alg n)) =O[atTop]
      (fun n : ℕ => log (2 * (n:ℝ)) ^ d *
        (1 + epsilon (S n) (T n) * (T n:ℝ)^3))) :
    TildeSpace S ∧ ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  obtain ⟨d,hd⟩ := bound
  obtain ⟨C,hC,h⟩ := isBigO_iff'.mp hd
  apply tilde_of_paper alg hp success time
  refine ⟨max C 1,d,le_max_right _ _,?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_queries alg hp success, h]
    with n hn ht hb
  intro _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_nonneg (show 1 ≤ 2 * (n:ℝ) by linarith)
  have he := (epsilon_spec (S n) (T n) ht).1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ log (2 * (n:ℝ)) ^ d *
    (1 + epsilon (S n) (T n) * (T n:ℝ)^3)), ← mul_assoc] at hb
  apply ((le_abs_self _).trans hb).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
    (pow_le_pow_left₀ hl (le_add_of_nonneg_left zero_le_one) d)
    (by positivity) (by positivity)) (by positivity)

/-- All visible partners are handled by Kernel.partners. The remaining
record construction and physical comparison are explicit in HasRecords. -/
theorem space_tilde_of_records {a : ℕ}
    (time : (fun n => (T n:ℝ)) =O[atTop]
      (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) * logBudget n ^ a))
    (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit)
    (records : ∀ᶠ n in atTop, HasRecords (alg n)) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ) / logBudget n ^ (26*a + 135)) =O[atTop]
      (fun n => (S n:ℝ)) := by
  apply space_tilde_of_fits alg hp success time (by norm_num : (1:ℝ) ≤ 10^9) 4
  filter_upwards [eventually_ge_atTop 1, eventually_queries alg hp success, xor, records]
    with n hn ht hx hr
  exact fits_of_record_data (alg n) hn ht hx hr

theorem tilde_of_records (time : TildeTime T)
    (xor : ∀ᶠ n in atTop, XorCircuit (alg n).circuit)
    (records : ∀ᶠ n in atTop, HasRecords (alg n)) :
    TildeSpace S ∧ ((fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (T n:ℝ))) := by
  obtain ⟨a,ha⟩ := time
  exact ⟨⟨26*a + 135,space_tilde_of_records alg hp success ha xor records⟩,
    query_omega alg hp success⟩

end
end Collision.CubeRoot
