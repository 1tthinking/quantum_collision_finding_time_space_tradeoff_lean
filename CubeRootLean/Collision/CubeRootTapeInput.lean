module

public import Collision.CubeRootCircuit
public import Collision.CubeRootResponse
import Mathlib.Tactic

/-! # Reading inputs and endpoints from the weighted sign tape

Physical runs on different tables may interfere after the columns are
combined. Summing over the three possible tags recovers each input in
the isometric query basis. The endpoint coordinates have no tags.
-/

@[expose] public section
namespace Collision
open Finset Real
open scoped BigOperators
noncomputable section

namespace Circuit

variable {X Y Q B A : Type} [Fintype Q] [Fintype B] {n b : ℕ}

/-- Total prequery cost, with all Kraus outcomes of the interval retained. -/
def slotCost (e : ∀ n, Circuit X Y Q B n → Outcomes B n → Q → ℂ) :
    {n : ℕ} → Circuit X Y Q B n → ℝ
  | _, .start => 0
  | _, .step D _ _ => D.slotCost e + ∑ u, mass (e _ D u)

theorem slotCost_nonneg (D : Circuit X Y Q B n)
    (e : ∀ k, Circuit X Y Q B k → Outcomes B k → Q → ℂ) : 0 ≤ D.slotCost e := by
  induction D with
  | start => exact le_rfl
  | step _ _ _ ih =>
    exact add_nonneg ih (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem forcingEnergy_slots [Fintype X] [DecidableEq X] [Fintype Y]
    {I : Type} [Fintype I] (D : Circuit X Y Q B n) (x : ResponseInput X Y Q B I) :
    D.forcingEnergy x =
      𝔼 G, 𝔼 z, ∑ i, ∑ h, D.slotCost (fun k D' u => x k D' G z i (h,u)) := by
  induction D with
  | start => simp [forcingEnergy, slotCost]
  | step _ _ _ ih =>
    simp only [forcingEnergy, slotCost, ih, Fintype.sum_prod_type, sum_add_distrib,
      expect_add_distrib]

private theorem tagSum_sq (v : Option Bool → ℂ) :
    ‖∑ s, v s‖^2 ≤ 3 * ∑ s, ‖v s‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun s => ‖v s‖)

variable [Fintype A] [Fintype Y] [DecidableEq Y]

private theorem slot_read (D : Circuit X Y Q B n) (O : Query X Y Q) (K : Instrument Q Q B)
    (basis : Fin (n+1) → (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (sign : Fin (n+1) → Q → Y → Bool)
    (iso : ∀ v, mass (basis (Fin.last n) v) = mass v)
    (ok : ∀ (H : X → Y) (w : Q → ℂ) q (y : Option Y), basis (Fin.last n)
      (fun j => if (O.address j).map H = y then w j else 0) q =
      if (O.address q).map H = y then basis (Fin.last n) w q else 0)
    (c : A → ℂ) (v : A → Q → ℂ) (H : A → X → Y) :
    (∑ u, mass (∑ a, c a • D.runSegment (v a) (H a) u)) ≤
      3 * ∑ p : Outcomes B n × Q × Option Bool, ‖∑ a, c a •
        signTape Y Q B (n+1) basis sign ((D.step O K).tape (v a) (H a)) (.inr p)‖^2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [← iso, mass, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_le_sum fun q _ => ?_
  apply le_trans _ (tagSum_sq _)
  apply le_of_eq
  have he : basis (Fin.last n) (∑ a, c a • D.runSegment (v a) (H a) u) q =
      ∑ s, ∑ a, c a • signTape Y Q B (n+1) basis sign
        ((D.step O K).tape (v a) (H a)) (.inr (u,q,s)) := by
    rw [map_sum, Finset.sum_apply]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [map_smul, Pi.smul_apply, ← Finset.smul_sum]
    simp only [D.signTape_last O K basis sign (v a) (H a) (ok _)]
    simp
  rw [he]

variable (D : Circuit X Y Q B n)
    (basis : Fin n → (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (sign : Fin n → Q → Y → Bool)
    (iso : ∀ t v, mass (basis t v) = mass v)
    (basis_ok : ∀ t (H : X → Y) (v : Q → ℂ) q (y : Option Y),
      basis t (fun j => if (D.addressAt t j).map H = y then v j else 0) q =
        if (D.addressAt t q).map H = y then basis t v q else 0)
    (c : A → ℂ) (v : A → Q → ℂ) (H : A → X → Y)

include iso basis_ok

private theorem tape_read (b : ℕ) :
    mass (∑ a, c a • v a) + (3*(b:ℝ))⁻¹ *
        D.slotCost (fun _ D' u => ∑ a, c a • D'.runSegment (v a) (H a) u) ≤
      3 * ∑ i, (tapeScale b i)^2 * ‖∑ a, c a •
        signTape Y Q B n basis sign (D.tape (v a) (H a)) i‖^2 := by
  induction D with
  | start =>
    change mass (∑ a, c a • v a) + _ * 0 ≤
      3 * ∑ q : Q, ((√3)⁻¹)^2 * ‖∑ a, c a • v a q‖^2
    simp only [mass, Finset.sum_apply, Pi.smul_apply, ← Finset.mul_sum, inv_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_zero, add_zero]
    linarith
  | @step k D O K ih =>
    change _ ≤ 3 * ∑ i : TapeRow Bool Q B k ⊕ (Outcomes B k × Q × Option Bool),
      (tapeScale (n := k+1) b i)^2 * ‖∑ a, c a • signTape Y Q B (k+1) basis sign
        ((D.step O K).tape (v a) (H a)) i‖^2
    rw [slotCost, mul_add, ← add_assoc, Fintype.sum_sum_type, mul_add]
    apply add_le_add
    · exact ih (fun t => basis t.castSucc) (fun t => sign t.castSucc)
        (fun t => iso t.castSucc) (fun t => by simpa using basis_ok t.castSucc)
    · have ok := basis_ok (Fin.last k)
      simp only [addressAt_last] at ok
      simp only [tapeScale, inv_pow, sq_sqrt (by positivity : 0 ≤ 3*(b:ℝ)), ← Finset.mul_sum]
      rw [mul_left_comm 3]
      exact mul_le_mul_of_nonneg_left (slot_read D O K basis sign (iso _) ok c v H)
        (by positivity)

omit iso basis_ok in
private theorem norm_scaled_sum (w : A → ℂ) (s : ℝ) :
    ‖∑ a, c a • (s • w a)‖^2 = s^2 * ‖∑ a, c a • w a‖^2 := by
  simp only [smul_comm (c _) s, ← Finset.smul_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The same vector of coefficients and the same tables are used at
each slot and both endpoints, including the zero-length interval. -/
theorem costs_signRows :
    let W := ∑ a, c a • signRows Y Q B n basis sign (D.trajectory (v a) (H a))
    D.slotCost (fun _ D' u => ∑ a, c a • D'.runSegment (v a) (H a) u) ≤
      9 * (n : ℝ) * mass W ∧
    mass (∑ a, c a • v a) + (∑ u, mass (∑ a, c a • D.runSegment (v a) (H a) u)) ≤
      3 * mass W := by
  intro W
  let T := ∑ i, (tapeScale n i)^2 * ‖∑ a, c a •
    signTape Y Q B n basis sign (D.tape (v a) (H a)) i‖^2
  let Yf := ∑ u, mass (∑ a, c a • D.runSegment (v a) (H a) u)
  have hw : mass W = T + (3 : ℝ)⁻¹ * Yf := by
    rw [mass, Fintype.sum_sum_type]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun i _ => ?_
      unfold W
      rw [Finset.sum_apply]
      exact norm_scaled_sum c (fun a =>
        signTape Y Q B n basis sign (D.tape (v a) (H a)) i) (tapeScale n i)
    · unfold Yf
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mass, Finset.mul_sum]
      refine sum_congr rfl fun q _ => ?_
      unfold W
      rw [Finset.sum_apply, Finset.sum_apply]
      have he := norm_scaled_sum c (fun a => D.runSegment (v a) (H a) u q) (√3)⁻¹
      rw [inv_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he
      exact he
  let e := fun n (D' : Circuit X Y Q B n) u => ∑ a, c a • D'.runSegment (v a) (H a) u
  have ht : mass (∑ a, c a • v a) + (3*(n:ℝ))⁻¹ * D.slotCost e ≤ 3 * T :=
    D.tape_read basis sign iso basis_ok c v H n
  have hz : 0 ≤ mass (∑ a, c a • v a) := sum_nonneg fun _ _ => sq_nonneg _
  have hf : 0 ≤ Yf := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hn := D.slotCost_nonneg e
  constructor
  · by_cases h : n = 0
    · subst n
      cases D
      simp [slotCost]
    have hpos : 0 < 3*(n:ℝ) := by positivity
    change D.slotCost e ≤ _
    have h₁ : (3*(n:ℝ))⁻¹ * D.slotCost e ≤ 3 * mass W := by linarith only [ht, hw, hz, hf]
    exact ((inv_mul_le_iff₀ hpos).mp h₁).trans_eq (by ring)
  · change mass (∑ a, c a • v a) + Yf ≤ _
    have he : 0 ≤ (3*(n:ℝ))⁻¹ * D.slotCost e := by positivity
    linarith only [ht, hw, he]

end Circuit

namespace CubeRoot
open Circuit

variable {N d k b : ℕ} {A A' : Type} [Fintype A] [Fintype A']
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) (P : IntervalBasis D)
    (v : A → Fin d → ℂ) (H : A → Fin N → Fin N)
    (v' : A' → Fin d → ℂ) (H' : A' → Fin N → Fin N)

theorem costs_phaseRows (c : A → ℂ) (v : A → Fin d → ℂ) (H : A → Fin N → Fin N) :
    let W := ∑ a, c a • phaseRows D P (D.trajectory (v a) (H a))
    D.slotCost (fun _ D' u => ∑ a, c a • D'.runSegment (v a) (H a) u) ≤
      9 * (b : ℝ) * mass W ∧
    mass (∑ a, c a • v a) + (∑ u, mass (∑ a, c a • D.runSegment (v a) (H a) u)) ≤
      3 * mass W :=
  D.costs_signRows (fun t => (P t).encode) (fun t => (P t).sign)
    (fun t => (P t).iso) (fun t => (P t).sector) c v H

theorem slotCost_phaseRows :
    D.slotCost (fun _ D' u => ∑ a, D'.runSegment (v a) (H a) u) ≤
      9 * (b : ℝ) * mass (∑ a, phaseRows D P (D.trajectory (v a) (H a))) := by
  simpa only [one_smul] using (costs_phaseRows D P (fun _ => 1) v H).1

theorem endpoint_phaseRows :
    mass (∑ a, v a) + (∑ u, mass (∑ a, D.runSegment (v a) (H a) u)) ≤
      3 * mass (∑ a, phaseRows D P (D.trajectory (v a) (H a))) := by
  simpa only [one_smul] using (costs_phaseRows D P (fun _ => 1) v H).2

theorem slotCost_phaseRows_sub :
    D.slotCost (fun _ D' u =>
      (∑ a, D'.runSegment (v a) (H a) u) - ∑ a, D'.runSegment (v' a) (H' a) u) ≤
      9 * (b : ℝ) * mass ((∑ a, phaseRows D P (D.trajectory (v a) (H a))) -
        ∑ a, phaseRows D P (D.trajectory (v' a) (H' a))) := by
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_smul, neg_one_smul,
    sum_neg_distrib, ← sub_eq_add_neg] using
    (costs_phaseRows D P (Sum.elim (fun _ => 1) (fun _ => -1))
      (Sum.elim v v') (Sum.elim H H')).1

theorem endpoint_phaseRows_sub :
    mass ((∑ a, v a) - ∑ a, v' a) + (∑ u, mass
      ((∑ a, D.runSegment (v a) (H a) u) - ∑ a, D.runSegment (v' a) (H' a) u)) ≤
      3 * mass ((∑ a, phaseRows D P (D.trajectory (v a) (H a))) -
        ∑ a, phaseRows D P (D.trajectory (v' a) (H' a))) := by
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_smul, neg_one_smul,
    sum_neg_distrib, ← sub_eq_add_neg] using
    (costs_phaseRows D P (Sum.elim (fun _ => 1) (fun _ => -1))
      (Sum.elim v v') (Sum.elim H H')).2

end CubeRoot
end
end Collision
