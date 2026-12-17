module

public import Collision.CubeRootMask
public import Collision.Uniform
import Mathlib.Tactic

/-! # Conditioning on a retained ordered pair

Sample a rate between `r` and `2*r`, then independent mask bits at that
rate. The auxiliary outcome may depend on the whole mask. Conditioning on
one hidden and one visible address changes the distribution of the rate,
but every other address still has inclusion probability at most `2*r`.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
open scoped BigOperators
noncomputable section

abbrev MaskSample (X I U : Type) := I × (X → Bool) × U

/-- A finite mixture of product laws with a conditional auxiliary distribution. -/
structure MaskLaw (X I U : Type) [Fintype I] [Fintype U] (r : ℝ) where
  pos : 0 < r
  small : r ≤ 1/4
  mix : I → ℝ
  mix_nonneg : ∀ i, 0 ≤ mix i
  mix_sum : ∑ i, mix i = 1
  rate : I → ℝ
  lower : ∀ i, r ≤ rate i
  upper : ∀ i, rate i ≤ 2*r
  aux : I → (X → Bool) → U → ℝ
  aux_nonneg : ∀ i m u, 0 ≤ aux i m u
  aux_sum : ∀ i m, ∑ u, aux i m u = 1

namespace MaskLaw
variable {X I U J : Type} [Fintype X] [DecidableEq X] [Fintype I] [Fintype U]
  {r : ℝ} (L : MaskLaw X I U r) (p : AddressPair X)

def coin (i : I) (b : Bool) : ℝ := if b then L.rate i else 1 - L.rate i

def weight (ω : MaskSample X I U) : ℝ :=
  L.mix ω.1 * (∏ x, L.coin ω.1 (ω.2.1 x)) * L.aux ω.1 ω.2.1 ω.2.2

omit [DecidableEq X] in
theorem weight_nonneg (ω : MaskSample X I U) : 0 ≤ L.weight ω := by
  refine mul_nonneg (mul_nonneg (L.mix_nonneg _) (prod_nonneg fun x _ => ?_))
    (L.aux_nonneg ..)
  unfold coin
  split
  · exact L.pos.le.trans (L.lower _)
  · linarith [L.small, L.upper ω.1]

/-- The probability of prescribing any finite collection of mask bits. -/
theorem weight_pin (s : Finset X) (f : X → Bool) :
    (∑ ω, if ∀ x ∈ s, ω.2.1 x = f x then L.weight ω else 0) =
      ∑ i, L.mix i * ∏ x ∈ s, L.coin i (f x) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  let g (x : X) (b : Bool) := if x ∈ s ∧ b ≠ f x then 0 else L.coin i b
  have hg (x : X) : (∑ b, g x b) = if x ∈ s then L.coin i (f x) else 1 := by
    by_cases hx : x ∈ s <;> cases h : f x <;> simp [g, hx, h, coin]
  calc
    _ = L.mix i * ∑ m : X → Bool, ∏ x, g x (m x) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : ∀ x ∈ s, m x = f x
      · have he (x : X) : g x (m x) = L.coin i (m x) :=
          ite_eq_right (fun h => h.2 (hm x h.1))
        simp only [ite_eq_left hm, he, weight, ← mul_sum, aux_sum, mul_one]
      · simp only [hm, ite_false, sum_const_zero]
        push Not at hm
        obtain ⟨x, hx, h⟩ := hm
        rw [prod_eq_zero (i := x) (mem_univ _) (by simp [g, hx, h]), mul_zero]
    _ = _ := by rw [← Fintype.prod_sum g]; simp_rw [hg]; rw [prod_ite_mem, univ_inter]

theorem weight_sum : ∑ ω, L.weight ω = 1 := by
  simpa [L.mix_sum] using L.weight_pin ∅ (fun _ => true)

/-- Probability that the earlier address is hidden and the partner is visible. -/
def retention : ℝ :=
  ∑ ω : MaskSample X I U,
    if ω.2.1 p.left = true ∧ ω.2.1 p.right = false then L.weight ω else 0

theorem retention_eq :
    L.retention p = ∑ i, L.mix i * (L.rate i * (1 - L.rate i)) := by
  simpa [retention, p.distinct, coin] using
    L.weight_pin {p.left, p.right} (fun x => if x = p.right then false else true)

theorem retention_lower : r / 2 ≤ L.retention p := by
  rw [L.retention_eq]
  calc
    _ = ∑ i, L.mix i * (r/2) := by rw [← sum_mul, L.mix_sum, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (L.mix_nonneg i)
      rw [div_eq_mul_one_div]
      exact mul_le_mul (L.lower i) (by linarith [L.small, L.upper i])
        (by norm_num) (L.pos.le.trans (L.lower i))

theorem retention_pos : 0 < L.retention p :=
  lt_of_lt_of_le (half_pos L.pos) (L.retention_lower p)

/-- The full conditional distribution, including the mixture and auxiliary indices. -/
def cond (ω : MaskSample X I U) : ℝ :=
  (if ω.2.1 p.left = true ∧ ω.2.1 p.right = false then L.weight ω else 0) /
    L.retention p

theorem cond_nonneg (ω : MaskSample X I U) : 0 ≤ L.cond p ω := by
  apply div_nonneg _ (L.retention_pos p).le
  split <;> [exact L.weight_nonneg _; exact le_rfl]

theorem cond_sum : ∑ ω, L.cond p ω = 1 := by
  unfold cond
  rw [← sum_div]
  exact div_self (L.retention_pos p).ne'

theorem cond_mul_le (ω : MaskSample X I U) : r/2 * L.cond p ω ≤ L.weight ω := by
  apply (mul_le_mul_of_nonneg_right (L.retention_lower p) (L.cond_nonneg p ω)).trans
  rw [cond, mul_div_cancel₀ _ (L.retention_pos p).ne']
  split <;> [exact le_rfl; exact L.weight_nonneg _]

theorem cond_retained (ω : MaskSample X I U) (h : 0 < L.cond p ω) :
    ω.2.1 p.left = true ∧ ω.2.1 p.right = false := by
  by_contra h'
  simp [cond, h'] at h

/-- The third bit has conditional probability at most `2*r`. This uses
independence given the rate, with no assumption on the auxiliary outcome. -/
theorem cond_inclusion (x : X) (hl : x ≠ p.left) (hr : x ≠ p.right) :
    (∑ ω : MaskSample X I U, if ω.2.1 x then L.cond p ω else 0) ≤ 2*r := by
  have he (ω : MaskSample X I U) :
      (if ω.2.1 x then L.cond p ω else 0) =
        (if ω.2.1 x = true ∧ ω.2.1 p.left = true ∧ ω.2.1 p.right = false
          then L.weight ω else 0) / L.retention p := by
    cases ω.2.1 x <;> simp [cond]
  have hpin :
      (∑ ω : MaskSample X I U,
        if ω.2.1 x = true ∧ ω.2.1 p.left = true ∧ ω.2.1 p.right = false
          then L.weight ω else 0) =
      ∑ i, L.mix i * (L.rate i * (L.rate i * (1 - L.rate i))) := by
    simpa [p.distinct, hl, hr, coin] using
      L.weight_pin {x, p.left, p.right} (fun j => if j = p.right then false else true)
  simp_rw [he]
  rw [← sum_div, div_le_iff₀ (L.retention_pos p), hpin, L.retention_eq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_comm (L.mix i), mul_assoc]
  exact mul_le_mul_of_nonneg_right (L.upper i)
    (mul_nonneg (L.mix_nonneg i) (mul_nonneg (L.pos.le.trans (L.lower i))
      (by linarith [L.upper i, L.small])))

/-- A discrepancy coordinate supported on a hidden address other than
the retained pair satisfies the support hypothesis of `mask_average`. -/
theorem cond_support (e : MaskSample X I U → J → ℂ)
    (hs : ∀ j, ∃ x : X, ∀ ω, 0 < L.cond p ω → e ω j ≠ 0 →
      x ≠ p.left ∧ x ≠ p.right ∧ ω.2.1 x = true) :
    ∀ j, (∑ ω, if e ω j = 0 then 0 else L.cond p ω) ≤ 2*r := by
  intro j
  obtain ⟨x, hx⟩ := hs j
  by_cases h : ∃ ω, 0 < L.cond p ω ∧ e ω j ≠ 0
  · obtain ⟨ω, hw, hj⟩ := h
    obtain ⟨hl, hr, _⟩ := hx ω hw hj
    refine le_trans (sum_le_sum fun v _ => ?_) (L.cond_inclusion p x hl hr)
    rcases (L.cond_nonneg p v).eq_or_lt with h0 | h0
    · simp [← h0]
    by_cases hz : e v j = 0
    · rw [ite_eq_left hz]
      split <;> [exact h0.le; exact le_rfl]
    · simp [hz, (hx v h0 hz).2.2]
  · have he (ω) : (if e ω j = 0 then 0 else L.cond p ω) = 0 := by
      split
      · rfl
      · rename_i hne
        exact le_antisymm (le_of_not_gt fun hw => h ⟨ω, hw, hne⟩) (L.cond_nonneg p ω)
    simp only [he, sum_const_zero]
    exact mul_nonneg (by norm_num) L.pos.le

end MaskLaw
end
end Collision.CubeRoot
