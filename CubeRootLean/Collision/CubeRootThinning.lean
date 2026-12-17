module

public import Collision.CubeRootSampling
import Mathlib.Tactic

/-! # Sampling a larger hidden set before fixing the pinching

First choose a superset F at bias 4r, then retain each of its bits with
probability θ. A potential depending on F can be differentiated with
respect to θ while keeping the pinching fixed. The factor 4r for membership
in F cancels the change of variable from θ to the final mask bias.
-/

@[expose] public section
namespace Collision.CubeRoot.Sampling
open Finset Function
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def thin (F U : X → Bool) : X → Bool := fun i => F i && U i

def visibleCost (z : (X → Bool) → X → ℝ) (D : X → Bool) : ℝ :=
  ∑ k, if D k then 0 else z D k

omit [Fintype X] [DecidableEq X] in
private theorem thin_le (F U : X → Bool) : thin F U ≤ F := by
  intro i
  cases hf : F i <;> simp [thin, hf]

private theorem thin_weight (a q : ℝ) (D : X → Bool) :
    ∑ U, ∑ F, (if thin F U = D then weight q U * weight a F else 0) =
      weight (a*q) D := by
  let f (i : X) (p : Bool × Bool) :=
    if (p.2 && p.1) = D i then
      (if p.1 then q else 1-q) * (if p.2 then a else 1-a) else 0
  have he (i : X) : (∑ p, f i p) = if D i then a*q else 1-a*q := by
    cases h : D i <;> simp [f, h, Fintype.sum_prod_type] <;> ring
  have hw (U F : X → Bool) :
      (if thin F U = D then weight q U * weight a F else 0) = ∏ i, f i (U i, F i) := by
    by_cases h : thin F U = D
    · rw [ite_eq_left h, weight, weight, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi : f i (U i, F i) = 0)).symm
  simp_rw [hw]
  calc
    _ = ∑ p : (X → Bool) × (X → Bool), ∏ i, f i (p.1 i, p.2 i) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ p : X → Bool × Bool, ∏ i, f i (p i) := by
      exact Fintype.sum_equiv
        (Equiv.arrowProdEquivProdArrow X (fun _ => Bool) (fun _ => Bool)).symm _ _ fun _ => rfl
    _ = _ := by rw [← Fintype.prod_sum f]; simp_rw [he]; rfl

/-- Two independent masks intersect to give a product law at the product bias. -/
theorem mean_thin (f : (X → Bool) → ℝ) (a q : ℝ) :
    mean (fun U => mean (fun F => f (thin F U)) a) q = mean f (a*q) := by
  unfold mean
  simp_rw [← thin_weight a q, sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun D U =>
    ∑ F, (if thin F U = D then weight q U * weight a F else 0) * f D)]
  apply sum_congr rfl
  intro U _
  rw [mul_sum, sum_comm]
  exact sum_congr rfl fun F _ => by simp [ite_mul, mul_assoc]

/-- A sample bit has probability a even after conditioning on all other bits. -/
private theorem one_bit (a : ℝ) (k : X) (f : (X → Bool) → ℝ)
    (hf : ∀ F b, f (update F k b) = f F) :
    mean (fun F => if F k then f F else 0) a = a * mean f a := by
  let flip (F : X → Bool) := update F k (!(F k))
  have hf' (F) : flip (flip F) = F := by simp [flip]
  let e : (X → Bool) ≃ (X → Bool) := ⟨flip, flip, hf', hf'⟩
  let g (F : X → Bool) := weight a F * (if F k then f F else 0)
  let h (F : X → Bool) := weight a F * f F
  have step (F : X → Bool) : g F + g (e F) = a * (h F + h (e F)) := by
    let w := ∏ j ∈ univ.erase k, if F j then a else 1-a
    have ww (b : Bool) : weight a (update F k b) = w * (if b then a else 1-a) := by
      rw [weight, ← prod_erase_mul _ _ (mem_univ k), update_self]
      exact congrArg (· * (if b then a else 1-a))
        (prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
    have hw := ww (F k)
    rw [update_eq_self] at hw
    change g F + g (flip F) = a * (h F + h (flip F))
    simp only [g, h, flip, ww, hw, hf, update_self]
    cases F k <;> simp <;> ring
  have hsum := sum_congr (s₁ := univ) rfl (fun F _ => step F)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, e.sum_comp g, e.sum_comp h] at hsum
  change ∑ F, g F = a * ∑ F, h F
  linarith

variable (z : (X → Bool) → X → ℝ) (e : (X → Bool) → (X → Bool) → ℝ)
  (H : (X → Bool) → ℝ) {a q r A : ℝ}

private def potential (a : ℝ) (U : X → Bool) := mean (fun F => e F (thin F U)) a

private theorem potential_bounds (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : ∀ F D, D ≤ F → 0 ≤ e F D ∧ e F D ≤ H F) (U : X → Bool) :
    0 ≤ potential e a U ∧ potential e a U ≤ mean H a := by
  exact ⟨sum_nonneg (fun F _ => mul_nonneg (weight_nonneg ha ha' F)
    (he F _ (thin_le F U)).1), sum_le_sum (fun F _ => mul_le_mul_of_nonneg_left
      (he F _ (thin_le F U)).2 (weight_nonneg ha ha' F))⟩

/-- Differentiating the retention bias at k ignores whether k was retained.
This pays for the cost at k whenever it is visible in the final mask. -/
private theorem bit_charge (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hz : ∀ D k, 0 ≤ z D k)
    (hi : ∀ F D, D ≤ F → ∀ k, F k = true → D k = false → z D k ≤ increment (e F) k D)
    (k : X) (U : X → Bool) :
    a * mean (fun F => if thin F U k then 0 else z (thin F U) k) a ≤
      increment (potential e a) k U := by
  let f (F : X → Bool) := z (update (thin F U) k false) k
  have hf (F : X → Bool) (b) : f (update F k b) = f F := by
    have h : update (thin (update F k b) U) k false = update (thin F U) k false := by
      funext j
      by_cases hj : j = k <;> simp [thin, hj, update_of_ne]
    exact congrArg (fun D => z D k) h
  have hl (F : X → Bool) : (if thin F U k then 0 else z (thin F U) k) ≤ f F := by
    split
    · exact hz _ _
    · rename_i h
      have h' : thin F U k = false := Bool.eq_false_iff.mpr h
      unfold f
      rw [← h', update_eq_self]
  calc
    _ ≤ a * mean f a := mul_le_mul_of_nonneg_left (sum_le_sum fun F _ =>
      mul_le_mul_of_nonneg_left (hl F) (weight_nonneg ha ha' F)) ha
    _ = mean (fun F => if F k then f F else 0) a := (one_bit a k f hf).symm
    _ ≤ _ := by
      unfold increment potential mean
      rw [← sum_sub_distrib]
      refine sum_le_sum fun F _ => ?_
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg ha ha' F)
      cases hk : F k
      · have eq : thin F (update U k true) = thin F (update U k false) := by
          funext j
          by_cases hj : j = k <;> simp [thin, hj, hk, update_of_ne]
        simp [eq, hk]
      · have eq (b : Bool) : thin F (update U k b) = update (thin F U) k b := by
          funext j
          by_cases hj : j = k <;> simp [thin, hj, hk, update_of_ne]
        have hsub : update (thin F U) k false ≤ F := eq false ▸ thin_le F (update U k false)
        simpa only [eq, hk, ite_true, increment, update_idem, f] using
          hi F _ hsub k hk (update_self ..)

private theorem total_charge (ha : 0 ≤ a) (ha' : a ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hz : ∀ D k, 0 ≤ z D k)
    (hi : ∀ F D, D ≤ F → ∀ k, F k = true → D k = false → z D k ≤ increment (e F) k D) :
    a * mean (visibleCost z) (a*q) ≤ ∑ k, mean (increment (potential e a) k) q := by
  have he : mean (visibleCost z) (a*q) =
      ∑ k, mean (fun U => mean (fun F =>
        if thin F U k then 0 else z (thin F U) k) a) q := by
    have thin_k (k : X) := mean_thin (fun D => if D k then 0 else z D k) a q
    simp_rw [thin_k]
    simp only [mean, visibleCost, mul_sum]
    rw [sum_comm]
  rw [he, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mean, mul_sum]
  refine sum_le_sum fun U _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bit_charge z e ha ha' hz hi k U)
    (weight_nonneg hq hq' U)

/-- Integrated bound for the second estimate of (budget). Take `e F D` to
be the decrease of the entropy penalty from its value at the empty mask.
The final integral uses the same bias interval as the first estimate. -/
theorem thinning_interval (hr : 0 < r) (hr' : r ≤ 1/4)
    (hz : ∀ D k, 0 ≤ z D k)
    (he : ∀ F D, D ≤ F → 0 ≤ e F D ∧ e F D ≤ H F)
    (hi : ∀ F D, D ≤ F → ∀ k, F k = true → D k = false → z D k ≤ increment (e F) k D) :
    (∫ t in r..2*r, mean (visibleCost z) t) ≤ mean H (4*r) := by
  let a := 4*r
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by unfold a; linarith
  let f := potential e a
  let g (q : ℝ) := ∑ k, mean (increment f k) q
  have cg : Continuous g := continuous_finsetSum _ fun _ _ => continuous_mean _
  have ig := cg.intervalIntegrable (μ := MeasureTheory.volume) (1/4) (1/2)
  have cf : Continuous (fun q => a * mean (visibleCost z) (a*q)) :=
    continuous_const.mul ((continuous_mean _).comp (continuous_const.mul continuous_id'))
  have hc : (∫ q in (1/4:ℝ)..1/2, a * mean (visibleCost z) (a*q)) ≤
      mean f (1/2) - mean f (1/4) := by
    apply (intervalIntegral.integral_mono_on (by norm_num) (cf.intervalIntegrable _ _) ig
      (fun q hq => total_charge z e ha.le ha' (by linarith [hq.1]) (by linarith [hq.2])
        hz hi)).trans_eq
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => coins f q) ig
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (mean (visibleCost z)) ha.ne',
    smul_eq_mul, mul_inv_cancel_left₀ ha.ne', show a * (1/4) = r by unfold a; ring,
    show a * (1/2) = 2*r by unfold a; ring] at hc
  have hb : ∀ U, 0 ≤ f U ∧ f U ≤ mean H a := potential_bounds e H ha.le ha' he
  exact hc.trans ((sub_le_self _ (mean_bounds f (by norm_num) (by norm_num) hb).1).trans
    (mean_bounds f (by norm_num) (by norm_num) hb).2)

/-- A deterministic choice of the bias suffices for any integrated cost
estimate, including a weighted sum of the two information budgets. -/
theorem exists_law_of_integral (g : (X → Bool) → ℝ) (hr : 0 < r) (hr' : r ≤ 1/4)
    (h : (∫ t in r..2*r, mean g t) ≤ A*r) :
    ∃ L : MaskLaw X (Fin 1) (Fin 1) r, (∑ ω, L.weight ω * g ω.2.1) ≤ A := by
  have hab : r ≤ 2*r := by linarith
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    (continuous_mean g).continuousOn
  let L : MaskLaw X (Fin 1) (Fin 1) r := {
    pos := hr
    small := hr'
    mix := fun _ => 1
    mix_nonneg := fun _ => zero_le_one
    mix_sum := by simp
    rate := fun _ => t
    lower := fun _ => ht.1
    upper := fun _ => ht.2
    aux := fun _ _ _ => 1
    aux_nonneg := fun _ _ _ => zero_le_one
    aux_sum := by simp }
  have hl : (∫ _ in r..2*r, mean g t) ≤ A*r :=
    (intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((continuous_mean g).intervalIntegrable _ _) (fun _ hu => hmin hu)).trans h
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2*r-r = r by ring,
    mul_comm r] at hl
  refine ⟨L, ?_⟩
  rw [mask_mean]
  simpa only [L, Fintype.sum_unique, one_mul] using (mul_le_mul_iff_left₀ hr).mp hl

theorem exists_thinning_law (hr : 0 < r) (hr' : r ≤ 1/4)
    (hz : ∀ D k, 0 ≤ z D k)
    (he : ∀ F D, D ≤ F → 0 ≤ e F D ∧ e F D ≤ H F)
    (hi : ∀ F D, D ≤ F → ∀ k, F k = true → D k = false → z D k ≤ increment (e F) k D)
    (hH : mean H (4*r) ≤ A*r) :
    ∃ L : MaskLaw X (Fin 1) (Fin 1) r, (∑ ω, L.weight ω * visibleCost z ω.2.1) ≤ A :=
  exists_law_of_integral _ hr hr' ((thinning_interval z e H hr hr' hz he hi).trans hH)

end
end Collision.CubeRoot.Sampling
