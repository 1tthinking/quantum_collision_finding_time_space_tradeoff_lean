module

public import Collision.CubeRootThinning
import Mathlib.Tactic

/-! # Exceptional records in the old-record sample

After all nonblank records have been fixed, the hidden count is a
binomial sample and the observed count uses an additional thinning.
The estimates below are uniform in both coin biases. They also bound
the expected mass removed by conditioning on a large conditional mean.
-/

@[expose] public section
namespace Collision.CubeRoot.Sampling
open Finset Real
open scoped BigOperators
noncomputable section

variable {X Ω Z : Type} [Fintype X] [DecidableEq X]
  {q ρ θ ε x m : ℝ} {T : ℕ}

/-- Number of fixed records retained by the mask. -/
def recordCount (S : Finset X) (D : X → Bool) : ℕ := (S.filter (fun i => D i)).card

omit [Fintype X] [DecidableEq X] in
theorem recordCount_le (S : Finset X) (D : X → Bool) : recordCount S D ≤ S.card :=
  card_filter_le _ _

/-- The exponential moment with base two, computed by independence. -/
theorem binomial_moment (S : Finset X) (q : ℝ) :
    mean (fun D => (2:ℝ) ^ recordCount S D) q = (1+q)^S.card := by
  let f (i : X) (b : Bool) :=
    (if b then q else 1-q) * (if i ∈ S then (if b then (2:ℝ) else 1) else 1)
  have h (i : X) : (∑ b, f i b) = if i ∈ S then 1+q else 1 := by
    by_cases hi : i ∈ S <;> simp [f, hi]
    ring
  calc
    _ = ∑ D : X → Bool, ∏ i, f i (D i) := by
      refine sum_congr rfl fun D _ => ?_
      simp only [f, weight, prod_mul_distrib, ← prod_filter, prod_const, filter_mem_eq_inter,
        univ_inter, recordCount]
    _ = _ := by rw [← Fintype.prod_sum f]; simp_rw [h]; simp

/-- Markov's inequality applied to `2^B`. -/
theorem binomial_tail (S : Finset X) (x : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    mean (fun D => if x ≤ (recordCount S D : ℝ) then 1 else 0) q ≤
      exp ((S.card : ℝ) * q - x * log 2) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ mean (fun D => (2:ℝ) ^ recordCount S D) q := by
      rw [mean, sum_mul]
      refine sum_le_sum fun D _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg hq hq' D)
      split
      · rename_i he
        change 1 * exp (x * log 2) ≤ (2:ℝ) ^ recordCount S D
        rw [one_mul, ← exp_log (by positivity : (0:ℝ) < 2 ^ recordCount S D), log_pow]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right he (log_nonneg (by norm_num)))
      · rw [zero_mul]; positivity
    _ ≤ _ := by
      rw [binomial_moment, exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [add_one_le_exp q]) _

private theorem exp_absorb {x : ℝ} (hx : 0 ≤ x) (hT : 1 ≤ (T:ℝ)) (ht : (T:ℝ) ≤ x^2) :
    ((T:ℝ)+1) * exp (-x) ≤ 8 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have he : x / 2 ≤ exp (x/2) := by linarith only [add_one_le_exp (x/2)]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ x/2) he 2
  rw [sq (exp _), ← exp_add, add_halves] at hs
  linarith only [hs, ht, hT]

/-- If the mean is at most `3x`, the tail past `8x` costs at most a
constant even when charged the full number of queries. -/
theorem record_tail (S : Finset X) (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x)
    (hmean : (S.card : ℝ)*q ≤ 3*x) (ht : 1 ≤ (T:ℝ)) (hsq : (T:ℝ) ≤ x^2) :
    ((T:ℝ)+1) * mean (fun D => if 8*x ≤ (recordCount S D : ℝ) then 1 else 0) q ≤ 8 := by
  have hl : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  refine le_trans ?_ (exp_absorb hx ht hsq)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (binomial_tail S _ hq hq').trans
  exact exp_le_exp.mpr (by linarith only [hmean, mul_le_mul_of_nonneg_left hl hx])

/-- The two tails at the paper scales `m = ε³ T` and `ε m`. The estimate
`T ≤ (ε m)²` already suffices to absorb the extra factor `T+1`. -/
theorem record_tails (S : Finset X) (hS : S.card ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε) :
    ((T:ℝ)+1) * mean (fun D => if 8*m ≤ (recordCount S D : ℝ) then 1 else 0) ρ ≤ 8 ∧
    ((T:ℝ)+1) * mean (fun U => mean (fun D =>
      if 8*(ε*m) ≤ (recordCount S (thin D U) : ℝ) then 1 else 0) ρ) θ ≤ 8 := by
  have h₉ : ε^9 ≤ 1/2 := (pow_le_of_le_one he.le (by linarith) (by decide : (9:ℕ) ≠ 0)).trans he'
  have hT : 2 ≤ (T:ℝ) := by
    linarith only [hscale, mul_le_mul_of_nonneg_right h₉ (Nat.cast_nonneg T)]
  have hS' : (S.card : ℝ) ≤ (T:ℝ)+1 := by exact_mod_cast hS
  have h₃ : ε^3 ≤ (1/2:ℝ)^3 := pow_le_pow_left₀ he.le he' 3
  have hρ1 : ρ ≤ 1 := by linarith
  have hm' : 0 ≤ m := hm.symm ▸ by positivity
  have hq : (S.card : ℝ)*ρ ≤ 3*m := by
    rw [hm]
    refine (mul_le_mul hS' hρ' hρ (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hT (show 0 ≤ ε^3 by positivity)]
  have hsq : (T:ℝ) ≤ (ε*m)^2 := by
    have h8 : 1 ≤ ε^8*T := hscale.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one he.le (by linarith) (by decide)) (Nat.cast_nonneg _))
    rw [hm]
    linarith only [mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg T)]
  refine ⟨record_tail S hρ hρ1 hm' hq (by linarith) (hsq.trans
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hm' (by linarith)) 2)), ?_⟩
  rw [mean_thin (fun D => if 8*(ε*m) ≤ (recordCount S D : ℝ) then 1 else 0)]
  refine record_tail S (mul_nonneg hρ hθ) ((mul_le_of_le_one_right hρ (by linarith)).trans hρ1)
    (by positivity) ?_ (by linarith) hsq
  rw [← mul_assoc, mul_comm ε, ← mul_assoc]
  exact mul_le_mul hq hθ' hθ (by positivity)

section Conditional
variable [Fintype Ω] [DecidableEq Z]

/-- Mean over a finite fiber, with value zero on null events. -/
def conditionalCount (w n : Ω → ℝ) (data : Ω → Z) (z : Z) : ℝ :=
  (∑ ω with data ω = z, w ω * n ω) / (∑ ω with data ω = z, w ω)

variable [Fintype Z]

/-- On fibers of conditional mean above `16m`, the full mass is
charged to twice the excess above `8m`. The conditioning data are
arbitrary and may include the mask and all public entries. -/
theorem exceptional_conditional (w n : Ω → ℝ) (data : Ω → Z)
    (hw : ∀ ω, 0 ≤ w ω) (hm : 0 ≤ m) :
    ∑ ω, w ω * (if 16*m < conditionalCount w n data (data ω) then n ω else 0) ≤
      2 * ∑ ω, w ω * max (n ω - 8*m) 0 := by
  have hsplit (f : Ω → ℝ) : (∑ ω, f ω) = ∑ z, ∑ ω with data ω = z, f ω := by
    simpa using (sum_fiberwise_eq_sum_filter univ univ data f).symm
  rw [hsplit, hsplit (fun ω => w ω * max (n ω - 8*m) 0), mul_sum]
  refine sum_le_sum fun z _ => ?_
  let S := univ.filter (fun ω => data ω = z)
  by_cases h : 16*m < conditionalCount w n data z
  · have hpos : 0 < ∑ ω ∈ S, w ω := by
      apply lt_of_le_of_ne (sum_nonneg fun ω _ => hw ω)
      intro he
      change 16*m < _ / (∑ ω ∈ S, w ω) at h
      rw [← he, div_zero] at h
      exact (not_lt_of_ge (by positivity : 0 ≤ 16*m)) h
    have hmass := (lt_div_iff₀ hpos).mp h
    have hdiff : (∑ ω ∈ S, w ω * n ω) - (∑ ω ∈ S, w ω) * (8*m) ≤
        ∑ ω ∈ S, w ω * max (n ω - 8*m) 0 := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_le_sum fun ω _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw ω)
    apply le_trans (b := ∑ ω ∈ S, w ω * n ω)
    · refine le_of_eq (sum_congr rfl fun ω hω => ?_)
      rw [(mem_filter.mp hω).2, ite_eq_left h]
    · change 16*m*(∑ ω ∈ S, w ω) < ∑ ω ∈ S, w ω * n ω at hmass
      change _ ≤ 2 * ∑ ω ∈ S, w ω * max (n ω - 8*m) 0
      linarith only [hmass, hdiff]
  · apply le_trans (b := 0)
    · refine le_of_eq (sum_eq_zero fun ω hω => ?_)
      rw [(mem_filter.mp hω).2, ite_eq_right h, mul_zero]
    · exact mul_nonneg (by norm_num) (sum_nonneg fun ω _ =>
        mul_nonneg (hw ω) (le_max_right _ _))

theorem exceptional_mass (w n a : Ω → ℝ) (data : Ω → Z) (hw : ∀ ω, 0 ≤ w ω)
    (hm : 0 ≤ m) (hn : ∀ ω, 0 ≤ n ω) (hmax : ∀ ω, w ω ≠ 0 → n ω ≤ (T : ℝ)+1)
    (hD : ((T:ℝ)+1) * (∑ ω, w ω * (if 8*m ≤ n ω then 1 else 0)) ≤ 8)
    (hA : ((T:ℝ)+1) * (∑ ω, w ω * (if 8*(ε*m) ≤ a ω then 1 else 0)) ≤ 8) :
    ∑ ω, w ω * (if 8*(ε*m) < a ω ∨ 16*m < conditionalCount w n data (data ω)
      then n ω else 0) ≤ 24 := by
  have htail : (∑ ω, w ω * max (n ω - 8*m) 0) ≤ 8 := by
    apply le_trans _ hD
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases hz : w ω = 0
    · simp [hz]
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    split
    · rw [mul_one]
      exact max_le ((sub_le_self _ (by positivity)).trans (hmax ω hz)) (by positivity)
    · rename_i he
      rw [mul_zero]
      exact max_le (sub_nonpos.mpr (le_of_not_ge he)) le_rfl
  have hcond := (exceptional_conditional w n data hw hm).trans
    (mul_le_mul_of_nonneg_left htail (by norm_num))
  apply le_trans _ ((add_le_add hA hcond).trans_eq (by norm_num : (8:ℝ) + 2*8 = 24))
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm ((T:ℝ)+1) (w ω), ← mul_add]
  by_cases hz : w ω = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (hw ω)
  have hp := hn ω
  have hb := hmax ω hz
  split_ifs <;> simp only [mul_zero, mul_one, add_zero, zero_add] <;> grind

end Conditional

section Draws
variable [Fintype Ω] [Fintype Z] [DecidableEq Z]

abbrev RecordDraw (Ω X : Type) := Ω × (X → Bool) × (X → Bool)

/-- A full record outcome, then the independent sample coins and mask. -/
def recordWeight (w : Ω → ℝ) (ρ θ : ℝ) (z : RecordDraw Ω X) : ℝ :=
  w z.1 * (weight θ z.2.1 * weight ρ z.2.2)

def hiddenCount (S : Ω → Finset X) (z : RecordDraw Ω X) : ℝ :=
  recordCount (S z.1) z.2.2

def observedCount (S : Ω → Finset X) (z : RecordDraw Ω X) : ℝ :=
  recordCount (S z.1) (thin z.2.2 z.2.1)

private theorem record_sum (w : Ω → ℝ) (ρ θ : ℝ) (f : RecordDraw Ω X → ℝ) :
    ∑ z, recordWeight w ρ θ z * f z =
      ∑ ω, w ω * mean (fun U => mean (fun D => f (ω,U,D)) ρ) θ := by
  simp only [Fintype.sum_prod_type, recordWeight, mean, mul_sum, mul_assoc]

private theorem tail_sum_le (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω ≤ 1)
    (f : RecordDraw Ω X → ℝ)
    (h : ∀ ω, ((T:ℝ)+1)*mean (fun U => mean (fun D => f (ω,U,D)) ρ) θ ≤ 8) :
    ((T:ℝ)+1) * ∑ z, recordWeight w ρ θ z * f z ≤ 8 := by
  rw [record_sum, mul_sum]
  apply le_trans (b := ∑ ω, w ω * 8)
  · refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm ((T:ℝ)+1) (w ω)]
    exact mul_le_mul_of_nonneg_left (h ω) (hw ω)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by norm_num) hw'

/-- Discarding samples with too many observed records or excessive
conditional expected count costs at most 24 units of record mass.
The initial weights may be subnormalized. -/
theorem record_exceptional_mass (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω ≤ 1)
    (S : Ω → Finset X) (hS : ∀ ω, (S ω).card ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 2*ε^3) (hθ : 0 ≤ θ) (hθ' : θ ≤ ε)
    (data : RecordDraw Ω X → Z) :
    ∑ z, recordWeight w ρ θ z *
      (if 8*(ε*m) < observedCount S z ∨
        16*m < conditionalCount (recordWeight w ρ θ) (hiddenCount S) data (data z)
       then hiddenCount S z else 0) ≤ 24 := by
  have hρ1 : ρ ≤ 1 :=
    hρ'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le he' 3)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num))
  have hθ1 : θ ≤ 1 := by linarith
  have ht (ω : Ω) := record_tails (S ω) (hS ω) he he' hscale hm hρ hρ' hθ hθ'
  apply exceptional_mass (T := T) (recordWeight w ρ θ) (hiddenCount S) (observedCount S) data
  · exact fun z => mul_nonneg (hw z.1)
      (mul_nonneg (weight_nonneg hθ hθ1 _) (weight_nonneg hρ hρ1 _))
  · rw [hm]; positivity
  · intro z; unfold hiddenCount; positivity
  · intro z _
    unfold hiddenCount
    exact_mod_cast (recordCount_le (S z.1) z.2.2).trans (hS z.1)
  · apply tail_sum_le w hw hw'
    intro ω
    change ((T:ℝ)+1) * mean (fun _U : X → Bool => mean (fun D =>
      if 8*m ≤ (recordCount (S ω) D : ℝ) then 1 else 0) ρ) θ ≤ 8
    rw [mean, ← sum_mul, weight_sum, one_mul]
    exact (ht ω).1
  · exact tail_sum_le w hw hw' _ fun ω => (ht ω).2

end Draws

end
end Collision.CubeRoot.Sampling
