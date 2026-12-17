module

public import Collision.CubeRootMaskLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Sampling information at a random cut

The scalar sampling identities (coins) and (sampleder) in Kewen/right.tex
apply to any bounded function of independent mask bits whose increments
are nonnegative. The hypotheses on the set function are explicit.
-/

@[expose] public section
namespace Collision.CubeRoot.Sampling
open Finset Function
open scoped BigOperators
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def weight (t : ℝ) (m : X → Bool) : ℝ := ∏ i, if m i then t else 1 - t

def mean (f : (X → Bool) → ℝ) (t : ℝ) : ℝ := ∑ m, weight t m * f m

def increment (f : (X → Bool) → ℝ) (i : X) (m : X → Bool) : ℝ :=
  f (update m i true) - f (update m i false)

def remaining (f : (X → Bool) → ℝ) (m : X → Bool) : ℝ :=
  ∑ i, if m i then 0 else increment f i m

theorem weight_sum (t : ℝ) : (∑ m : X → Bool, weight t m) = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : X) (b : Bool) => if b then t else 1-t)]
  simp

omit [DecidableEq X] in
theorem weight_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (m : X → Bool) :
    0 ≤ weight t m :=
  prod_nonneg fun _ _ => by split <;> [exact ht; exact sub_nonneg.mpr ht']

/-- It suffices to compare the sum on the two assignments of one bit. -/
private theorem paired (i : X) (g h : (X → Bool) → ℝ)
    (he : ∀ m, g (update m i true) + g (update m i false) =
      h (update m i true) + h (update m i false)) :
    ∑ m, g m = ∑ m, h m := by
  let flip (m : X → Bool) := update m i (!(m i))
  have hf (m) : flip (flip m) = m := by simp [flip]
  let e : (X → Bool) ≃ (X → Bool) := ⟨flip, flip, hf, hf⟩
  have hp (m : X → Bool) : g m + g (e m) = h m + h (e m) := by
    change g m + g (flip m) = h m + h (flip m)
    have hh := update_eq_self i m
    cases hi : m i <;> rw [hi] at hh
    · simpa only [flip, hi, Bool.not_false, hh, add_comm] using he m
    · simpa only [flip, hi, Bool.not_true, hh] using he m
  have htotal := sum_congr (s₁ := univ) rfl (fun m _ => hp m)
  rw [sum_add_distrib, sum_add_distrib, e.sum_comp g, e.sum_comp h] at htotal
  linarith

private def omitWeight (i : X) (t : ℝ) (m : X → Bool) : ℝ :=
  ∏ j ∈ univ.erase i, if m j then t else 1-t

private theorem omit_update (i : X) (t : ℝ) (m : X → Bool) (b : Bool) :
    omitWeight i t (update m i b) = omitWeight i t m := by
  unfold omitWeight
  exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]

private theorem weight_update (i : X) (t : ℝ) (m : X → Bool) (b : Bool) :
    weight t (update m i b) = omitWeight i t m * (if b then t else 1-t) := by
  rw [← omit_update i t m b]
  unfold weight omitWeight
  rw [← prod_erase_mul _ _ (mem_univ i), update_self]

variable (f : (X → Bool) → ℝ)

private theorem weight_deriv (m : X → Bool) (t : ℝ) :
    HasDerivAt (fun s => weight s m * f m)
      ((∑ i, omitWeight i t m * (if m i then 1 else -1)) * f m) t := by
  have hc (i : X) : HasDerivAt (fun s : ℝ => if m i then s else 1-s)
      (if m i then 1 else -1) t := by
    cases h : m i
    · simpa using (hasDerivAt_id' t).const_sub 1
    · simpa using hasDerivAt_id' t
  have hp := HasDerivAt.finsetProd (u := univ) fun i _ => hc i
  simpa only [weight, omitWeight, Finset.prod_apply, smul_eq_mul] using hp.mul_const (f m)

/-- Differentiate in each coin. The increment at `i` ignores the old bit at `i`. -/
theorem coins (t : ℝ) :
    HasDerivAt (mean f) (∑ i, mean (increment f i) t) t := by
  apply (HasDerivAt.fun_sum (u := univ) fun m _ => weight_deriv f m t).congr_deriv
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => paired i _ _ fun m => ?_
  simp only [omit_update, update_self, weight_update, increment, update_idem]
  simp
  ring

/-- Restricting to unobserved coordinates inserts the factor `1-t`. -/
theorem mean_remaining (t : ℝ) :
    mean (remaining f) t = (1-t) * ∑ i, mean (increment f i) t := by
  simp only [mean, remaining, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => paired i _ _ fun m => ?_
  simp only [weight_update, update_self, increment, update_idem]
  simp
  ring

theorem continuous_mean : Continuous (mean f) :=
  continuous_iff_continuousAt.mpr fun t => (coins f t).continuousAt

variable {a b H ε r : ℝ}

theorem mean_bounds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ H) :
    0 ≤ mean f t ∧ mean f t ≤ H := by
  constructor
  · exact sum_nonneg fun m _ => mul_nonneg (weight_nonneg ht ht' m) (hf m).1
  · unfold mean
    apply (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hf m).2
      (weight_nonneg ht ht' m)).trans_eq
    rw [← sum_mul, weight_sum, one_mul]

theorem mean_remaining_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hi : ∀ i m, 0 ≤ increment f i m) :
    mean (remaining f) t ≤ ∑ i, mean (increment f i) t := by
  rw [mean_remaining]
  exact mul_le_of_le_one_left
    (sum_nonneg fun i _ => sum_nonneg fun m _ =>
      mul_nonneg (weight_nonneg ht ht' m) (hi i m)) (sub_le_self _ ht)

/-- Integrated over any interval of biases, the total increments at unobserved
coordinates cost at most the change in the mean set function. -/
theorem sampleder_interval (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hi : ∀ i m, 0 ≤ increment f i m) :
    (∫ t in a..b, mean (remaining f) t) ≤ mean f b - mean f a := by
  have hd : Continuous (fun t => ∑ i, mean (increment f i) t) :=
    continuous_finsetSum _ fun i _ => continuous_mean _
  have hd' := hd.intervalIntegrable (μ := MeasureTheory.volume) a b
  apply (intervalIntegral.integral_mono_on hab
    ((continuous_mean (remaining f)).intervalIntegrable _ _) hd'
    (fun t ht => mean_remaining_le f (ha.trans ht.1) (ht.2.trans hb) hi)).trans_eq
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => coins f t) hd'

/-- Uniformly draw the coin bias from `[0, ε]`, then expose each bit
independently. The expected sum of all remaining increments is at most `H/ε`. -/
theorem sampleder (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ H) (hi : ∀ i m, 0 ≤ increment f i m) :
    (∫ t in (0:ℝ)..ε, mean (remaining f) t) / ε ≤ H / ε := by
  refine div_le_div_of_nonneg_right ((sampleder_interval f le_rfl h0.le h1 hi).trans ?_) h0.le
  exact (sub_le_self _ (mean_bounds f le_rfl zero_le_one hf).1).trans
    (mean_bounds f h0.le h1 hf).2

/-- Marginalizing the auxiliary randomness gives a finite mixture of the
same means that occur in the sampling identity. -/
theorem mask_mean {I U : Type} [Fintype I] [Fintype U] (L : MaskLaw X I U r) :
    (∑ ω, L.weight ω * f ω.2.1) = ∑ i, L.mix i * mean f (L.rate i) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, mean, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [MaskLaw.weight, ← sum_mul, ← mul_sum, L.aux_sum, one_mul,
    MaskLaw.coin, weight, mul_assoc]

private theorem single_rate_law (I : Type) [Fintype I] [Unique I]
    (g : (X → Bool) → ℝ) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hl : 0 ≤ mean f r) (hu : mean f (2*r) ≤ H)
    (hg : ∀ m, 0 ≤ g m) (h : ∀ m, g m ≤ remaining f m) :
    ∃ L : MaskLaw X I I r, (∑ ω, L.weight ω * g ω.2.1) ≤ H/r := by
  have hab : r < 2*r := by linarith
  have hb : 2*r ≤ 1 := by linarith
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (mean f)
    (fun u => ∑ i, mean (increment f i) u) hab (continuous_mean f).continuousOn
    (fun u _ => coins f u)
  let L : MaskLaw X I I r := {
    pos := hr
    small := hr'
    mix := fun _ => 1
    mix_nonneg := fun _ => zero_le_one
    mix_sum := by simp
    rate := fun _ => t
    lower := fun _ => ht.1.le
    upper := fun _ => ht.2.le
    aux := fun _ _ _ => 1
    aux_nonneg := fun _ _ _ => zero_le_one
    aux_sum := by simp }
  refine ⟨L, ?_⟩
  rw [mask_mean]
  simp only [L, Fintype.sum_unique, one_mul]
  have hw := weight_nonneg (X := X) (hr.le.trans ht.1.le) (ht.2.le.trans hb)
  have hgt : 0 ≤ mean g t := sum_nonneg fun m _ => mul_nonneg (hw m) (hg m)
  have hle : mean g t ≤ mean (remaining f) t :=
    sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (hw m)
  rw [mean_remaining] at hle
  have hδ : 0 ≤ ∑ i, mean (increment f i) t := by
    by_contra! hn
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr (ht.2.trans_le hb)) hn).not_ge
      (hgt.trans hle)
  refine (hle.trans (mul_le_of_le_one_left hδ (sub_le_self _ (hr.le.trans ht.1.le)))).trans ?_
  rw [he, show 2*r-r = r by ring]
  exact div_le_div_of_nonneg_right ((sub_le_self _ hl).trans hu) hr.le

/-- A nonnegative cost bounded by the sum of remaining increments admits a
finite law using only the bounds on the two endpoint means. -/
theorem exists_law_of_remaining (g : (X → Bool) → ℝ) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hl : 0 ≤ mean f r) (hu : mean f (2*r) ≤ H)
    (hg : ∀ m, 0 ≤ g m) (h : ∀ m, g m ≤ remaining f m) :
    ∃ L : MaskLaw X (Fin 1) (Fin 1) r, (∑ ω, L.weight ω * g ω.2.1) ≤ H/r :=
  single_rate_law f (Fin 1) g hr hr' hl hu hg h

/-- A single bias in `(r,2r)` suffices for the chosen set function. This
form supplies an actual finite law to the mask averaging lemmas. -/
theorem exists_sampling_law (hr : 0 < r) (hr' : r ≤ 1/4)
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ H) (hi : ∀ i m, 0 ≤ increment f i m) :
    ∃ L : MaskLaw X Unit Unit r, (∑ ω, L.weight ω * remaining f ω.2.1) ≤ H/r := by
  refine single_rate_law f Unit (remaining f) hr hr'
    (mean_bounds f hr.le (by linarith) hf).1
    (mean_bounds f (by linarith) (by linarith) hf).2 ?_ (fun _ => le_rfl)
  exact fun m => sum_nonneg fun i _ => by split <;> [exact le_rfl; exact hi i m]

end
end Collision.CubeRoot.Sampling
