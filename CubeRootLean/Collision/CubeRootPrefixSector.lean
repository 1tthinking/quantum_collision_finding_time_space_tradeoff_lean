module

public import Collision.CubeRootPrefixBudget
public import Collision.CubeRootSector
import Mathlib.Tactic

/-! # Cost of hidden sectors on the sampled prefix ensemble

A linear upper bound on the entropy of a pooled outcome allows summation
over every visible database and every sample string, even if the prefix
has failed with positive probability. Partial compression preserves each
work row's total mass, so hidden rows cost only their mask probability.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real PartialCompression LocalFit Sampling
open scoped BigOperators Classical Matrix ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {X Y Q B J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [Fintype B] [Fintype J] [DecidableEq J] {t N : ℕ} {ρ ε a : ℝ}

section Entropy

/-- A linear upper bound on pinching cost. Its second term charges only
the rows in the nonpooled sectors. -/
def sectorPrice (a : ℝ) (g : Q → Option J) (M : Matrix Q Q ℂ) :=
  ((Fintype.card J : ℝ) * a⁻¹) * M.trace.re +
    log a * ∑ j, blockProb g M (some j)

omit [DecidableEq J] in
private theorem pooled (p : Option J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (ht : ∑ j, p j = 1) (ha : 0 < a) :
    (∑ j, negMulLog (p j)) ≤ (Fintype.card J : ℝ) * a⁻¹ + log a * ∑ j, p (some j) := by
  have htangent (x : ℝ) (hx : 0 ≤ x) : negMulLog x ≤ a⁻¹ + (log a - 1)*x := by
    have h := negMulLog_le_one_sub_self (mul_nonneg hx ha.le)
    rw [negMulLog_mul, show negMulLog a = -a * log a from rfl] at h
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add, mul_inv_cancel₀ ha.ne']
    linarith only [h]
  have h := sum_le_sum (s := univ) fun (j : J) _ => htangent _ (hp (some j))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  rw [Fintype.sum_option] at ht ⊢
  linarith only [h, ht, negMulLog_le_one_sub_self (hp none)]

theorem sectorPrice_sum (a : ℝ) (g : Q → Option J) {Z : Type} [Fintype Z]
    (M : Z → Matrix Q Q ℂ) :
    (∑ z, sectorPrice a g (M z)) = sectorPrice a g (∑ z, M z) := by
  have he (j : J) : blockProb g (∑ z, M z) (some j) = ∑ z, blockProb g (M z) (some j) := by
    unfold blockProb
    rw [sum_comm (s := (univ : Finset Z))]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : g q = some j <;> simp [h, Matrix.sum_apply, Complex.re_sum]
  simp only [sectorPrice, Matrix.trace_sum, Complex.re_sum, he, sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := (univ : Finset J))]

variable [DecidableEq Q]

theorem pinchCost_le_price (ha : 0 < a) (g : Q → Option J)
    {M : Matrix Q Q ℂ} (hp : M.PosSemidef) : pinchCost g M ≤ sectorPrice a g M := by
  have hn : 0 ≤ M.trace.re := hp.trace_nonneg.1
  rcases hn.eq_or_lt with hz | ht
  · have hj (j) : blockProb g M j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => blockProb_nonneg g hp j)).mp
        ((blockProb_sum g M).trans hz.symm) j (mem_univ j)
    apply (entropy_pinch_upper_subnormalized g hp (hz ▸ zero_le_one)).trans
    simp [sectorPrice, hj, ← hz]
  let s := M.trace.re⁻¹
  have hs : 0 < s := inv_pos.mpr ht
  have he : pinch g (s • M) = s • pinch g M := by
    ext i k
    by_cases h : g i = g k <;> simp [pinch, h]
  have hp' := hp.smul hs.le
  have ht' : (s • M).trace.re = 1 := by
    rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  have hj (j) : blockProb g (s • M) j = s * blockProb g M j := by
    simp only [blockProb, Matrix.smul_apply, Complex.smul_re, smul_eq_mul, mul_sum, mul_ite,
      mul_zero]
  have h := (entropy_pinch_upper g hp' ht').trans
    (pooled _ (blockProb_nonneg g hp') ((blockProb_sum g _).trans ht') ha)
  rw [he, entropy_smul hs.le (pinch_pos g hp), entropy_smul hs.le hp, pinch_trace] at h
  simp only [hj, ← mul_sum] at h
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [pinchCost, sectorPrice, mul_add s, mul_left_comm s _ M.trace.re,
    show s * M.trace.re = 1 from inv_mul_cancel₀ ht.ne']
  linarith only [h]

end Entropy

variable (P : Circuit X Y Q B t) (init : B → Q → ℂ) [Nonempty Y]

omit [DecidableEq Y] in
private theorem fixedPrefix_diag (F G : X → Bool) (q : Q) :
    (gram (fixedPrefix P init F) q q).re = (gram (fixedPrefix P init G) q q).re := by
  let L : HiddenDatabase.Wave Q →ₗ[ℝ] ℂ :=
    { toFun := fun v => v q, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hm (xs : List X) (h : History B t) :
      ∑ D, ‖encode xs (HiddenDatabase.state P init h) D q‖^2 =
      ∑ H, ‖HiddenDatabase.state P init h H q‖^2 := by
    have h' := oracle_marginal xs (fun H => L (HiddenDatabase.state P init h H))
    change ∑ D, ‖encode xs (fun H => L (HiddenDatabase.state P init h H)) D‖^2 = _ at h'
    simp only [encode_map] at h'
    exact h'
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Fintype.sum_prod_type,
    fixedPrefix, Matrix.of_apply, norm_smul, mul_pow, ← mul_sum]
  rw [sum_comm, sum_comm (t := (univ : Finset (History B t)))]
  simp only [hm]

omit [DecidableEq Y] in
theorem fixedPrefix_hidden (hi : ∑ b, mass (init b) ≤ 1) (a : Q → Option (X × J))
    (hr : 0 ≤ ρ) :
    mean (fun F => ∑ j, blockProb (hiddenSector a F) (gram (fixedPrefix P init F)) (some j)) ρ ≤
      ρ := by
  let M := gram (fixedPrefix P init (fun _ => false))
  have h (F : X → Bool) (j : X × J) :
      blockProb a (gram (fixedPrefix P init F)) (some j) = blockProb a M (some j) := by
    unfold blockProb
    refine sum_congr rfl fun q _ => ?_
    split
    · exact fixedPrefix_diag P init F _ q
    · rfl
  have hu : (∑ j, blockProb a M (some j)) ≤ 1 := by
    have he := (blockProb_sum a M).trans_le (fixedPrefix_trace_le P init hi _)
    rw [Fintype.sum_option] at he
    exact (le_add_of_nonneg_left (blockProb_nonneg a (gram_pos _) none)).trans he
  simp only [mean, mul_sum, hiddenSector_prob, h]
  rw [sum_comm]
  apply le_trans _ (mul_le_of_le_one_right hr hu)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  apply Eq.le
  calc
    _ = ∑ F : X → Bool, (if F j.1 then weight ρ F else 0) * blockProb a M (some j) :=
      sum_congr rfl fun F _ => by cases hf : F j.1 <;> simp
    _ = _ := by rw [← sum_mul, Sampling.weight_bit]

omit [DecidableEq Y] in
theorem fixedPrefix_price (hi : ∑ b, mass (init b) ≤ 1) (g : Q → Option (X × J))
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (ha : 1 ≤ a) :
    mean (fun F => sectorPrice a (hiddenSector g F) (gram (fixedPrefix P init F))) ρ ≤
      (Fintype.card (X × J) : ℝ) * a⁻¹ + log a * ρ := by
  have h := fixedPrefix_hidden P init hi g hr
  have htr : ∑ F, weight ρ F * (gram (fixedPrefix P init F)).trace.re ≤ 1 := by
    apply (sum_le_sum fun F _ => mul_le_of_le_one_right (weight_nonneg hr hr' F)
      (fixedPrefix_trace_le P init hi F)).trans_eq
    exact weight_sum _
  simp only [mean, sectorPrice, mul_add, sum_add_distrib]
  simp_rw [mul_left_comm (weight ρ _) _ _, ← mul_sum]
  exact add_le_add (mul_le_of_le_one_right (by positivity) htr)
    (mul_le_mul_of_nonneg_left h (log_nonneg ha))

omit [DecidableEq X] [DecidableEq J] in
private theorem price_bound (hN : 1 ≤ N) (hJ : Fintype.card (X × J) ≤ 4*N^3)
    (hr : 1 / (N:ℝ) ≤ ρ) :
    (Fintype.card (X × J) : ℝ) * ((2 * (N:ℝ))^4)⁻¹ + log ((2 * N)^4) * ρ ≤
      6 * ρ * log (2 * N) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hj : (Fintype.card (X × J) : ℝ) ≤ 4*(N:ℝ)^3 := by exact_mod_cast hJ
  have h₁ : (Fintype.card (X × J) : ℝ) * ((2 * (N:ℝ))^4)⁻¹ ≤ ρ := by
    apply le_trans _ hr
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hn']
    calc
      _ ≤ 4 * (N : ℝ)^3 * N := by gcongr
      _ ≤ _ := by nlinarith only [show (0:ℝ) ≤ (N:ℝ)^4 by positivity]
  have hl : 1 ≤ 2*log (2*(N:ℝ)) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith only [h, log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ 2 * N by linarith)]
  have hr' : 0 ≤ ρ := (by positivity : (0:ℝ) ≤ 1/N).trans hr
  rw [log_pow]
  push_cast
  linarith only [h₁, mul_le_mul_of_nonneg_left hl hr']

variable [DecidableEq Q]

def sampleSectorLoss (ρ : ℝ) (g : Q → Option (X × J)) (b : X → Bool) : ℝ :=
  mean (fun F => ∑ d, (prefixReveal P init F d).loss (hiddenSector g F) b) ρ

omit [Nonempty Y] in
private theorem cost_loss (F : X → Bool) (g : Q → Option (X × J))
    (ha : 0 < a) (he : 0 < ε) (he' : ε ≤ 1) :
    ∑ d, sampleCost ε ((prefixReveal P init F d).loss (hiddenSector g F)) ≤
      sectorPrice a (hiddenSector g F) (gram (fixedPrefix P init F)) / ε := by
  have h (d : Database X Y) :
      sampleCost ε ((prefixReveal P init F d).loss (hiddenSector g F)) ≤
        sectorPrice a (hiddenSector g F) (gram (fixedBlock P init F d)) / ε := by
    refine (prefixReveal P init F d).loss_budget _ he he' fun b => ?_
    apply (sum_le_sum fun z _ => pinchCost_le_price ha (hiddenSector g F)
      (gram_pos ((prefixReveal P init F d).X b z))).trans_eq
    rw [sectorPrice_sum, prefixReveal, revealColumns_partition]
  apply (sum_le_sum fun d _ => h d).trans_eq
  rw [← sum_div, sectorPrice_sum, fixedBlock_partition]

/-- The aggregate sector loss has a factor of the hiding probability,
independently of the mass of the pooled sector or the number of histories. -/
theorem prefix_sector_budget (hi : ∑ b, mass (init b) ≤ 1) (g : Q → Option (X × J))
    (hN : 1 ≤ N) (hJ : Fintype.card (X × J) ≤ 4*N^3)
    (hr : 1 / (N:ℝ) ≤ ρ) (hr' : ρ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) :
    sampleCost ε (sampleSectorLoss P init ρ g) ≤ 6 * ρ * log (2 * N) / ε := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 1 ≤ (2 * (N:ℝ))^4 := one_le_pow₀ (by linarith)
  have hr0 : 0 ≤ ρ := (by positivity : (0:ℝ) ≤ 1/N).trans hr
  have h := (fixedPrefix_price P init hi g hr0 hr' ha).trans (price_bound hN hJ hr)
  unfold sampleSectorLoss
  rw [sampleCost_blocks ρ (fun F d => (prefixReveal P init F d).loss (hiddenSector g F)), mean]
  apply (sum_le_sum fun F _ => mul_le_mul_of_nonneg_left
    (cost_loss P init F g (zero_lt_one.trans_le ha) he he') (weight_nonneg hr0 hr' F)).trans
  simp only [← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right h he.le

variable {D : Type} [Fintype D] [DecidableEq D]
  (g : Q → Option (X × J))
  (tag : (X → Bool) → (X → Bool) → Database X Y → X → Q → D)
  (read : (X → Bool) → (X → Bool) → Database X Y → X → Database X Y →
    Option (X × J) → FixedColumn X Y B t → D)
  (c m : ℝ)

/-- Wrong-tag mass in the outputs of the same scaled clipped operators
as in `prefix_fit_budget`. The reader may use the sampled string. -/
def sampleTagError (ρ : ℝ) (b : X → Bool) : ℝ :=
  mean (fun F => ∑ d, let R := prefixReveal P init F d
    𝔼 y, ∑ i, hs (wrong (hiddenSector g F) (tag F b d i)
      (fun j k => read F b d i k.2 j k.1)
      (sampleColumns (R.X b) * scaledRecordMap (R.X b) (R.Y b) (R.prob b) c m y i))) ρ

/-- If physical columns determine the tag on each sampled block,
the expected squared wrong-tag norm is at most eight times the
sector budget, uniformly in the clipping parameters. -/
theorem prefix_tag_budget (hi : ∑ b, mass (init b) ≤ 1)
    (hN : 1 ≤ N) (hJ : Fintype.card (X × J) ≤ 4*N^3)
    (hr : 1 / (N:ℝ) ≤ ρ) (hr' : ρ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (hx : ∀ F b d i z, Correct (hiddenSector g F) (tag F b d i) (read F b d i z)
      ((prefixReveal P init F d).X b z)) :
    sampleCost ε (sampleTagError P init g tag read c m ρ) ≤ 48 * ρ * log (2 * N) / ε := by
  have hr0 : 0 ≤ ρ := (by positivity : (0:ℝ) ≤ 1/N).trans hr
  have h := prefix_sector_budget P init hi g hN hJ hr hr' he he'
  apply le_trans _ ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))
  apply sampleCost_mono he he'
  intro b
  simp only [sampleTagError, sampleSectorLoss, mean, mul_sum]
  refine sum_le_sum fun F _ => sum_le_sum fun d _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hr0 hr' F)
  let R := prefixReveal P init F d
  refine record_tag_scaled (R.X b) (R.Y b) (R.prob b) c m (R.total b)
    (g := hiddenSector g F) (tag := tag F b d) (readX := read F b d) (read := read F b d)
    (hx F b d) ?_
  intro i z y q j hn
  change (if extraLabel (hiddenLabel F) b i j = y then R.X b z q j else 0) = 0
  rw [show R.X b z q j = 0 from hx F b d i z q j hn, ite_self]

end
end Collision.CubeRoot.Records
