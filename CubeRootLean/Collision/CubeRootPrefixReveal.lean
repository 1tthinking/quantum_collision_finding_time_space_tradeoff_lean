module

public import Collision.CubeRootPrefixFit
public import Collision.CubeRootSampleBudget
public import Collision.CubeRootWorkScale
import Mathlib.Tactic

/-! # Conditional record fits for a fixed hidden set

The work columns at a fixed hidden mask and a fixed visible database
are independent of the sample. Inserting the two masks into the columns
of the joint experiment scales each Gram matrix by their probability.
Consequently both the information and the mass discarded by clipping
are averages of costs defined before drawing the sample bias.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real PartialCompression LocalFit Sampling
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [Fintype B] {t : ℕ} {ρ θ : ℝ}
  (P : Circuit X Y Q B t) (init : B → Q → ℂ)

abbrev FixedColumn (X Y B : Type) (t : ℕ) := Database X Y × History B t

/-- The partially compressed prefix at a single hidden mask. -/
def fixedPrefix (F : X → Bool) : Matrix Q (FixedColumn X Y B t) ℂ :=
  Matrix.of fun q j => √(1 / (Fintype.card (X → Y) : ℝ)) •
    encode (mask (F,F)).toList (HiddenDatabase.state P init j.2) j.1 q

def fixedBlock (F : X → Bool) (d : Database X Y) : Matrix Q (FixedColumn X Y B t) ℂ :=
  restrictColumns (fixedPrefix P init F) (fun j => outside (F,F) j.1) d

def hiddenLabel (F : X → Bool) (i : X) (j : FixedColumn X Y B t) : Option Y :=
  if F i then j.1 i else none

def prefixReveal (F : X → Bool) (d : Database X Y) :=
  revealColumns (fixedBlock P init F d) (hiddenLabel F)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B] in
private theorem sampled_eq (b F : X → Bool) (j : FixedColumn X Y B t) :
    sampled ((b,F),j.1) = sampledString (hiddenLabel F) b j := by
  funext i
  cases hb : b i <;> cases hf : F i <;>
    simp [sampled, thin, sampledString, hiddenLabel, hb, hf]

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B] in
private theorem target_eq (b F : X → Bool) (j : FixedColumn X Y B t) (i : X) :
    target ((b,F),j.1) i = extraLabel (hiddenLabel F) b i j := by
  cases hb : b i <;> cases hf : F i <;>
    simp [target, extraLabel, hiddenLabel, hb, hf]

private def insertCoins (ω : Coins X) (s : ℝ) (A : Matrix Q (FixedColumn X Y B t) ℂ) :
    Matrix Q (Column X Y B t) ℂ :=
  Matrix.of fun q j => if j.1.1 = ω then √s • A q (j.1.2,j.2) else 0

omit [DecidableEq Y] [Fintype Q] in
private theorem insertCoins_gram (ω : Coins X) {s : ℝ} (hs : 0 ≤ s)
    (A : Matrix Q (FixedColumn X Y B t) ℂ) :
    gram (insertCoins ω s A) = s • gram A := by
  ext q r
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Fintype.sum_prod_type]
  rcases ω with ⟨b,F⟩
  rw [sum_eq_single b, sum_eq_single F]
  · simp only [insertCoins, Matrix.of_apply, ite_true, star_smul, star_trivial, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← sq, sq_sqrt hs, smul_sum]
  · intro w _ hw
    simp [insertCoins, hw]
  · simp
  · intro w _ hw
    simp [insertCoins, hw]
  · simp

private theorem source_eq (b F : X → Bool) (d z : Database X Y) (ρ θ : ℝ)
    (hw : 0 ≤ coinWeight ρ θ (b,F)) :
    source P init ρ θ ((b,F),d,z) = insertCoins (b,F) (coinWeight ρ θ (b,F))
      ((prefixReveal P init F d).X b z) := by
  ext q ⟨⟨w,D⟩,h⟩
  by_cases hω : w = (b,F)
  · subst w
    have he : outside (b,F) D = outside (F,F) D := rfl
    have hm : mask (b,F) = mask (F,F) := rfl
    have hw' : √(coinWeight ρ θ (b,F) / Fintype.card (X → Y)) =
        √(coinWeight ρ θ (b,F)) * √(1/(Fintype.card (X → Y) : ℝ)) := by
      rw [← sqrt_mul hw, ← mul_div_assoc, mul_one]
    simp only [source, insertCoins, Matrix.of_apply, ite_true, observe, Prod.mk.injEq, true_and,
      prefixReveal, revealColumns, restrictColumns, fixedBlock, fixedPrefix, raw, he, hm, hw',
      sampled_eq b F (D,h), ← smul_smul]
    split_ifs <;> simp_all
  · simp [source, insertCoins, observe, hω]

private theorem restricted_eq (b F : X → Bool) (d z : Database X Y) (ρ θ : ℝ)
    (hw : 0 ≤ coinWeight ρ θ (b,F)) (i : X) (y : Option Y) :
    restricted P init ρ θ ((b,F),d,z) i y = insertCoins (b,F) (coinWeight ρ θ (b,F))
      ((prefixReveal P init F d).Y b z i y) := by
  ext q ⟨⟨w,D⟩,h⟩
  simp only [restricted, Matrix.of_apply, source_eq P init b F d z ρ θ hw,
    insertCoins, prefixReveal, revealColumns, restrictColumns]
  by_cases hω : w = (b,F)
  · subst w
    rw [target_eq b F (D,h) i]
    split_ifs <;> simp
  · simp [hω]

theorem source_gram_eq (b F : X → Bool) (d z : Database X Y)
    (hw : 0 ≤ coinWeight ρ θ (b,F)) :
    gram (source P init ρ θ ((b,F),d,z)) =
      coinWeight ρ θ (b,F) • gram ((prefixReveal P init F d).X b z) := by
  rw [source_eq P init b F d z ρ θ hw, insertCoins_gram _ hw]

theorem restricted_gram_eq (b F : X → Bool) (d z : Database X Y)
    (hw : 0 ≤ coinWeight ρ θ (b,F)) (i : X) (y : Option Y) :
    gram (restricted P init ρ θ ((b,F),d,z) i y) =
      coinWeight ρ θ (b,F) • gram ((prefixReveal P init F d).Y b z i y) := by
  rw [restricted_eq P init b F d z ρ θ hw i y, insertCoins_gram _ hw]

variable (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)

include hρ hρ' hθ hθ'

omit [DecidableEq X] in
private theorem coins_nonneg (b F : X → Bool) : 0 ≤ coinWeight ρ θ (b,F) :=
  mul_nonneg (weight_nonneg hθ hθ' _) (weight_nonneg hρ hρ' _)

private theorem probability_scale (b F : X → Bool) (d z : Database X Y)
    (hw : coinWeight ρ θ (b,F) ≠ 0) :
    probability (drawWeight P init ρ θ) ((b,F),d,z) = (prefixReveal P init F d).prob b z := by
  funext i y
  have hw' := coins_nonneg hρ hρ' hθ hθ' b F
  calc
    _ = (gram (restricted P init ρ θ ((b,F),d,z) i y)).trace.re /
        (gram (source P init ρ θ ((b,F),d,z))).trace.re := by
      rw [gram, gram, ← hs_trace, ← hs_trace, source_hs P init hρ hρ' hθ hθ',
        restricted_hs P init hρ hρ' hθ hθ']
      rfl
    _ = _ := by
      rw [restricted_gram_eq P init b F d z hw', source_gram_eq P init b F d z hw',
        Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re, Complex.smul_re,
        smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hw]
      rfl

theorem bad_scale (b F : X → Bool) (d z : Database X Y) (c m : ℝ) :
    recordBadMass (restricted P init ρ θ ((b,F),d,z))
      (probability (drawWeight P init ρ θ) ((b,F),d,z)) c m =
    coinWeight ρ θ (b,F) * recordBadMass ((prefixReveal P init F d).Y b z)
      ((prefixReveal P init F d).prob b z) c m := by
  have hw' := coins_nonneg hρ hρ' hθ hθ' b F
  have hh (i : X) (y : Y) :
      hs (restricted P init ρ θ ((b,F),d,z) i (some y)) =
        coinWeight ρ θ (b,F) * hs ((prefixReveal P init F d).Y b z i (some y)) := by
    rw [hs_trace, hs_trace]
    change (gram _).trace.re = _ * (gram _).trace.re
    rw [restricted_gram_eq P init b F d z hw', Matrix.trace_smul, Complex.smul_re,
      smul_eq_mul]
  simp only [recordBadMass, hh, ← mul_sum]
  by_cases hw : coinWeight ρ θ (b,F) = 0
  · simp only [hw, zero_mul]
  · rw [probability_scale P init hρ hρ' hθ hθ' b F d z hw]

variable [DecidableEq Q]

theorem information_scale (b F : X → Bool) (d z : Database X Y) (i : X) :
    recordInformation (source P init ρ θ ((b,F),d,z))
      (restricted P init ρ θ ((b,F),d,z) i)
      (probability (drawWeight P init ρ θ) ((b,F),d,z) i) =
    coinWeight ρ θ (b,F) * recordInformation ((prefixReveal P init F d).X b z)
      ((prefixReveal P init F d).Y b z i) ((prefixReveal P init F d).prob b z i) := by
  have hw := coins_nonneg hρ hρ' hθ hθ' b F
  have h := drawWeight_nonneg P init hρ hρ' hθ hθ'
  let R := prefixReveal P init F d
  rw [information_split _ _ _ (restricted_gram P init ρ θ _ i)
    (probability_nonneg _ h _ i) (restricted_trace P init hρ hρ' hθ hθ' _ i),
    information_split _ _ _ (R.total b z i) (R.prob_nonneg b z i) (R.prob_trace b z i)]
  simp only [restricted_gram_eq P init b F d z hw, source_gram_eq P init b F d z hw,
    workPotential_smul hw (gram_pos _), ← mul_sum, mul_sub, R]

omit hρ hρ' hθ hθ'

def sampleInformation (ρ : ℝ) (b : X → Bool) : ℝ :=
  mean (fun F => ∑ d, (prefixReveal P init F d).information b) ρ

def sampleBadMass (ρ c m : ℝ) (b : X → Bool) : ℝ :=
  mean (fun F => ∑ d, (prefixReveal P init F d).bad c m b) ρ

def sampleFitError (ρ c m : ℝ) (b : X → Bool) : ℝ :=
  mean (fun F => ∑ d, (prefixReveal P init F d).fitError c m b) ρ

include hρ hρ' hθ hθ'

theorem prefixInformation_eq :
    prefixInformation P init ρ θ = mean (sampleInformation P init ρ) θ := by
  simp only [prefixInformation, sampleInformation, mean, Reveal.information,
    Fintype.sum_prod_type, information_scale P init hρ hρ' hθ hθ', coinWeight,
    mul_sum, mul_assoc]

omit [DecidableEq Q] in
theorem prefixBadMass_eq (c m : ℝ) :
    (∑ g, recordBadMass (restricted P init ρ θ g) (probability (drawWeight P init ρ θ) g)
      c m) = mean (sampleBadMass P init ρ c m) θ := by
  simp only [sampleBadMass, mean, Reveal.bad, Fintype.sum_prod_type,
    bad_scale P init hρ hρ' hθ hθ', coinWeight, mul_sum, mul_assoc]

end
end Collision.CubeRoot.Records
