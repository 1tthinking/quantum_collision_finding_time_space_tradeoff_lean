module

public import Collision.CubeRootBadMass
import Mathlib.Tactic

/-! # Clipped fits on an executed circuit

The columns hold the coins, the partially compressed oracle and all
inaccessible prefix indices. Retaining a fixed value of the public and
sample data gives a source block. Restricting the block to a record
outcome gives the corresponding target. Both the Gram partition and
the squared target masses follow from these column projections.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real Matrix PartialCompression LocalFit Sampling
open scoped BigOperators Classical Matrix.Norms.L2Operator
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Q] [Fintype B] {t T : ℕ} {m ε ρ θ : ℝ}
  (P : Circuit X Y Q B t) (init : B → Q → ℂ)

abbrev Column (X Y B : Type) (t : ℕ) := Draw X Y × History B t

/-- The square roots of the coin probabilities and the uniform oracle
weights enter the amplitudes once. -/
def raw (ρ θ : ℝ) (z : Draw X Y) (h : History B t) (q : Q) : ℂ :=
  √(coinWeight ρ θ z.1 / Fintype.card (X → Y)) •
    encode (mask z.1).toList (HiddenDatabase.state P init h) z.2 q

def source (ρ θ : ℝ) (g : Data X Y) : Matrix Q (Column X Y B t) ℂ :=
  Matrix.of fun q j => if observe j.1 = g then raw P init ρ θ j.1 j.2 q else 0

def restricted (ρ θ : ℝ) (g : Data X Y) (i : X) (y : Option Y) :
    Matrix Q (Column X Y B t) ℂ :=
  Matrix.of fun q j => if target j.1 i = y then source P init ρ θ g q j else 0

/-- A record outcome partitions columns, without changing the work rows. -/
theorem restricted_gram (ρ θ : ℝ) (g : Data X Y) (i : X) :
    ∑ y, gram (restricted P init ρ θ g i y) = gram (source P init ρ θ g) := by
  ext q r
  simp only [Matrix.sum_apply, LocalFit.gram, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (target j.1 i)]
  · simp [restricted]
  · intro y _ hy
    simp [restricted, Ne.symm hy]
  · simp

variable (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)

include hρ hρ' hθ hθ' in
omit [DecidableEq Y] in
theorem raw_mass (z : Draw X Y) :
    ∑ h, mass (raw P init ρ θ z h) = drawWeight P init ρ θ z := by
  have hw : 0 ≤ coinWeight ρ θ z.1 :=
    mul_nonneg (weight_nonneg hθ hθ' _) (weight_nonneg hρ hρ' _)
  simp only [mass, raw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    sq_sqrt (div_nonneg hw (Nat.cast_nonneg _)), ← mul_sum, drawWeight, massAt,
    PiLp.norm_sq_eq_of_L2]
  ring

include hρ hρ' hθ hθ'

/-- The source mass is exactly the mass of the observed event. -/
theorem source_hs (g : Data X Y) :
    hs (source P init ρ θ g) = ∑ z with observe z = g, drawWeight P init ρ θ z := by
  unfold hs mass
  rw [sum_comm, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : observe z = g
  · simpa only [source, Matrix.of_apply, ite_eq_left hz, mass] using
      raw_mass P init hρ hρ' hθ hθ' z
  · simp [source, hz]

/-- The measured mass identity for the actual target, including the blank. -/
theorem restricted_hs (g : Data X Y) (i : X) (y : Option Y) :
    hs (restricted P init ρ θ g i y) =
      ∑ z with observe z = g, drawWeight P init ρ θ z * outcome z i y := by
  unfold hs mass
  rw [sum_comm, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : observe z = g
  · by_cases hy : target z i = y
    · simpa only [restricted, source, Matrix.of_apply, ite_eq_left hz, ite_eq_left hy,
        outcome, mul_one, mass] using raw_mass P init hρ hρ' hθ hθ' z
    · simp [restricted, outcome, hy, hz]
  · simp [restricted, source, hz]

theorem restricted_trace (g : Data X Y) (i : X) (y : Option Y) :
    (gram (restricted P init ρ θ g i y)).trace.re =
      probability (drawWeight P init ρ θ) g i y * (gram (source P init ρ θ g)).trace.re := by
  rw [LocalFit.gram, LocalFit.gram, ← hs_trace, ← hs_trace, source_hs P init hρ hρ' hθ hθ',
    restricted_hs P init hρ hρ' hθ hθ', probability, conditionalCount]
  by_cases hz : (∑ z with observe z = g, drawWeight P init ρ θ z) = 0
  · rw [hz, mul_zero]
    refine sum_eq_zero fun z h => ?_
    have hw := drawWeight_nonneg P init hρ hρ' hθ hθ'
    rw [(sum_eq_zero_iff_of_nonneg (fun a _ => hw a)).mp hz z h, zero_mul]
  · rw [div_mul_cancel₀ _ hz]

omit hρ hρ' hθ hθ'

private theorem coin_upper (he : 0 < ε) (he' : ε ≤ 1/2)
    (hr : ρ ≤ 2*ε^3) (hs : θ ≤ ε) : ρ ≤ 1 ∧ θ ≤ 1 := by
  exact ⟨hr.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le he' 3)
    (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)), by linarith⟩

variable [Nonempty Y]

section BadMass

variable (hcard : Fintype.card X = Fintype.card Y)
  (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
  (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
  (hr : ρ ≤ 2*ε^3) (hs : θ ≤ ε)

include hcard hi ht he he' hscale hm hρ hr hθ hs

/-- The clipping charge here has no target identification hypothesis. -/
theorem prefix_bad_mass :
    ∑ g, recordBadMass (restricted P init ρ θ g) (probability (drawWeight P init ρ θ) g)
      (ε⁻¹^2) m ≤ 1024 * log (2 * Fintype.card Y) * (ε*m) := by
  obtain ⟨h1,h2⟩ := coin_upper he he' hr hs
  exact recordBadMass_scaled P init hcard hi ht he he' hscale hm hρ hr hθ hs _
    (fun g i y => restricted_hs P init hρ h1 hθ h2 g i (some y))

end BadMass

variable [DecidableEq Q]

/-- Total subnormalized information of the nonobserved records. -/
def prefixInformation (ρ θ : ℝ) : ℝ :=
  ∑ g, ∑ i, recordInformation (source P init ρ θ g) (restricted P init ρ θ g i)
    (probability (drawWeight P init ρ θ) g i)

set_option maxHeartbeats 600000 in
/-- The unscaled maps fit all labels of a prefix at once. The caps and
error estimate are derived from its execution without any assumptions
about the constructed matrices. -/
theorem prefix_record_fit (hcard : Fintype.card X = Fintype.card Y)
    (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) (hs : 0 ≤ θ) (hs' : θ ≤ ε) :
    let U := source P init ρ θ
    let V := restricted P init ρ θ
    let p := probability (drawWeight P init ρ θ)
    let R := recordMap U V p (ε⁻¹^2) m
    (∀ y, SingleCap (R y) (3 * ε⁻¹^2 / Fintype.card Y) ∧
      RightCap (R y) (3 * ε⁻¹^2 * m / Fintype.card Y)) ∧
    (∑ i, ∑ y, Collision.CubeRoot.hs (recordTarget V y i - sampleColumns U * R y i)) ≤
      8 * prefixInformation P init ρ θ + 8192 * log (2 * Fintype.card Y) * (ε*m) := by
  intro U V p R
  obtain ⟨h1,h2⟩ := coin_upper he he' hr' hs'
  have hw := drawWeight_nonneg P init hr h1 hs h2
  obtain ⟨hcap,herr⟩ := record_fit U V p (by positivity : 0 ≤ ε⁻¹^2)
    (by rw [hm]; positivity : 0 ≤ m) (restricted_gram P init ρ θ)
    (probability_nonneg _ hw) (restricted_trace P init hr h1 hs h2)
  have hb := prefix_bad_mass P init hr hs hcard hi ht he he' hscale hm hr' hs'
  refine ⟨hcap, herr.trans (add_le_add le_rfl ?_)⟩
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- The common-label normalization from `ChangeSample`. The record masses
are averaged over a fresh label after multiplying by `√N` on both sides. -/
theorem prefix_record_fit_scaled (hcard : Fintype.card X = Fintype.card Y)
    (hi : ∑ b, mass (init b) ≤ 1) (ht : t ≤ T+1)
    (he : 0 < ε) (he' : ε ≤ 1/2) (hscale : 1 ≤ ε^9*T) (hm : m = ε^3*T)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 2*ε^3) (hs : 0 ≤ θ) (hs' : θ ≤ ε) :
    let U := source P init ρ θ
    let V := restricted P init ρ θ
    let p := probability (drawWeight P init ρ θ)
    let R := scaledRecordMap U V p (ε⁻¹^2) m
    (∀ y, SingleCap (R y) (3 * ε⁻¹^2) ∧ RightCap (R y) (3 * ε⁻¹^2 * m)) ∧
    (𝔼 y, ∑ i, Collision.CubeRoot.hs (√(Fintype.card Y : ℝ) • recordTarget V y i - sampleColumns U * R y i)) ≤
      8 * prefixInformation P init ρ θ + 8192 * log (2 * Fintype.card Y) * (ε*m) := by
  intro U V p R
  obtain ⟨h1,h2⟩ := coin_upper he he' hr' hs'
  have hw := drawWeight_nonneg P init hr h1 hs h2
  obtain ⟨hcap,herr⟩ := record_fit_scaled U V p (by positivity : 0 ≤ ε⁻¹^2)
    (by rw [hm]; positivity : 0 ≤ m) (restricted_gram P init ρ θ)
    (probability_nonneg _ hw) (restricted_trace P init hr h1 hs h2)
  have hb := prefix_bad_mass P init hr hs hcard hi ht he he' hscale hm hr' hs'
  refine ⟨hcap, herr.trans (add_le_add le_rfl ?_)⟩
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

end
end Collision.CubeRoot.Records
