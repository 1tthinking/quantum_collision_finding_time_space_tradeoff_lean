module

public import Collision.Diagonal
public import Collision.Cubic
public import Collision.BlockOperator
public import Collision.Anova

/-! # One-slot centered progress
The source that changes the left address and the source that changes the right
address are orthogonal. Conditional centering on the opposite address recovers
the exact first-order degree bound without the factor for resampling. -/

@[expose] public section
namespace Collision
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B I : Type} [DecidableEq X] [Fintype Y]

/-- The coefficient generated at the left address of a pair in one query. -/
def diagSource (O : Query X Y Q) (f : (X → Y) → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) : Q → ℂ :=
  𝔼 a, let G := update (update H p.right z) p.left a
       changed O G p.left z (centerVec f p.right G)

theorem diagSource_off (O : Query X Y Q) (f : (X → Y) → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (q : Q) (hq : O.address q ≠ some p.left) :
    diagSource O f p H z q = 0 := by
  simp [diagSource, changed, shiftAt, O.perm_update_symm _ _ _ q hq]

private theorem diag_left (O : Query X Y Q) (f : (X → Y) → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (q : Q) (hq : O.address q ≠ some p.right) :
    diagVec (fun G => shiftAt O G (f G)) p H z q =
      shiftAt O (update (update H p.left z) p.right z) (diagVec f p H z) q +
      diagSource O f p H z q := by
  rw [diagVec, diagVec, update_comm p.distinct]
  simp only [diagSource, centerVec, Pi.sub_apply, expect_apply, shiftAt, changed, update_idem,
    expect_sub_distrib, O.perm_update_symm _ _ _ q hq]
  abel

theorem diagVec_query (O : Query X Y Q) (f : (X → Y) → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) :
    diagVec (fun G => shiftAt O G (f G)) p H z =
      shiftAt O (update (update H p.left z) p.right z) (diagVec f p H z) +
      (diagSource O f p H z + diagSource O f p.swap H z) := by
  funext q
  simp only [Pi.add_apply]
  by_cases hq : O.address q = some p.right
  · have hne : O.address q ≠ some p.left := by rw [hq]; exact fun h => p.distinct (Option.some.inj h).symm
    rw [diagSource_off O f p H z q hne, zero_add]
    have h := diag_left O f p.swap H z q hne
    simpa only [shiftAt, diagVec_apply, diagDiff_swap, show p.swap.left = p.right from rfl,
      show p.swap.right = p.left from rfl, update_comm p.distinct.symm] using h
  · rw [diagSource_off O f p.swap H z q hq, add_zero]
    exact diag_left O f p H z q hq

variable [Fintype Q]

theorem mass_diagSources (O : Query X Y Q) (f : (X → Y) → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) :
    mass (diagSource O f p H z + diagSource O f p.swap H z) =
      mass (diagSource O f p H z) + mass (diagSource O f p.swap H z) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hq : O.address q = some p.left
  · have hne : O.address q ≠ some p.swap.left := by
      rw [hq]; exact fun h => p.distinct (Option.some.inj h)
    simp [diagSource_off O f p.swap H z q hne]
  · simp [diagSource_off O f p H z q hq]

variable [Nonempty Y]

omit [DecidableEq X] in
theorem mass_expect_le (v : Y → Q → ℂ) : mass (𝔼 a, v a) ≤ 𝔼 a, mass (v a) := by
  unfold mass
  rw [expect_sum_comm]
  refine sum_le_sum fun q _ => ?_
  rw [expect_apply]
  have h : ‖𝔼 a, v a q‖ ≤ 𝔼 a, ‖v a q‖ := RCLike.norm_expect_le (K := ℂ)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  let μ := 𝔼 a, ‖v a q‖
  have aux : 0 ≤ 𝔼 a, (‖v a q‖ ^ 2 - 2 * μ * ‖v a q‖ + μ ^ 2) :=
    expect_nonneg fun a _ => by nlinarith only [sq_nonneg (‖v a q‖ - μ)]
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect] at aux
  dsimp [μ] at aux
  linarith



variable [Fintype X]

/-- Jensen at the changed address, then a fresh-table exchange at both addresses. -/
theorem diagSource_le (O : Query X Y Q) (f : (X → Y) → Q → ℂ) (p : AddressPair X) :
    (𝔼 H, 𝔼 z, mass (diagSource O f p H z)) ≤
      4 * (𝔼 H, O.sector p.left (centerVec f p.right H)) := by
  let F (G : X → Y) := O.sector p.left (centerVec f p.right G)
  have h (H : X → Y) (z : Y) : mass (diagSource O f p H z) ≤
      4 * 𝔼 a, F (update (update H p.right z) p.left a) := by
    unfold diagSource
    apply (mass_expect_le _).trans
    rw [mul_expect]
    exact expect_le_expect fun a _ => mass_changed O _ _ _ _
  apply (expect_le_expect (s := (univ : Finset (X → Y))) fun H _ =>
    expect_le_expect (s := (univ : Finset Y)) fun z _ => h H z).trans
  simp only [← mul_expect]
  rw [resample p.right (fun G => 𝔼 a, F (update G p.left a)),
    resample p.left F]

variable [Fintype B]

/-- The sharp one-address degree estimate for all Kraus histories together. -/
theorem Circuit.centerVec_le {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hinit : ∑ b, mass (init b) ≤ 1) :
    (𝔼 H, ∑ i, ∑ h, mass (centerVec (fun G => P.run init G h) i H)) ≤ (t : ℝ) := by
  have hd (h : History B t) (q : Q) :
      (∑ i, 𝔼 H, ‖centerVec (fun G => P.run init G h) i H q‖ ^ 2) ≤
      t * 𝔼 H, ‖P.run init H h q‖ ^ 2 := by
    let f := fun H => P.run init H h q
    have hf : f ∈ Degree.atMost X Y ℂ t :=
      Degree.postcompose (LinearMap.proj q) (P.run_degree init h)
    have he := Degree.influence_of_degree hf
    simp_rw [Degree.resample_energy, ← mul_sum] at he
    simp only [centerVec_apply]
    unfold Degree.energy at he
    dsimp [f] at he
    linarith
  unfold mass
  simp only [expect_sum_comm]
  rw [sum_comm]
  have hsum (h : History B t) :
      (∑ i, ∑ q, 𝔼 H, ‖centerVec (fun G => P.run init G h) i H q‖ ^ 2) ≤
      ∑ q, t * 𝔼 H, ‖P.run init H h q‖ ^ 2 := by
    rw [sum_comm]
    exact sum_le_sum fun q _ => hd h q
  refine (sum_le_sum fun h _ => hsum h).trans ?_
  simp only [← mul_sum, ← expect_sum_comm]
  exact (mul_le_mul_of_nonneg_left
    (expect_le univ_nonempty fun H _ => (P.run_mass_le init H).trans hinit)
    (Nat.cast_nonneg t : 0 ≤ (t : ℝ))).trans_eq (mul_one _)



/-- The two query sources account for at most four units per previous query
when the factor of two for ordered pairs is removed. -/
theorem Circuit.diagSources_le {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hinit : ∑ b, mass (init b) ≤ 1) (O : Query X Y Q) :
    (∑ p, 𝔼 H, 𝔼 z, ∑ h,
        mass (diagSource O (fun G => P.run init G h) p H z +
              diagSource O (fun G => P.run init G h) p.swap H z)) / 2 ≤ 4 * (t : ℝ) := by
  let f (h : History B t) (G : X → Y) := P.run init G h
  let v (H : X → Y) (i : X) (h : History B t) := centerVec (f h) i H
  have h (p : AddressPair X) (h : History B t) :
      (𝔼 H, 𝔼 z, mass (diagSource O (f h) p H z + diagSource O (f h) p.swap H z)) ≤
      4 * 𝔼 H, (O.sector p.left (v H p.right h) + O.sector p.right (v H p.left h)) := by
    simp only [mass_diagSources, expect_add_distrib, mul_add]
    exact add_le_add (diagSource_le O (f h) p) (diagSource_le O (f h) p.swap)
  simp only [expect_sum_comm]
  apply div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  refine (sum_le_sum fun p _ => sum_le_sum fun e _ => h p e).trans ?_
  simp only [← mul_sum, ← expect_sum_comm]
  have hsum := expect_le_expect (s := (univ : Finset (X → Y))) fun H _ =>
    O.pair_sector_sum_le (v H)
  simp only [← mul_expect] at hsum
  apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4)).trans
  have he : (𝔼 H, ∑ i, ∑ h, mass (v H i h)) ≤ (t : ℝ) := P.centerVec_le init hinit
  linarith

variable [Fintype I]

/-- Weighted direct-sum norm of a vector array on unordered address pairs. -/
def diagArrayNorm (u : AddressPair X → (X → Y) → Y → I → Q → ℂ) : ℝ :=
  √((∑ p, 𝔼 H, 𝔼 z, ∑ h, mass (u p H z h)) / 2)

omit [Nonempty Y] in
theorem diagArrayNorm_add (u v : AddressPair X → (X → Y) → Y → I → Q → ℂ) :
    diagArrayNorm (u + v) ≤ diagArrayNorm u + diagArrayNorm v := by
  let pack (w : AddressPair X → (X → Y) → Y → I → Q → ℂ) :
      PiLp 2 (fun _ : AddressPair X × (X → Y) × Y × I × Q => ℂ) :=
    WithLp.toLp 2 fun ⟨p,H,z,h,q⟩ => w p H z h q
  have he (w : AddressPair X → (X → Y) → Y → I → Q → ℂ) :
      diagArrayNorm w = ‖pack w‖ / √(Fintype.card Y * Fintype.card (X → Y) * 2 : ℝ) := by
    simp only [diagArrayNorm, mass, Fintype.expect_eq_sum_div_card, ← sum_div, div_div]
    rw [Real.sqrt_div (by positivity)]
    simp [pack, PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
  rw [he, he, he, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (pack u) (pack v)) (Real.sqrt_nonneg _)

omit [Nonempty Y] in
theorem Circuit.diagonal_eq {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    P.diagonal init = diagArrayNorm (fun p H z h => diagVec (fun G => P.run init G h) p H z) := by
  rw [diagonal, Circuit.diagMoment, diagMoment_eq]
  simp only [Fintype.sum_prod_type, diagArrayNorm, mass, diagVec_apply]

/-- Sharp one-query growth of the centered amplitude for an actual circuit. -/
theorem Circuit.diagonal_step {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hinit : ∑ b, mass (init b) ≤ 1) (O : Query X Y Q) (K : Instrument Q Q B) :
    (P.step O K).diagonal init ≤ P.diagonal init + 2 * √(t : ℝ) := by
  let f (h : History B t) (G : X → Y) := P.run init G h
  let g (h : History B t) (G : X → Y) := shiftAt O G (f h G)
  let a (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t) :=
    shiftAt O (update (update H p.left z) p.right z) (diagVec (f h) p H z)
  let b (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t) :=
    diagSource O (f h) p H z + diagSource O (f h) p.swap H z
  have hq : (fun p H z h => diagVec (g h) p H z) = a + b := by
    funext p H z h
    exact diagVec_query O (f h) p H z
  have hc : (P.step O K).diagonal init ≤
      diagArrayNorm (fun p H z h => diagVec (g h) p H z) := by
    rw [diagonal_eq]
    unfold diagArrayNorm
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
    refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun z _ => ?_
    change (∑ hb : History B t × B, mass (diagVec (fun G => K.map hb.2 (g hb.1 G)) p H z)) ≤ _
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun h _ => ?_
    simp_rw [diagVec_map]
    exact K.trace_le _
  rw [hq] at hc
  refine (hc.trans (diagArrayNorm_add a b)).trans ?_
  apply add_le_add
  · rw [diagonal_eq]
    simp only [diagArrayNorm, a, f, shift_mass, le_refl]
  · apply (Real.sqrt_le_sqrt (P.diagSources_le init hinit O)).trans
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by norm_num]



/-- No pair coefficient is present before the first query. -/
@[simp] theorem Circuit.diagonal_start (init : B → Q → ℂ) :
    (Circuit.start (X := X) (Y := Y)).diagonal init = 0 := by
  simp [diagonal, Circuit.diagMoment, Collision.diagMoment, diagDiff, Degree.center,
    Degree.average, Circuit.run]

/-- Exact sum of the per-query upper bounds. -/
theorem Circuit.diagonal_sum {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hinit : ∑ b, mass (init b) ≤ 1) :
    P.diagonal init ≤ 2 * ∑ r ∈ range t, √(r : ℝ) := by
  induction P with
  | start => simp
  | @step t P O K ih =>
    apply (P.diagonal_step init hinit O K).trans
    rw [sum_range_succ, mul_add]
    exact add_le_add ih le_rfl

/-- A discrete version of trapezoid integration. The unaccounted part in
the one-step inequality is the cube of a nonnegative difference divided by three. -/
theorem sqrt_sum_trapezoid (t : ℕ) :
    2 * (∑ r ∈ range t, √(r : ℝ)) + √(t : ℝ) ≤ (4/3 : ℝ) * t * √(t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    push_cast
    let a := √(t : ℝ)
    let b := √((t : ℝ) + 1)
    have ha : a^2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
    have hb : b^2 = (t : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have h : 0 ≤ b - a := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hid : 4 * (((t : ℝ) + 1) * b - t * a) - 3 * (a + b) = (b-a)^3 := by
      linear_combination -(b - 3 * a) * hb + (a - 3 * b) * ha
    have hp := pow_nonneg h 3
    dsimp only [a, b] at hid hp
    linarith only [ih, hid, hp]

/-- The centered norm with the extractor's additive error already included.
This is the short-run estimate (Q). -/
theorem Circuit.diagonal_cubic {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ)
    (hinit : ∑ b, mass (init b) ≤ 1) (ht : 2 ≤ t) :
    √2 + P.diagonal init ≤ (4/3 : ℝ) * t * √(t : ℝ) := by
  have h : √2 ≤ √(t : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast ht)
  rw [add_comm]
  exact (add_le_add (P.diagonal_sum init hinit) h).trans (sqrt_sum_trapezoid t)

/-- One query cannot create a component depending on two distinct cells. -/
theorem Circuit.diagonal_one (P : Circuit X Y Q B 1) (init : B → Q → ℂ)
    (hinit : ∑ b, mass (init b) ≤ 1) : P.diagonal init = 0 := by
  apply le_antisymm _ (P.diagonal_nonneg init)
  simpa using P.diagonal_sum init hinit

end
end Collision
