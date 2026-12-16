module

public import Collision.Extraction

/-! # One compressed query (Proposition 2.2)

Fix the queried address and the labels of all other cells. A collision can be created
in this slice only by entering the set `L` of labels already present outside the cell.
We allow an arbitrary norm-preserving response operation for each label. -/

@[expose] public section

namespace Collision.QueryBound

open scoped BigOperators
open Collision.Extraction

variable {Y E : Type*} [Fintype Y] [Nonempty Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Amplitudes on one database cell, including the blank symbol. -/
abbrev Cell (Y E : Type*) := PiLp 2 (fun _ : Option Y => E)

/-- The uniform compressed-oracle involution, extended to inputs with a blank amplitude. -/
noncomputable def comp (f : Cell Y E) : Cell Y E := WithLp.toLp 2 fun
  | none => √(Fintype.card Y) • mean (fun y => f (some y))
  | some y => (f (some y) - mean (fun z => f (some z))) + (√(Fintype.card Y))⁻¹ • f none

/-- Restriction to a finite set of ordinary labels. -/
noncomputable def restrict (L : Finset Y) (f : Cell Y E) : PiLp 2 (fun _ : L => E) :=
  WithLp.toLp 2 fun y => f (some y.val)

private theorem scale_blank (v : E) :
    Fintype.card Y * ‖(√(Fintype.card Y))⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hp : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
    Real.sq_sqrt hp.le, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

private theorem sum_centered (g : Y → E) : (∑ y, (g y - mean g)) = 0 := by
  simp [mean, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    Fintype.card_ne_zero]

private theorem add_to_centered (g : Y → E) (v : E) :
    (∑ y, ‖g y - mean g + v‖ ^ 2) = (∑ y, ‖g y - mean g‖ ^ 2) + Fintype.card Y * ‖v‖ ^ 2 := by
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    sum_centered, inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- `comp` preserves the cell norm for every input, including nonphysical states. -/
theorem norm_comp (f : Cell Y E) : ‖comp f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, comp]
  rw [add_to_centered, scale_blank (Y := Y), norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [split_mean (fun y => f (some y))]

private theorem restrict_diff (L : Finset Y) (f : Cell Y E) :
    ‖restrict L (comp f) - restrict L f‖ ≤ √(2 * L.card / Fintype.card Y) * ‖f‖ := by
  let g (y : Y) := f (some y)
  let v := (√(Fintype.card Y))⁻¹ • f none
  have hp : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hper (x : L) : (restrict L (comp f) - restrict L f) x = v - mean g := by
    change g x - mean g + v - g x = _
    abel
  have hdiff : ‖restrict L (comp f) - restrict L f‖ ^ 2 = L.card * ‖v - mean g‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, hper, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  have hsum : ‖f‖ ^ 2 = ‖f none‖ ^ 2 + ∑ y, ‖g y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  have hdist : ‖v - mean g‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖mean g‖ ^ 2) := by
    have h := sq_nonneg ‖v + mean g‖
    rw [norm_add_sq_real] at h
    rw [norm_sub_sq_real]
    linarith
  have hscaled : Fintype.card Y * ‖v - mean g‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 := by
    nlinarith only [hsum, scale_blank (Y := Y) (f none), mean_energy_le g,
      mul_le_mul_of_nonneg_left hdist hp.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hdiff, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left hscaled (Nat.cast_nonneg (α := ℝ) L.card)]

/-- A fixed-address uncompressed oracle runs a response operation without changing
that cell's label. -/
noncomputable def controlled (V : Option Y → E → E) (f : Cell Y E) : Cell Y E :=
  WithLp.toLp 2 (fun y => V y (f y))

/-- A compressed query restricted to a fixed address and fixed outside database. -/
noncomputable def query (V : Option Y → E → E) (f : Cell Y E) : Cell Y E :=
  comp (controlled V (comp f))

/-- One-query amplitude increase on a slice. The result allows arbitrary input on `L`. -/
theorem one_query (L : Finset Y) (V : Option Y → E → E) (hV : ∀ y v, ‖V y v‖ = ‖v‖)
    (f : Cell Y E) :
    ‖restrict L (query V f)‖ ≤ ‖restrict L f‖ + 2 * √(2 * L.card / Fintype.card Y) * ‖f‖ := by
  let k := √(2 * L.card / Fintype.card Y)
  have step (g : Cell Y E) : ‖restrict L (comp g)‖ ≤ ‖restrict L g‖ + k * ‖g‖ :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right (restrict_diff L g) _)
  have hnorm (g : Cell Y E) : ‖controlled V g‖ = ‖g‖ := by
    simp only [PiLp.norm_eq_of_L2, controlled, hV]
  have hrest (g : Cell Y E) : ‖restrict L (controlled V g)‖ = ‖restrict L g‖ := by
    simp only [PiLp.norm_eq_of_L2, restrict, controlled, PiLp.toLp_apply, hV]
  have h := step (controlled V (comp f))
  rw [hrest, hnorm, norm_comp] at h
  change _ ≤ ‖restrict L f‖ + 2 * k * ‖f‖
  unfold query
  linarith [step f]

/-- The collision amplitude in a slice. An existing outside collision accepts every label. -/
noncomputable def collisionPart (already : Bool) (L : Finset Y) (f : Cell Y E) : ℝ :=
  if already then ‖f‖ else ‖restrict L f‖

private theorem norm_query (V : Option Y → E → E) (hV : ∀ y v, ‖V y v‖ = ‖v‖)
    (f : Cell Y E) : ‖query V f‖ = ‖f‖ := by
  rw [query, norm_comp]
  simpa only [PiLp.norm_eq_of_L2, controlled, hV] using norm_comp f

private noncomputable def length {I : Type*} [Fintype I] (a : I → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 a : PiLp 2 (fun _ : I => ℝ))‖

private theorem length_eq {I : Type*} [Fintype I] (a : I → ℝ) :
    length a = √(∑ i, a i ^ 2) := by simp [length, PiLp.norm_eq_of_L2, Real.norm_eq_abs]

/-- The one-query bound in the orthogonal direct sum over addresses and outside
configurations. A slice beyond the support cutoff can have arbitrary forbidden labels. -/
theorem one_query_slices {I : Type*} [Fintype I] (t : ℕ) (old : I → Bool) (L : I → Finset Y)
    (V : I → Option Y → E → E) (hV : ∀ i y v, ‖V i y v‖ = ‖v‖) (f : I → Cell Y E)
    (support : ∀ i, (L i).card ≤ t ∨ f i = 0) :
    √(∑ i, collisionPart (old i) (L i) (query (V i) (f i)) ^ 2) ≤
      √(∑ i, collisionPart (old i) (L i) (f i) ^ 2) +
      2 * √(2 * t / Fintype.card Y) * √(∑ i, ‖f i‖ ^ 2) := by
  let a (i : I) := collisionPart (old i) (L i) (f i)
  let b (i : I) := collisionPart (old i) (L i) (query (V i) (f i))
  let n (i : I) := ‖f i‖
  let c : ℝ := 2 * √(2 * t / Fintype.card Y)
  have hc : 0 ≤ c := by positivity
  have hb (i : I) : 0 ≤ b i := by simp [b, collisionPart]; split <;> positivity
  have step (i : I) : b i ≤ (a + c • n) i := by
    change collisionPart _ _ _ ≤ collisionPart _ _ _ + c * ‖f i‖
    cases old i
    · simp only [collisionPart, Bool.false_eq_true, ite_false]
      apply (one_query (L i) (V i) (hV i) (f i)).trans
      rcases support i with hi | hi
      · have hroot : √(2 * (L i).card / Fintype.card Y) ≤ √(2 * t / Fintype.card Y) := by
          apply Real.sqrt_le_sqrt
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by norm_num)) (by positivity)
        dsimp [c]
        gcongr
      · simp [hi]
    · simp only [collisionPart, ite_true, norm_query _ (hV i)]
      exact le_add_of_nonneg_right (mul_nonneg hc (norm_nonneg _))
  have hlen : length b ≤ length (a + c • n) := by
    rw [length_eq, length_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hb i) (step i) 2)
  calc
    _ = length b := (length_eq _).symm
    _ ≤ length (a + c • n) := hlen
    _ ≤ length a + c * length n := by
      simpa only [length, WithLp.toLp_add, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc]
        using norm_add_le (WithLp.toLp 2 a : PiLp 2 (fun _ : I => ℝ)) (c • WithLp.toLp 2 n)
    _ = _ := by rw [length_eq, length_eq]

/-- Summing the one-query estimate and applying Lemma 2.1 gives an explicit constant
in the query-only branch, including `T = 0`. -/
theorem query_only_of_steps (T M : ℕ) (hM : 0 < M) (a : ℕ → ℝ) (p : ℝ)
    (hzero : a 0 = 0) (hstep : ∀ t < T, a (t+1) ≤ a t + 2 * √(2 * t / M))
    (hextract : √p ≤ a T + √(2 / M)) : p ≤ 8 * (T + 1 : ℝ) ^ 3 / M := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  let k : ℝ := √(2 * (T + 1 : ℝ) / M)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 = 2 * (T + 1 : ℝ) / M := Real.sq_sqrt (by positivity)
  have htime : ∀ t ≤ T, a t ≤ 2 * t * k := by
    intro t ht
    induction t with
    | zero => simp [hzero]
    | succ t ih =>
      have hroot : √(2 * t / M) ≤ k := by
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (show t ≤ T + 1 by omega)) (by norm_num)) hm.le
      have := hstep t (by omega)
      have := ih (by omega)
      push_cast
      linarith
  have hk1 : √(2 / (M : ℝ)) ≤ k := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) T]) hm.le
  have hfinal : √p ≤ (2 * T + 1) * k := by linarith [htime T le_rfl]
  have ht : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hfactor : (2 * (T : ℝ) + 1) ^ 2 ≤ (2 * (T + 1)) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    p ≤ (√p) ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
    _ ≤ ((2 * T + 1) * k) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfinal _
    _ = (2 * T + 1) ^ 2 * (2 * (T + 1) / M) := by rw [mul_pow, hk2]
    _ ≤ (2 * (T + 1)) ^ 2 * (2 * (T + 1) / M) := by gcongr
    _ = _ := by ring

end Collision.QueryBound
