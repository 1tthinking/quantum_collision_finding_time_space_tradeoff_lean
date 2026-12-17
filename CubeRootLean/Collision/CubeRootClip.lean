module

public import Collision.CubeRootChanges
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! # Clipping the old-record scales

For a fixed label, first truncate the scales to a coordinate interval
and then project radially onto a Euclidean ball. Both operations are
nonexpansive in the sum of squared differences. The squared coordinate
and joint caps are `K/N` and `Km/N`, with `N` the size of the label set.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Matrix
open scoped BigOperators
noncomputable section

variable {I Y J L : Type} [Fintype I] {c r : ℝ}

def shrink (r : ℝ) (u : I → ℝ) : ℝ :=
  if √(∑ i, u i ^ 2) ≤ r then 1 else r / √(∑ i, u i ^ 2)

private theorem shrink_bounds (hr : 0 ≤ r) (u : I → ℝ) :
    0 ≤ shrink r u ∧ shrink r u ≤ 1 := by
  unfold shrink
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · rename_i h
    exact ⟨by positivity, (div_le_one (hr.trans_lt (lt_of_not_ge h))).mpr (le_of_not_ge h)⟩

def radial (r : ℝ) (u : I → ℝ) (i : I) := shrink r u * u i

private theorem radial_sq (hr : 0 ≤ r) (u : I → ℝ) :
    ∑ i, radial r u i ^ 2 ≤ r ^ 2 := by
  have hu : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [radial, mul_pow, ← mul_sum]
  unfold shrink
  split
  · rename_i h
    rw [one_pow, one_mul]
    exact (Real.sqrt_le_iff.mp h).2
  · rename_i h
    have hp : 0 < ∑ i, u i ^ 2 := sqrt_pos.mp (hr.trans_lt (lt_of_not_ge h))
    rw [div_pow, sq_sqrt hu, div_mul_cancel₀ _ hp.ne']

private theorem radial_inner (hr : 0 ≤ r) (u v : I → ℝ) (hv : ∑ i, v i ^ 2 ≤ r ^ 2) :
    ∑ i, (u i - radial r u i) * (v i - radial r u i) ≤ 0 := by
  have h : ∑ i, (u i - radial r u i) * (v i - radial r u i) =
      (1 - shrink r u) * ((∑ i, u i * v i) - shrink r u * (∑ i, u i ^ 2)) := by
    rw [mul_sum (a := shrink r u), ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by unfold radial; ring
  rw [h]
  have hsh := (shrink_bounds hr u).2
  unfold shrink
  split
  · simp
  · rename_i h
    have hu := hr.trans_lt (lt_of_not_ge h)
    rw [shrink, ite_eq_right h] at hsh
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsh)
    apply sub_nonpos.mpr
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ u v).trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hr, hv⟩) hu.le).trans_eq ?_
    have hs := sq_sqrt (show 0 ≤ ∑ i, u i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _)
    rw [div_mul_eq_mul_div, eq_div_iff hu.ne']
    linear_combination r * hs

private theorem radial_nonexpansive (hr : 0 ≤ r) (u v : I → ℝ) :
    ∑ i, (radial r u i - radial r v i) ^ 2 ≤ ∑ i, (u i - v i) ^ 2 := by
  have hu := radial_inner hr u _ (radial_sq hr v)
  have hv := radial_inner hr v _ (radial_sq hr u)
  have h : (∑ i, (u i - v i) ^ 2) =
      (∑ i, (radial r u i - radial r v i) ^ 2) +
      (∑ i, ((u i - radial r u i) - (v i - radial r v i)) ^ 2) -
      2 * ((∑ i, (u i - radial r u i) * (radial r v i - radial r u i)) +
        (∑ i, (v i - radial r v i) * (radial r u i - radial r v i))) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  apply le_sub_iff_add_le.mpr
  exact add_le_add le_rfl ((mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2)
    (add_nonpos hu hv)).trans (sum_nonneg fun _ _ => sq_nonneg _))

def truncateScale (c x : ℝ) := min (max x 0) c

private theorem truncateScale_nonexpansive (c x y : ℝ) :
    (truncateScale c x - truncateScale c y)^2 ≤ (x - y)^2 := by
  have h : |truncateScale c x - truncateScale c y| ≤ |x - y| :=
    (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (abs_max_sub_max_le_abs x y 0) (by simp))
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Coordinate clipping followed by radial clipping, in that order. -/
def clip (c r : ℝ) (u : I → ℝ) : I → ℝ :=
  radial r (fun i => truncateScale c (u i))

theorem clip_nonexpansive (c : ℝ) (hr : 0 ≤ r) (u v : I → ℝ) :
    ∑ i, (clip c r u i - clip c r v i)^2 ≤ ∑ i, (u i - v i)^2 :=
  (radial_nonexpansive hr _ _).trans (sum_le_sum fun i _ =>
    truncateScale_nonexpansive c (u i) (v i))

theorem clip_bounds (hc : 0 ≤ c) (hr : 0 ≤ r) (u : I → ℝ) (i : I) :
    0 ≤ clip c r u i ∧ clip c r u i ≤ c ∧ clip c r u i ≤ max (u i) 0 := by
  have ht : 0 ≤ truncateScale c (u i) := le_min (le_max_right _ _) hc
  have hs := shrink_bounds hr (fun j => truncateScale c (u j))
  have h := mul_le_of_le_one_left ht hs.2
  exact ⟨mul_nonneg hs.1 ht, h.trans (min_le_right _ _), h.trans (min_le_left _ _)⟩

theorem clip_sq (c : ℝ) (hr : 0 ≤ r) (u : I → ℝ) :
    ∑ i, clip c r u i ^ 2 ≤ r ^ 2 := radial_sq hr _

theorem clip_eq (hc : 0 ≤ c) (hr : 0 ≤ r) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
    (h : ∑ i, u i ^ 2 ≤ r ^ 2) (i : I) (hi : u i ≤ c) :
    clip c r u i = u i := by
  have ht : ∑ j, truncateScale c (u j) ^ 2 ≤ r ^ 2 := by
    apply le_trans _ h
    refine sum_le_sum fun j _ => ?_
    rw [truncateScale, max_eq_left (hu j)]
    exact pow_le_pow_left₀ (le_min (hu j) hc) (min_le_left _ _) 2
  simp only [clip, radial, shrink, ite_eq_left (Real.sqrt_le_iff.mpr ⟨hr, ht⟩), one_mul]
  rw [truncateScale, max_eq_left (hu i), min_eq_left hi]

section Labels
variable [Fintype Y] {K m : ℝ} {p : I → Y → ℝ}

/-- The target scales for one label. Set the input probabilities to zero
at the sampled positions. -/
def clipScale (K m : ℝ) (p : I → Y → ℝ) (y : Y) : I → ℝ :=
  clip √(K / Fintype.card Y) √(K * m / Fintype.card Y) (fun i => √(p i y))

theorem clipScale_bounds (K m : ℝ) (p : I → Y → ℝ) (y : Y) (i : I) :
    0 ≤ clipScale K m p y i ∧ clipScale K m p y i ≤ √(K / Fintype.card Y) ∧
      clipScale K m p y i ≤ √(p i y) := by
  simpa only [clipScale, max_eq_left (Real.sqrt_nonneg _)] using
    clip_bounds (Real.sqrt_nonneg (K / Fintype.card Y))
      (Real.sqrt_nonneg (K * m / Fintype.card Y)) (fun i => √(p i y)) i

theorem clipScale_sq (hK : 0 ≤ K) (hm : 0 ≤ m) (p : I → Y → ℝ) (y : Y) :
    ∑ i, clipScale K m p y i ^ 2 ≤ K * m / Fintype.card Y := by
  refine (clip_sq _ (sqrt_nonneg _) _).trans_eq ?_
  exact sq_sqrt (by positivity)

theorem clipScale_zero (K m : ℝ) (y : Y) (i : I) (h : p i y = 0) :
    clipScale K m p y i = 0 := by
  have hb := clipScale_bounds K m p y i
  exact le_antisymm (by simpa only [h, sqrt_zero] using hb.2.2) hb.1

theorem clipScale_nonexpansive (K m : ℝ) (p p' : I → Y → ℝ) (y : Y) :
    ∑ i, (clipScale K m p y i - clipScale K m p' y i)^2 ≤
      ∑ i, (√(p i y) - √(p' i y))^2 :=
  clip_nonexpansive _ (sqrt_nonneg _) _ _

/-- The two causes of clipping at an address. -/
def badLabels (K m : ℝ) (p : I → Y → ℝ) (i : I) : Finset Y :=
  univ.filter fun y =>
    K / Fintype.card Y < p i y ∨ K * m / Fintype.card Y < ∑ j, p j y

theorem clipScale_eq_of_notMem (hK : 0 ≤ K) (hm : 0 ≤ m) (hp : ∀ i y, 0 ≤ p i y)
    {i : I} {y : Y} (h : y ∉ badLabels K m p i) :
    clipScale K m p y i = √(p i y) := by
  simp only [badLabels, mem_filter, mem_univ, true_and, not_or, not_lt] at h
  refine clip_eq (sqrt_nonneg _) (sqrt_nonneg _) (fun j => √(p j y)) (fun _ => sqrt_nonneg _)
    ?_ i (sqrt_le_sqrt h.1)
  simp only [sq_sqrt (hp _ y), sq_sqrt (by positivity : 0 ≤ K * m / Fintype.card Y)]
  exact h.2

/-- Under the retained-string mass bound, at most a `17/K` fraction of
labels at each index can be affected. -/
theorem badLabels_card_le [Nonempty Y] (hK : 0 < K) (hm : 0 < m) (hp : ∀ i y, 0 ≤ p i y)
    (hrow : ∀ i, ∑ y, p i y ≤ 1) (htotal : ∑ i, ∑ y, p i y ≤ 16 * m) (i : I) :
    ((badLabels K m p i).card : ℝ) ≤ Fintype.card Y * (17 / K) := by
  have hN : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn (y : Y) : 0 ≤ ∑ j, p j y := sum_nonneg fun j _ => hp j y
  have h : ((badLabels K m p i).card : ℝ) * (K / Fintype.card Y) ≤ 17 := by
    calc
      _ = ∑ _y ∈ badLabels K m p i, K / Fintype.card Y := by simp
      _ ≤ ∑ y ∈ badLabels K m p i, (p i y + (∑ j, p j y) / m) := by
        refine sum_le_sum fun y hy => ?_
        rcases (mem_filter.mp hy).2 with h | h
        · exact h.le.trans (le_add_of_nonneg_right (div_nonneg (hn y) hm.le))
        · apply le_add_of_nonneg_of_le (hp i y)
          rw [le_div_iff₀ hm, div_mul_eq_mul_div]
          exact h.le
      _ ≤ ∑ y, (p i y + (∑ j, p j y) / m) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun y _ _ => add_nonneg (hp i y) (div_nonneg (hn y) hm.le))
      _ ≤ 17 := by
        rw [sum_add_distrib, ← sum_div, sum_comm (s := univ) (t := univ) (f := fun y j => p j y)]
        have ht := (div_le_iff₀ hm).mpr htotal
        linarith only [hrow i, ht]
  rw [← mul_div_assoc, le_div_iff₀ hK]
  rw [← mul_div_assoc, div_le_iff₀ hN] at h
  exact h.trans_eq (mul_comm ..)

end Labels

section Operators
open scoped Matrix.Norms.L2Operator
variable [Fintype Y] [Fintype J] [Fintype L] [DecidableEq L] {K m : ℝ}

/-- Nonexpansiveness gives (lip) for any family of stable local transitions
on fixed input and output matrices. -/
theorem clip_lip {E : Type} [NormedAddCommGroup E] (K m : ℝ) (p p' : I → Y → ℝ)
    (y : Y) (R : I → ℝ → E) (C : ℝ)
    (h : ∀ i s t, 0 ≤ s → 0 ≤ t → ‖R i s - R i t‖ ≤ C * |s - t|) :
    ∑ i, ‖R i (clipScale K m p y i) - R i (clipScale K m p' y i)‖ ^ 2 ≤
      C ^ 2 * ∑ i, (√(p i y) - √(p' i y)) ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (clipScale_nonexpansive K m p p' y) (sq_nonneg C))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (h i _ _
    (clipScale_bounds K m p y i).1 (clipScale_bounds K m p' y i).1) 2

/-- Right multiplication on rows is bounded by the Euclidean operator norm. -/
theorem vecMul_mass_le (R : Matrix J L ℂ) (x : J → ℂ) :
    mass (x ᵥ* R) ≤ ‖R‖^2 * mass x := by
  classical
  have h := Matrix.l2_opNorm_mulVec Rᴴ (WithLp.toLp 2 (star x))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖(WithLp.toLp 2 (Rᴴ *ᵥ star x) : EuclideanSpace ℂ L)‖^2 ≤ _ at h2
  simpa only [← Matrix.star_vecMul, Matrix.l2_opNorm_conjTranspose, mul_pow,
    PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp, Pi.star_apply, norm_star, mass] using h2

/-- The clipped scales give both operator inequalities of the old-record
lemma, before absorbing the factor `√N` into each record. -/
theorem clip_caps (hK : 0 ≤ K) (hm : 0 ≤ m) (p : I → Y → ℝ) (y : Y)
    (R : I → Matrix J L ℂ) (hR : ∀ i, ‖R i‖ ≤ clipScale K m p y i) :
    SingleCap R (K / Fintype.card Y) ∧ RightCap R (K * m / Fintype.card Y) := by
  have h (i : I) (x : J → ℂ) :
      mass (x ᵥ* R i) ≤ clipScale K m p y i ^ 2 * mass x :=
    (vecMul_mass_le _ _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hR i) 2) (by unfold mass; positivity))
  constructor
  · intro i x
    apply (h i x).trans
    apply mul_le_mul_of_nonneg_right _ (by unfold mass; positivity)
    have hv := clipScale_bounds K m p y i
    exact (pow_le_pow_left₀ hv.1 hv.2.1 2).trans_eq (sq_sqrt (by positivity))
  · intro x
    apply (sum_le_sum fun i _ => h i x).trans
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (clipScale_sq hK hm p y) (by unfold mass; positivity)

/-- With the record-label factor absorbed, these are the caps used for
averaging over a common uniform label in `ChangeSample`. -/
theorem clip_caps_scaled [Nonempty Y] (hK : 0 ≤ K) (hm : 0 ≤ m) (p : I → Y → ℝ) (y : Y)
    (R : I → Matrix J L ℂ) (hR : ∀ i, ‖R i‖ ≤ clipScale K m p y i) :
    SingleCap (fun i => √(Fintype.card Y : ℝ) • R i) K ∧
      RightCap (fun i => √(Fintype.card Y : ℝ) • R i) (K * m) := by
  have hN : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨h1, h2⟩ := clip_caps hK hm p y R hR
  have he (x : J → ℂ) (i : I) :
      mass (x ᵥ* (√(Fintype.card Y : ℝ) • R i)) =
        Fintype.card Y * mass (x ᵥ* R i) := by
    simp only [Matrix.vecMul_smul, mass, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, sq_sqrt hN.le, mul_sum]
  constructor
  · intro i x
    rw [he]
    apply (mul_le_mul_of_nonneg_left (h1 i x) hN.le).trans_eq
    rw [← mul_assoc, mul_div_cancel₀ _ hN.ne']
  · intro x
    simp_rw [he, ← mul_sum]
    apply (mul_le_mul_of_nonneg_left (h2 x) hN.le).trans_eq
    rw [← mul_assoc, mul_div_cancel₀ _ hN.ne']

/-- Clipping costs no error at a good label. At a bad label the new fit
has no more mass than the target, so the squared error is at most four
times the mass of that target. -/
theorem clip_fit_error {H : Type} [Fintype H] [DecidableEq Y] (hK : 0 ≤ K) (hm : 0 ≤ m)
    {p : I → Y → ℝ} (hp : ∀ i y, 0 ≤ p i y) (i : I) (y : Y)
    (X : Matrix H J ℂ) (A : Matrix H L ℂ) (hA : hs A = p i y * hs X)
    (R : ℝ → Matrix J L ℂ) (hR : ∀ s, 0 ≤ s → ‖R s‖ ≤ s) :
    hs (A - X * R (clipScale K m p y i)) ≤
      hs (A - X * R √(p i y)) + if y ∈ badLabels K m p i then 4 * hs A else 0 := by
  split
  · let s := clipScale K m p y i
    have hb := clipScale_bounds K m p y i
    have hc : ‖R s‖ ^ 2 ≤ p i y :=
      (pow_le_pow_left₀ (norm_nonneg _) ((hR s hb.1).trans hb.2.2) 2).trans_eq
        (sq_sqrt (hp i y))
    have hfit : hs (X * R s) ≤ hs A := by
      rw [hA, hs, hs, mul_sum]
      refine sum_le_sum fun a _ => (vecMul_mass_le (R s) (X a)).trans ?_
      exact mul_le_mul_of_nonneg_right hc (by unfold mass; positivity)
    have hneg : hs (-(X * R s)) = hs (X * R s) := by
      simp only [hs, mass, Matrix.neg_apply, norm_neg]
    rw [sub_eq_add_neg]
    apply (hs_add_le _ _).trans
    have he : 0 ≤ hs (A - X * R √(p i y)) := by unfold hs mass; positivity
    change 2 * (hs A + hs (-(X * R s))) ≤ _
    linarith only [hneg, hfit, he]
  · rename_i hy
    rw [clipScale_eq_of_notMem hK hm hp hy, add_zero]

end Operators

end
end Collision.CubeRoot
