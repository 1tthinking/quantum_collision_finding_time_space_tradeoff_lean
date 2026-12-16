module

public import Collision.SignedLiftDegree
import Mathlib.Tactic

/-! Sharp single-change estimate on arbitrary inputs. The average degree is
the sum of the squared distances to the successive degree cutoffs. -/
@[expose] public section
namespace Collision.SignedLift
open Finset Function TraceMoment Degree Submodule
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {X Y E F : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [Module ℚ≥0 F] [IsScalarTower ℚ≥0 ℂ F] [SMulCommClass ℂ ℚ≥0 F]

attribute [local instance low] realSpace realDim

omit [FiniteDimensional ℂ E] [IsScalarTower ℚ≥0 ℂ E] in
private theorem degree_lower {d : ℕ} {g : (X → Y) → E} (hg : g ∈ atMost X Y E (d+1)) :
    (∑ j, center j g) - (d+1) • g ∈ atMost X Y E d := by
  let L : ((X → Y) → E) →ₗ[ℂ] ((X → Y) → E) := (∑ j, center j) - (d+1) • LinearMap.id
  have hl (f) : L f = (∑ j, center j f) - (d+1) • f := by
    simp [L, LinearMap.sum_apply, add_smul]
  rw [← hl]
  apply (show atMost X Y E (d+1) ≤ (atMost X Y E d).comap L from ?_) hg
  apply Submodule.span_le.mpr
  rintro f ⟨s, hs, hf⟩
  change L f ∈ atMost X Y E d
  rw [hl]
  by_cases ht : s.card ≤ d
  · have h := of_depends ht hf
    exact (atMost X Y E d).sub_mem ((atMost X Y E d).sum_mem fun j _ => center_mem j h)
      ((atMost X Y E d).nsmul_mem h _)
  have he (j : X) (hj : j ∉ s) : center j f = 0 := by
    have hv (H : X → Y) (z : Y) : f (update H j z) = f H :=
      hf _ _ fun k hk => update_of_ne (fun h : k = j => hj (h ▸ hk)) _ _
    ext H
    change f H - (𝔼 z, f (update H j z)) = 0
    simp [hv]
  have ha (j : X) (hj : j ∈ s) : average j f ∈ atMost X Y E d := by
    apply of_depends (s := s.erase j) (by rw [card_erase_of_mem hj]; omega)
    intro H G h
    exact expect_congr rfl fun z _ => hf _ _ fun k hk => by
      by_cases he : k = j
      · simp [he]
      · simp [update_of_ne he, h k (mem_erase.mpr ⟨he,hk⟩)]
  rw [← sum_subset (subset_univ s) (f := fun j => center j f) (fun j _ hj => he j hj)]
  have hn : s.card = d+1 := by omega
  simp only [center, LinearMap.sub_apply, LinearMap.id_apply, sum_sub_distrib, sum_const, hn,
    sub_right_comm ((d+1) • f), sub_self, zero_sub]
  exact (atMost X Y E d).neg_mem ((atMost X Y E d).sum_mem ha)

abbrev cutoff (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : ℕ) : Submodule ℝ (Oracle X Y E) :=
  (hilbert X Y E d).restrictScalars ℝ

omit [FiniteDimensional ℂ E] [Nonempty Y] [Module ℚ≥0 E]
    [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E] in
private theorem cm : Monotone (cutoff X Y E) := fun _ _ h _ hx => hilbert_mono h hx

omit [FiniteDimensional ℂ E] in
private theorem orth_eigen {d : ℕ} {x : Oracle X Y E} (hx : x ∈ cutoff X Y E (d+1))
    (hp : x ∈ (cutoff X Y E d)ᗮ) :
    (∑ j, centeredOp E j x) = (d+1) • x := by
  let y := (∑ j, centeredOp E j x) - (d+1) • x
  have hy : y ∈ cutoff X Y E d := by
    change y.ofLp ∈ atMost X Y E d
    have hid : y.ofLp = (∑ j, center j x.ofLp) - (d+1) • x.ofLp := by
      let A := WithLp.linearEquiv 2 ℂ ((X → Y) → E)
      change A ((∑ j, centeredOp E j x) - (d+1) • x) = _
      rw [map_sub, map_sum, map_nsmul]
      rfl
    rw [hid]
    exact degree_lower hx
  have hyx := (mem_orthogonal _ _).mp hp y hy
  have h0 (j : X) : ⟪y, centeredOp E j x⟫ = 0 := by
    rw [real_inner_comm, ← centered_inner, real_inner_comm, centered_inner]
    exact (mem_orthogonal _ _).mp hp _ (center_mem j hy)
  apply sub_eq_zero.mp
  change y = 0
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  conv_lhs => rhs; unfold y
  rw [inner_sub_right, inner_sum, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right]
  simp only [h0, sum_const_zero, hyx, mul_zero, sub_zero]

private theorem cutoff_identity {d : ℕ} (x : Oracle X Y E) (hx : x ∈ cutoff X Y E d) :
    (∑ j, centeredOp E j x) = ∑ r ∈ range d, (x - (cutoff X Y E r).starProjection x) := by
  induction d generalizing x with
  | zero =>
    have hv (H G : X → Y) : x H = x G := by
      have hm : x.ofLp ∈ atMost X Y E 0 := hx
      clear hx
      change x.ofLp H = x.ofLp G
      generalize x.ofLp = f at hm ⊢
      induction hm using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨s,hs,hg⟩ := hg
        exact hg _ _ fun j hj => False.elim (by have := card_pos.mpr ⟨j,hj⟩; omega)
      | zero => rfl
      | add u v _ _ hu hv => simp [hu,hv]
      | smul a u _ hu => simp [hu]
    rw [range_zero, sum_empty]
    refine sum_eq_zero fun j _ => ?_
    ext H
    change x H - (𝔼 z, x (update H j z)) = 0
    simp_rw [hv (update H j _) H, Fintype.expect_const, sub_self]
  | succ d ih =>
    let L := cutoff X Y E
    let u := (L d).starProjection x
    let v := x-u
    have hu : u ∈ L d := starProjection_apply_mem _ _
    have hv : v ∈ L (d+1) := (L (d+1)).sub_mem hx (cm (Nat.le_succ d) hu)
    have hp : v ∈ (L d)ᗮ := sub_starProjection_mem_orthogonal _
    have he (r : ℕ) (hr : r ∈ range d) : (L r).starProjection v = 0 :=
      (starProjection_apply_eq_zero_iff _).mpr (orthogonal_le (cm (mem_range.mp hr).le) hp)
    rw [show x = u + v by dsimp [v]; abel]
    simp only [map_add, sum_add_distrib]
    rw [ih u hu, orth_eigen hv hp, sum_range_succ]
    change _ = (∑ r ∈ range d, (u + v - ((L r).starProjection u + (L r).starProjection v))) +
      (u + v - ((L d).starProjection u + (L d).starProjection v))
    rw [starProjection_eq_self_iff.mpr hu, (starProjection_apply_eq_zero_iff _).mpr hp, add_zero]
    have hf : (∑ r ∈ range d, (u + v - ((L r).starProjection u + (L r).starProjection v))) =
        ∑ r ∈ range d, ((u - (L r).starProjection u) + v) :=
      sum_congr rfl fun r hr => by rw [he r hr]; abel
    rw [hf, sum_add_distrib, sum_const, card_range, add_smul, one_smul]
    unfold L
    abel


def tail (x : Oracle X Y E) (r : ℕ) : ℝ := ‖x - (cutoff X Y E r).starProjection x‖ ^ 2

omit [Nonempty Y] [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E] in
private theorem tail_le (x y : Oracle X Y E) (r : ℕ) (hy : y ∈ cutoff X Y E r) :
    tail x r ≤ ‖x-y‖^2 := by
  let L := cutoff X Y E r
  have hp := starProjection_inner_eq_zero x _ (L.sub_mem (L.starProjection_apply_mem x) hy)
  rw [show x - y = (x - L.starProjection x) + (L.starProjection x - y) by abel,
    norm_add_sq_real, hp, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The expected degree is the sum of the losses from truncating the degree. -/
theorem q_eq_tails {d : ℕ} (x : Oracle X Y E) (hx : x ∈ cutoff X Y E d) :
    q x.ofLp = (∑ r ∈ range d, tail x r) / Fintype.card (X → Y) := by
  have h := congrArg (fun y => ⟪y, x⟫) (cutoff_identity x hx)
  rw [sum_inner, sum_inner] at h
  have ht (r) : ⟪x - (cutoff X Y E r).starProjection x, x⟫ = tail x r := by
    unfold tail
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, starProjection_inner_eq_zero
      _ _ ((cutoff X Y E r).starProjection_apply_mem x), sub_zero]
  have he (j) : ⟪centeredOp E j x, x⟫ / Fintype.card (X → Y) = energy (center j x.ofLp) := by
    rw [← centered_inner, real_inner_self_eq_norm_sq, ← energy_field]
    rfl
  simp_rw [ht] at h
  rw [← h, sum_div]
  exact sum_congr rfl fun j _ => (he j).symm

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E]
  [Module ℚ≥0 F] [IsScalarTower ℚ≥0 ℂ F] [SMulCommClass ℂ ℚ≥0 F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
private theorem apply_degree {b r : ℕ} (U : (X → Y) → E →L[ℂ] F)
    (hd : U ∈ atMost X Y _ b) {x : (X → Y) → E} (hx : x ∈ atMost X Y E r) :
    (fun H => U H (x H)) ∈ atMost X Y F (b+r) := by
  let L : (E →L[ℂ] F) →ₗ[ℂ] E →ₗ[ℂ] F := {
    toFun := fun A => A.toLinearMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact bilinear L hd hx

theorem q_apply_le {b : ℕ} (U : (X → Y) → E →L[ℂ] F)
    (hc : ∀ H v, ‖U H v‖ ≤ ‖v‖) (hd : U ∈ atMost X Y _ b) (g : (X → Y) → E) :
    q (fun H => U H (g H)) ≤ q g + b * energy g := by
  let A : Oracle X Y E → Oracle X Y F := fun x => WithLp.toLp 2 (fun H => U H (x H))
  let x : Oracle X Y E := WithLp.toLp 2 g
  have ha (y : Oracle X Y E) : ‖A y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact sum_le_sum fun H _ => pow_le_pow_left₀ (norm_nonneg _) (hc H (y H)) 2
  have h₀ (r : ℕ) : tail (A x) r ≤ ‖x‖^2 := by
    apply (tail_le _ 0 _ (Submodule.zero_mem _)).trans
    simpa only [sub_zero] using ha x
  have h₁ (r : ℕ) : tail (A x) (b+r) ≤ tail x r := by
    let y := (cutoff X Y E r).starProjection x
    have hy : A y ∈ cutoff X Y F (b+r) :=
      apply_degree U hd ((cutoff X Y E r).starProjection_apply_mem x)
    apply (tail_le _ _ _ hy).trans
    have he : A x - A y = A (x-y) := by
      ext H
      simp [A, PiLp.sub_apply]
    rw [he]
    exact ha _
  have hx : x ∈ cutoff X Y E (Fintype.card X) :=
    of_depends (s := univ) (by simp) (f := g) fun H G h => congrArg g (funext fun i => h i (mem_univ _))
  have hu : A x ∈ cutoff X Y F (b+Fintype.card X) := apply_degree U hd hx
  change q (A x).ofLp ≤ q x.ofLp + b * energy x.ofLp
  rw [q_eq_tails _ hu, q_eq_tails _ hx, energy_field, ← mul_div_assoc, ← add_div, sum_range_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [add_comm _ ((b:ℝ)*‖x‖^2)]
  exact add_le_add (by simpa using sum_le_sum (s := range b) (fun r _ => h₀ r))
    (sum_le_sum fun r _ => h₁ r)

/-- The first-difference bound (P2) for any pointwise contraction of degree b. -/
theorem P2 {b : ℕ} (U : (X → Y) → E →L[ℂ] F)
    (hc : ∀ H v, ‖U H v‖ ≤ ‖v‖) (hd : U ∈ atMost X Y _ b) (g : (X → Y) → E) :
    (∑ i, 𝔼 H, 𝔼 z, ‖U (update H i z) (g H) - U H (g H)‖^2) ≤
    8 * q g + 4 * b * energy g := by
  let f (H : X → Y) := U H (g H)
  have ha (H G : X → Y) : ‖U G (g H) - U H (g H)‖^2 ≤
      2 * (‖f G - f H‖^2 + ‖g G - g H‖^2) := by
    have he : U G (g H) - U H (g H) = (f G - f H) - U G (g G - g H) := by
      unfold f; rw [map_sub]; abel
    rw [he]
    have h := (norm_sub_le _ _).trans (add_le_add_right (hc G (g G - g H)) ‖f G - f H‖)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖f G - f H‖ - ‖g G - g H‖)]
  apply (sum_le_sum (s := univ) fun i _ => expect_le_expect (s := univ) fun H _ =>
    expect_le_expect (s := univ) fun z _ => ha H (update H i z)).trans
  simp only [← mul_expect, expect_add_distrib, resample_energy, ← mul_sum, sum_add_distrib]
  have h := q_apply_le U hc hd g
  change q f ≤ _ at h
  unfold q at h ⊢
  linarith

end
end Collision.SignedLift
