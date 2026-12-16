module

public import Collision.SignedLiftTrace
public import Collision.Anova
import Mathlib.Tactic

/-! The degree filtration induces the orthogonal decomposition needed by the
weighted flow. Its weighted cost dominates the sum of the centered energies. -/
@[expose] public section
namespace Collision.SignedLift
open Finset TraceMoment Degree Submodule
open scoped BigOperators RealInnerProductSpace
noncomputable section

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : ℕ → Submodule ℝ E)

def band (i : ℕ) : E →L[ℝ] E :=
  (L (i+1)).starProjection - (L i).starProjection

theorem band_mem (h : Monotone L) (i : ℕ) (x : E) : band L i x ∈ L (i+1) :=
  (L (i+1)).sub_mem (starProjection_apply_mem _ _) (h (Nat.le_succ _) (starProjection_apply_mem _ _))

theorem band_perp (h : Monotone L) (i : ℕ) {x : E} (hx : x ∈ L i) (y : E) :
    ⟪x, band L i y⟫ = 0 := by
  rw [band, sub_apply, inner_sub_right,
    ← inner_starProjection_left_eq_right, ← inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr hx,
    starProjection_eq_self_iff.mpr (h (Nat.le_succ _) hx), sub_self]

theorem band_orth (h : Monotone L) (i j : ℕ) (hne : i ≠ j) (x y : E) :
    ⟪band L i x, band L j y⟫ = 0 := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact band_perp L h j (h hij (band_mem L h i x)) y
  · rw [real_inner_comm]
    exact band_perp L h i (h hji (band_mem L h j y)) x

def bands {n : ℕ} (h : Monotone L) (hbot : L 0 = ⊥) (htop : L n = ⊤) :
    Grading (Fin n) E where
  level i := i
  part i := band L i
  orth i j hij := band_orth L h i j (fun he => hij (Fin.ext he))
  total x := by
    rw [Fin.sum_univ_eq_sum_range (fun i => band L i x)]
    simp only [band, sub_apply]
    rw [sum_range_sub (fun i => (L i).starProjection x), hbot, htop]
    simp
    exact starProjection_eq_self_iff.mpr trivial

end

section
variable {X Y E : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

local instance (priority := low) realSpace : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
local instance (priority := low) realDim : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E

abbrev Oracle (X Y E : Type) := Field (X → Y) E

def levels (X Y E : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : ℕ) :
    ℕ → Submodule ℝ (Oracle X Y E)
  | 0 => ⊥
  | n+1 => (hilbert X Y E (n*(2*b))).restrictScalars ℝ

omit [FiniteDimensional ℂ E] in
theorem level_mono (b : ℕ) : Monotone (levels X Y E b) := by
  apply monotone_nat_of_le_succ
  rintro (_|i)
  · exact bot_le
  · intro x hx
    exact hilbert_mono (Nat.mul_le_mul_right (2*b) (Nat.le_succ i)) hx

omit [FiniteDimensional ℂ E] in
theorem level_top {b : ℕ} (hb : 0 < b) :
    levels X Y E b (Fintype.card X+1) = ⊤ := by
  apply top_unique
  intro x _
  have hd : Fintype.card X ≤ Fintype.card X * (2*b) :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact of_depends (s := univ) (by rw [card_univ]; exact hd)
    (f := x.ofLp) (fun H G he => congrArg x.ofLp (funext fun i => he i (mem_univ _)))

variable (X Y E) in
def oracleBands {b : ℕ} (hb : 0 < b) : Grading (Fin (Fintype.card X+1)) (Oracle X Y E) :=
  bands (levels X Y E b) (level_mono b) rfl (level_top hb)

theorem oracleBands_constant {b : ℕ} (hb : 0 < b) (i : Fin (Fintype.card X+1))
    (hi : (oracleBands X Y E hb).level i ≠ 0) (x : E) :
    (oracleBands X Y E hb).part i (WithLp.toLp 2 (fun _ => x)) = 0 := by
  let u : Oracle X Y E := WithLp.toLp 2 (fun _ => x)
  have hx : u ∈ levels X Y E b 1 := by
    change (fun _ : X → Y => x) ∈ atMost X Y E (0*(2*b))
    simpa using (constant (X := X) (Y := Y) x)
  change (i : ℕ) ≠ 0 at hi
  change band (levels X Y E b) i u = 0
  rw [band, sub_apply, starProjection_eq_self_iff.mpr
    (level_mono b (show 1 ≤ (i:ℕ)+1 by omega) hx),
    starProjection_eq_self_iff.mpr (level_mono b (show 1 ≤ (i:ℕ) by omega) hx), sub_self]

theorem oracleBands_banded {b : ℕ} (hb : 0 < b)
    (C : (X → Y) → E →L[ℂ] E) (hc : C ∈ atMost X Y _ (2*b)) :
    (oracleBands X Y E hb).Banded (action (fun w => (C w).restrictScalars ℝ)) := by
  intro i j h x y
  change (i:ℕ)+1 < (j:ℕ) at h
  refine band_perp (levels X Y E b) (level_mono b) j ?_ y
  apply level_mono b (show (i:ℕ)+2 ≤ (j:ℕ) by omega)
  change fiberwise C (band (levels X Y E b) i x) ∈ hilbert X Y E (((i:ℕ)+1)*(2*b))
  rw [Nat.succ_mul]
  exact apply_mem hc (band_mem _ (level_mono b) i x)

variable [Nonempty Y] [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E]

omit [FiniteDimensional ℂ E] [Fintype X] [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
theorem center_mem (j : X) {d : ℕ} {f : (X → Y) → E} (hf : f ∈ atMost X Y E d) :
    center j f ∈ atMost X Y E d := by
  apply (show atMost X Y E d ≤ (atMost X Y E d).comap (center j) from ?_) hf
  apply Submodule.span_le.mpr
  rintro g ⟨s,hs,hg⟩
  change center j g ∈ atMost X Y E d
  refine (atMost X Y E d).sub_mem (of_depends hs hg) (of_depends hs ?_)
  intro H G he
  refine expect_congr rfl fun z _ => ?_
  apply hg
  intro i hi
  by_cases hij : i = j
  · simp [hij]
  · simp [Function.update_of_ne hij, he i hi]

variable (E) in
def centeredOp (j : X) : Oracle X Y E →ₗ[ℂ] Oracle X Y E :=
  let A := WithLp.linearEquiv 2 ℂ ((X → Y) → E)
  A.symm.toLinearMap.comp ((center j).comp A.toLinearMap)

omit [Fintype X] [FiniteDimensional ℂ E] [IsScalarTower ℚ≥0 ℂ E] in
private theorem centered_idem (j : X) (x : Oracle X Y E) :
    centeredOp E j (centeredOp E j x) = centeredOp E j x := by
  ext H
  change center j (center j x.ofLp) H = center j x.ofLp H
  have h : average j (center j x.ofLp) H = 0 := by
    change (𝔼 z, center j x.ofLp (Function.update H j z)) = 0
    simp only [center, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply,
      average_update, expect_sub_distrib, Fintype.expect_const]
    exact sub_self _
  change center j x.ofLp H - average j (center j x.ofLp) H = _
  rw [h, sub_zero]

omit [FiniteDimensional ℂ E] [InnerProductSpace ℂ E] [Nonempty Y] [Module ℚ≥0 E]
  [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E] in
theorem energy_field (x : Oracle X Y E) :
    energy x.ofLp = ‖x‖^2 / Fintype.card (X → Y) := by
  rw [energy, Fintype.expect_eq_sum_div_card, PiLp.norm_sq_eq_of_L2]

omit [FiniteDimensional ℂ E] in
theorem centered_inner (j : X) (x y : Oracle X Y E) :
    ⟪centeredOp E j x, centeredOp E j y⟫ = ⟪centeredOp E j x, y⟫ := by
  let Q := centeredOp E (Y := Y) j
  let z := Q x + (y - Q y)
  have he : Q z = Q x := by
    simp only [z, Q, map_add, map_sub, centered_idem, sub_self, add_zero]
  have hs := energy_split j z.ofLp
  have hav : average j z.ofLp = (z - Q z).ofLp := by
    change average j z.ofLp = z.ofLp - (z.ofLp - average j z.ofLp)
    abel
  rw [hav] at hs
  change energy (Q z).ofLp + energy (z - Q z).ofLp = energy z.ofLp at hs
  rw [energy_field, energy_field, energy_field, ← add_div,
    div_left_inj₀ (by exact_mod_cast Fintype.card_ne_zero)] at hs
  rw [he] at hs
  change ‖Q x‖^2 + ‖Q x + (y - Q y) - Q x‖^2 = ‖Q x + (y - Q y)‖^2 at hs
  rw [add_sub_cancel_left, norm_add_sq_real, inner_sub_right] at hs
  change ⟪Q x, Q y⟫ = ⟪Q x, y⟫
  linarith

private theorem centered_orth {b : ℕ} (hb : 0 < b) (j : X) (x : Oracle X Y E)
    (i k : Fin (Fintype.card X+1)) (hik : i < k) :
    ⟪centeredOp E j ((oracleBands X Y E hb).part i x),
      centeredOp E j ((oracleBands X Y E hb).part k x)⟫ = 0 := by
  rw [centered_inner]
  apply band_perp _ (level_mono b) k
  apply level_mono b (show (i:ℕ)+1 ≤ (k:ℕ) from hik)
  exact center_mem j (band_mem _ (level_mono b) i x)

private theorem center_split {b : ℕ} (hb : 0 < b) (j : X) (x : Oracle X Y E) :
    energy (center j x.ofLp) =
      ∑ i, energy (center j ((oracleBands X Y E hb).part i x).ofLp) := by
  let P := oracleBands X Y E hb
  let Q := centeredOp E (Y := Y) j
  change energy (Q x).ofLp = ∑ i, energy (Q (P.part i x)).ofLp
  simp_rw [energy_field, ← sum_div]
  congr 1
  have he : Q x = ∑ i, Q (P.part i x) := by rw [← map_sum, P.total]
  rw [he, ← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single_of_mem i (mem_univ _), real_inner_self_eq_norm_sq]
  intro k _ hki
  rcases lt_or_gt_of_ne hki with h|h
  · rw [real_inner_comm]; exact centered_orth hb j x k i h
  · exact centered_orth hb j x i k h

def q (g : (X → Y) → E) : ℝ := ∑ j, energy (center j g)

omit [FiniteDimensional ℂ E] in
/-- Influence divided by two is the average input degree. -/
theorem q_le {d : ℕ} {g : (X → Y) → E} (hg : g ∈ atMost X Y E d) :
    q g ≤ d * energy g := by
  have h := influence_of_degree hg
  simp only [resample_energy, ← mul_sum] at h
  unfold q
  linarith

/-- The band weights majorize the expected degree, with no cutoff error. -/
theorem q_le_cost {b : ℕ} (hb : 0 < b) (x : Oracle X Y E) :
    q x.ofLp ≤ (2*b*(oracleBands X Y E hb).cost x) / (Fintype.card (X → Y) : ℝ) := by
  unfold q Grading.cost
  simp_rw [center_split hb _ x]
  rw [sum_comm, mul_sum, sum_div]
  refine sum_le_sum fun i _ => ?_
  let u := (oracleBands X Y E hb).part i x
  have hu : u.ofLp ∈ atMost X Y E ((i:ℕ)*(2*b)) := band_mem _ (level_mono b) i x
  have h := q_le hu
  rw [energy_field] at h
  push_cast at h
  apply h.trans
  change _ ≤ 2*(b:ℝ)*((i:ℝ)*‖u‖^2) / (Fintype.card (X → Y) : ℝ)
  exact le_of_eq (by ring)

end
end
end Collision.SignedLift
