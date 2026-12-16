module

public import Collision.Degree
public import Collision.Uniform

/-! Uniform single-coordinate averaging, the orthogonal variance split and
the energy of reprogramming a single coordinate. -/

@[expose] public section
namespace Collision.Degree
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y E : Type*} [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E]

/-- Conditional expectation over one coordinate of a finite oracle. -/
def average (i : X) : ((X → Y) → E) →ₗ[ℂ] ((X → Y) → E) where
  toFun f H := 𝔼 y, f (update H i y)
  map_add' f g := by ext H; exact expect_add_distrib .. 
  map_smul' c f := by ext H; exact (smul_expect c univ (fun z => f (update H i z))).symm

/-- The part that has zero conditional mean along the specified coordinate. -/
def center (i : X) : ((X → Y) → E) →ₗ[ℂ] ((X → Y) → E) :=
  LinearMap.id - average i

omit [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
theorem average_update (f : (X → Y) → E) (i : X) (H : X → Y) (z : Y) :
    average i f (update H i z) = average i f H := by
  simp [average]

omit [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
theorem average_comm (i j : X) (f : (X → Y) → E) : average i (average j f) = average j (average i f) := by
  by_cases hij : i = j
  · rw [hij]
  ext H
  change (𝔼 x, 𝔼 y, f (update (update H i x) j y)) = 𝔼 y, 𝔼 x, f (update (update H j y) i x)
  simp_rw [Function.update_comm hij]
  exact expect_comm .. 

omit [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
theorem center_average_comm (i j : X) (f : (X → Y) → E) : center j (average i f) = average i (center j f) := by
  simp [center, average_comm i j]

omit [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
theorem center_comm (i j : X) (f : (X → Y) → E) : center i (center j f) = center j (center i f) := by
  simp only [center, LinearMap.sub_apply, LinearMap.id_apply, map_sub, average_comm i j]
  abel

variable [Fintype X]

/-- Mean squared norm in the uniform random-oracle Hilbert space. -/
def energy (f : (X → Y) → E) : ℝ := 𝔼 H, ‖f H‖ ^ 2

omit [Nonempty Y] [SMulCommClass ℂ ℚ≥0 E] in
private theorem re_expect_inner (a : E) (f : Y → E) :
    (𝔼 y, (inner ℂ a (f y)).re) = (inner ℂ a (𝔼 y, f y)).re := by
  let L := ((innerSL ℂ a).toLinearMap.restrictScalars ℚ≥0)
  have he := map_expect L f univ
  have hr := map_expect (Complex.reLm.restrictScalars ℚ≥0) (fun y => inner ℂ a (f y)) univ
  exact hr.symm.trans (congrArg Complex.re he.symm)

omit [SMulCommClass ℂ ℚ≥0 E] in
private theorem norm_diff_mean (f : Y → E) (a : E) :
    (𝔼 y, ‖f y - a‖ ^ 2) = (𝔼 y, ‖f y‖ ^ 2) - 2 * (inner ℂ a (𝔼 y, f y)).re + ‖a‖ ^ 2 := by
  simp only [norm_sub_sq (𝕜 := ℂ), expect_add_distrib, expect_sub_distrib, ← mul_expect,
    Fintype.expect_const]
  have h (z : Y) : (inner ℂ (f z) a).re = (inner ℂ a (f z)).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [← re_expect_inner a f]
  congr 2
  exact congrArg (2 * ·) (expect_congr rfl fun y _ => h y)

omit [SMulCommClass ℂ ℚ≥0 E] in
private theorem variance_split (f : Y → E) :
    (𝔼 y, ‖f y - (𝔼 z, f z)‖ ^ 2) + ‖(𝔼 z, f z)‖ ^ 2 = 𝔼 y, ‖f y‖ ^ 2 := by
  rw [norm_diff_mean]
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) (𝔼 z, f z)
  change (inner ℂ _ _).re = _ at h
  rw [h]
  ring

theorem energy_split (i : X) (f : (X → Y) → E) :
    energy (center i f) + energy (average i f) = energy f := by
  rw [energy, ← Collision.resample i (fun H => ‖center i f H‖ ^ 2)]
  simp only [center, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, average_update]
  rw [energy, ← expect_add_distrib]
  calc
    _ = 𝔼 H, 𝔼 y, ‖f (update H i y)‖ ^ 2 :=
      expect_congr rfl fun H _ => variance_split (fun y => f (update H i y))
    _ = _ := Collision.resample i (fun H => ‖f H‖ ^ 2)

omit [SMulCommClass ℂ ℚ≥0 E] in
private theorem pair_variance (f : Y → E) :
    (𝔼 y, 𝔼 z, ‖f z - f y‖ ^ 2) = 2 * (𝔼 y, ‖f y - (𝔼 z, f z)‖ ^ 2) := by
  simp_rw [norm_diff_mean f]
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  have h : (𝔼 y, (inner ℂ (f y) (𝔼 z, f z)).re) = ‖(𝔼 z, f z)‖ ^ 2 := by
    have flip (y) : (inner ℂ (f y) (𝔼 z, f z)).re = (inner ℂ (𝔼 z, f z) (f y)).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    simp_rw [flip]
    exact (re_expect_inner _ _).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have hs := inner_self_eq_norm_sq (𝕜 := ℂ) (𝔼 z, f z)
  change (inner ℂ _ _).re = _ at hs
  rw [h, hs]
  ring

theorem resample_energy (i : X) (f : (X → Y) → E) :
    (𝔼 H, 𝔼 z, ‖f (update H i z) - f H‖ ^ 2) = 2 * energy (center i f) := by
  rw [← Collision.resample i (fun H => 𝔼 z, ‖f (update H i z) - f H‖ ^ 2)]
  simp only [update_idem]
  calc
    _ = 𝔼 H, 2 * (𝔼 y, ‖f (update H i y) - average i f H‖ ^ 2) :=
      expect_congr rfl fun H _ => pair_variance (fun y => f (update H i y))
    _ = 2 * (𝔼 H, 𝔼 y, ‖center i f (update H i y)‖ ^ 2) := by
      simp only [center, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply,
        average_update, mul_expect]
    _ = _ := congrArg (2 * ·) (Collision.resample i (fun H => ‖center i f H‖ ^ 2))

end
end Collision.Degree
