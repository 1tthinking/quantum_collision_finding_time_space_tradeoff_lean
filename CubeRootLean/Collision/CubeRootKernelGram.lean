module

public import Collision.CubeRootKernelStack
public import Collision.CubeRootKernelMoment
import Mathlib.Tactic

/-! # Finite-dimensional realization of the real features -/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real Matrix Finset MeasureTheory Set
open scoped MatrixOrder
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Integrate a finite array of positive forms on the positive half-line. -/
private theorem positive_integral (a : ι → ι → ℝ → ℝ)
    (hi : ∀ i j, IntegrableOn (a i j) (Ioi 0))
    (hp : ∀ s : ℝ, 0 < s → ∀ u : ι → ℝ, 0 ≤ ∑ i, ∑ j, u i * (a i j s * u j))
    (u : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, u i * ((∫ s in Ioi 0, a i j s) * u j) := by
  have ht (i j : ι) : IntegrableOn (fun s => u i * (a i j s * u j)) (Ioi 0) :=
    ((hi i j).mul_const (u j)).const_mul (u i)
  simp_rw [← integral_mul_const, ← integral_const_mul,
    ← integral_finsetSum univ (fun j _ => ht _ j)]
  rw [← integral_finsetSum univ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs => hp s hs u

/-- For a finite set of ratios the double integral can be represented by
ordinary real vectors. The vector dimension is the number of functions. -/
theorem finite_features (v : ι → ℝ → ℝ → ℝ)
    (hi : ∀ i j r, 0 < r →
      IntegrableOn (fun s => v i s r * v j s r / (s * r)) (Ioi 0))
    (ho : ∀ i j, IntegrableOn
      (fun r => ∫ s in Ioi 0, v i s r * v j s r / (s * r)) (Ioi 0)) :
    ∃ w : ι → ι → ℝ, ∀ i j, pair (w i) (w j) =
      ∫ r in Ioi 0, ∫ s in Ioi 0, v i s r * v j s r / (s * r) := by
  classical
  let A : Matrix ι ι ℝ := Matrix.of fun i j =>
    ∫ r in Ioi 0, ∫ s in Ioi 0, v i s r * v j s r / (s * r)
  have ha : A.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · unfold Matrix.IsHermitian
      ext i j
      simp only [A, conjTranspose_apply, star_trivial, Matrix.of_apply]
      simp_rw [mul_comm (v j _ _) (v i _ _)]
    · intro u
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, A, Matrix.of_apply]
      apply positive_integral _ ho _ u
      intro r hr
      apply positive_integral _ (fun i j => hi i j r hr)
      intro s hs z
      have hn := div_nonneg (sq_nonneg (∑ i, z i * v i s r)) (mul_pos hs hr).le
      apply hn.trans_eq
      rw [sq]
      simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring
  let W := CFC.sqrt A
  have hw : Wᴴ = W := (CFC.sqrt_nonneg _).isSelfAdjoint
  have he : W * Wᴴ = A := by rw [hw]; exact CFC.sqrt_mul_sqrt_self _ ha.nonneg
  refine ⟨fun i b => W i b, fun i j => ?_⟩
  change pair _ _ = A i j
  rw [← he]
  simp only [pair, Matrix.mul_apply, conjTranspose_apply, star_trivial]

private def feature (b : Bool) (x : ℝ) := if b then featureF x else featureG x

private theorem combined_inner {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (a b : Bool) :
    IntegrableOn (fun s => feature a x s r * feature b y s r / (s*r)) (Ioi 0) := by
  cases a <;> cases b <;> simp only [feature, Bool.false_eq_true, ↓reduceIte]
  · exact integrable_GG_inner hx hy hr
  · exact integrable_GF_inner hx hy hr
  · simp_rw [mul_comm (featureF x _ _) (featureG y _ _)]
    exact integrable_GF_inner hy hx hr
  · exact integrable_FF_inner hx hy hr

private theorem combined_outer {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a b : Bool) :
    IntegrableOn (fun r => ∫ s in Ioi 0, feature a x s r * feature b y s r / (s*r)) (Ioi 0) := by
  cases a <;> cases b <;> simp only [feature, Bool.false_eq_true, ↓reduceIte]
  · exact integrable_GG hx hy
  · exact integrable_GF hx hy
  · simp_rw [mul_comm (featureF x _ _) (featureG y _ _)]
    exact integrable_GF hy hx
  · exact integrable_FF hx hy

/-- Every finite set of positive spectral ratios admits the two real
feature families, with their ordinary, mixed and second moments. -/
theorem mixed_exists (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    ∃ g f : ι → (Bool × ι) → ℝ, Mixed x g f ∧
      (∀ i j, pair (g i) (g j) = K (x i) (x j)) ∧
      (∀ i j, pair (f i) (f j) = 8*x i*x j/(x i+x j)^2 * K (x i) (x j)) := by
  let v := fun i : Bool × ι => feature i.1 (x i.2)
  obtain ⟨w, hw⟩ := finite_features v
    (fun i j r hr => combined_inner (hx i.2) (hx j.2) hr i.1 j.1)
    (fun i j => combined_outer (hx i.2) (hx j.2) i.1 j.1)
  refine ⟨fun i => w (false, i), fun i => w (true, i), ?_, ?_, ?_⟩
  · intro i j
    rw [hw, hw]
    exact (gramGF (hx i) (hx j)).trans
      (congrArg (2*x j/(x i+x j) * ·) (gramGG (hx i) (hx j)).symm)
  · intro i j
    exact (hw _ _).trans (gramGG (hx i) (hx j))
  · intro i j
    exact (hw _ _).trans (gramFF (hx i) (hx j))

end
end Collision.CubeRoot.Kernel
