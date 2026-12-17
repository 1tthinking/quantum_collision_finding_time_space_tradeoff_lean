module

public import Collision.CubeRootKernelDerivative
public import Collision.CubeRootKernelGram
import Mathlib.Tactic

/-! # A common finite realization of the normalized moments

Multiplying the exponential feature by a normalized monomial gives
the moment kernel `w`. A finite Gram factorization realizes every
pair of orders through the chosen cutoff on a common coordinate set.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real Set MeasureTheory
noncomputable section

variable {x y r : ℝ}

def momentFeature (a : ℕ) (x s r : ℝ) :=
  (s*x)^a / a.factorial * featureG x s r

private def momentCoeff (a b : ℕ) (x y : ℝ) :=
  ((a+b).factorial : ℝ) / (a.factorial * (b.factorial : ℝ)) *
    x^a * y^b / (x+y)^(a+b)

private theorem moment_inner (a b : ℕ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    (∫ s : ℝ in Ioi 0, momentFeature a x s r * momentFeature b y s r / (s*r)) =
      momentCoeff a b x y * gramDensity x y r := by
  have he (s : ℝ) (hs : s ∈ Ioi 0) :
      momentFeature a x s r * momentFeature b y s r / (s*r) =
        (x^a / a.factorial * (y^b / b.factorial) * (2*x*y / ((x+r)*(y+r)))) *
          (s^(a+b) * exp (-(x+y)*s)) := by
    rw [momentFeature, momentFeature, mul_mul_mul_comm _ (featureG x s r), mul_div_assoc,
      featureG_mul hs hr, pow_add, mul_pow, mul_pow]
    ring
  apply (setIntegral_congr_fun measurableSet_Ioi he).trans
  rw [integral_const_mul, integral_moment (a+b) (add_pos hx hy), pow_succ,
    momentCoeff, gramDensity]
  field_simp

theorem integrable_momentFeature_inner (a b : ℕ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    IntegrableOn (fun s => momentFeature a x s r * momentFeature b y s r / (s*r)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [moment_inner a b hx hy hr, momentCoeff, gramDensity]
  positivity

theorem integrable_momentFeature (a b : ℕ) (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (fun r =>
      ∫ s : ℝ in Ioi 0, momentFeature a x s r * momentFeature b y s r / (s*r)) (Ioi 0) := by
  exact IntegrableOn.congr_fun
    ((integrable_gramDensity hx hy).const_mul (momentCoeff a b x y))
    (fun _ hr => (moment_inner a b hx hy hr).symm) measurableSet_Ioi

theorem integral_momentFeature (a b : ℕ) (hx : 0 < x) (hy : 0 < y) :
    (∫ r : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0,
      momentFeature a x s r * momentFeature b y s r / (s*r)) = w a b x y := by
  change _ = momentCoeff a b x y * K x y
  rw [← integral_gramDensity hx hy, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => moment_inner a b hx hy hr

variable {ι : Type} [Fintype ι]

/-- A zero extension makes it convenient to define recurrences on all
natural numbers while only using data up to the truncation order. -/
theorem moments_exists_zero (x : ι → ℝ) (hx : ∀ i, 0 < x i) (n : ℕ) :
    ∃ g : ℕ → ι → (Fin (n+1) × ι) → ℝ,
      (∀ a b, a ≤ n → b ≤ n → ∀ i j, pair (g a i) (g b j) = w a b (x i) (x j)) ∧
      ∀ a, n < a → ∀ i, g a i = 0 := by
  let v := fun p : Fin (n+1) × ι => momentFeature p.1.val (x p.2)
  obtain ⟨u,hu⟩ := finite_features v
    (fun i j _ hr => integrable_momentFeature_inner i.1.val j.1.val (hx i.2) (hx j.2) hr)
    (fun i j => integrable_momentFeature i.1.val j.1.val (hx i.2) (hx j.2))
  refine ⟨fun a i => if h : a ≤ n then u (⟨a,Nat.lt_succ_of_le h⟩,i) else 0, ?_, ?_⟩
  · intro a b ha hb i j
    simp only [dite_eq_left ha, dite_eq_left hb, hu]
    exact integral_momentFeature a b (hx i) (hx j)
  · intro a ha i
    simp only [dite_eq_right (not_le.mpr ha)]

theorem moments_exists (x : ι → ℝ) (hx : ∀ i, 0 < x i) (n : ℕ) :
    ∃ g : ℕ → ι → (Fin (n+1) × ι) → ℝ,
      ∀ a b, a ≤ n → b ≤ n → ∀ i j, pair (g a i) (g b j) = w a b (x i) (x j) := by
  obtain ⟨g,hg,_⟩ := moments_exists_zero x hx n
  exact ⟨g,hg⟩

end
end Collision.CubeRoot.Kernel
