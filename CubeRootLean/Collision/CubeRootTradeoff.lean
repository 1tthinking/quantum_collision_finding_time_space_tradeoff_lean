module

public import Collision.CubeRootIntervals
public import Collision.CubeRootAbsorb
import Mathlib.Tactic

/-! # The ninth-power tradeoff and optimal-time space

The parameters are those of (target) in `Kewen/right.tex`. Keeping the
ninth power integral makes the dependence on logarithms explicit.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real
noncomputable section

/-- The scale in (target). -/
def epsilon (S T : ℕ) : ℝ :=
  (((S:ℝ) + ⌈√(T:ℝ)⌉₊) / T) ^ (1/9:ℝ)

theorem epsilon_spec (S T : ℕ) (hT : 1 ≤ T) :
    0 < epsilon S T ∧ (epsilon S T)^9 * T = (S:ℝ) + ⌈√(T:ℝ)⌉₊ ∧
      (T:ℝ) ≤ epsilon S T * (T:ℝ)^3 := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hb : 1 ≤ ⌈√(T:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h₁ : (1:ℝ) ≤ (S:ℝ) + ⌈√(T:ℝ)⌉₊ :=
    (by exact_mod_cast hb : (1:ℝ) ≤ ⌈√(T:ℝ)⌉₊).trans (le_add_of_nonneg_left (by positivity))
  have he : 0 < epsilon S T := by unfold epsilon; positivity
  have h₉ : (epsilon S T)^9 * T = (S:ℝ) + ⌈√(T:ℝ)⌉₊ := by
    unfold epsilon
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨he,h₉,?_⟩
  have hle : 1 ≤ epsilon S T * T := by
    rcases le_total (epsilon S T) 1 with h | h
    · rw [← h₉] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_right
        (pow_le_of_le_one he.le h (by decide)) (Nat.cast_nonneg T))
    · exact one_le_mul_of_one_le_of_one_le h ht
  calc
    (T:ℝ) ≤ (T:ℝ)^2 := le_self_pow₀ ht (by decide)
    _ ≤ epsilon S T * T * (T:ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) hle
    _ = _ := by ring

variable {N S T : ℕ} [NeZero N]

/-- Only the small-ε regime of (target) needs the change-of-state argument. -/
def SmallResponse (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S) (H : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ε^9 * T = (S:ℝ) + ⌈√(T:ℝ)⌉₊ →
    IntervalBound A ⌈√(T:ℝ)⌉₊ (H * ε * T)

/-- The normalized form of (read) combined with (target). -/
theorem scaled_success (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hT : 1 ≤ T) {H ε : ℝ} (hH : 1 ≤ H) (he : 0 < ε)
    (hscale : ε^9 * T = (S:ℝ) + ⌈√(T:ℝ)⌉₊)
    (step : SmallResponse A H) :
    (N:ℝ) * collisionSuccess A ≤ 16 * H * ε * (T:ℝ)^3 := by
  rcases lt_or_ge ε (1/2) with h | h
  · have hb : 1 ≤ ⌈√(T:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hw : (⌈√(T:ℝ)⌉₊ : ℝ) ≤ H * ε * T := by
      have ht : ε^9 ≤ ε := pow_le_of_le_one he.le (by linarith) (by norm_num)
      calc
        _ ≤ ε^9 * T := hscale.symm ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
        _ ≤ H * ε * T := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact ht.trans (le_mul_of_one_le_left he.le hH)
    apply (success_of_intervals A hT hb hw (step ε he h hscale)).trans_eq
    ring
  · apply (collision_query_cubic hT A).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- `(Np)⁹ ≤ (16H)⁹ T²⁶ (S + ⌈√T⌉)`. Here H includes the logarithms. -/
theorem tradeoff_of_response (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hT : 1 ≤ T) {H : ℝ} (hH : 1 ≤ H)
    (step : SmallResponse A H) :
    ((N:ℝ) * collisionSuccess A)^9 ≤
      (16 * H)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
  let ε := epsilon S T
  obtain ⟨he,hh,_⟩ := epsilon_spec S T hT
  have hs := scaled_success A hT hH he hh step
  calc
    _ ≤ (16 * H * ε * (T:ℝ)^3)^9 := (show Odd (9:ℕ) by decide).pow_le_pow.mpr hs
    _ = (16 * H)^9 * (T:ℝ)^26 * (ε^9 * T) := by ring
    _ = _ := by rw [hh]

/-- A scalar consequence used to isolate the space factor from the ninth power. -/
theorem isolate_space {n p t s A L : ℝ} (hn : 0 < n) (hp : 0 < p)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (ha : 0 < A)
    (htime : t ≤ A * n ^ (1/3:ℝ))
    (h : (n*p)^9 ≤ L^9 * t^26 * s) (hl : 0 ≤ L) :
    n ^ (1/3:ℝ) ≤ A^26 / p^9 * L^9 * s := by
  let x := n ^ (1/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have he : x^3 = n := by
    unfold x
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  apply (mul_le_mul_iff_left₀ (show 0 < x^26 * p^9 by positivity)).mp
  calc
    _ = (x^3 * p)^9 := by change x * _ = _; ring
    _ = (n * p)^9 := by rw [he]
    _ ≤ L^9 * t^26 * s := h
    _ ≤ L^9 * (A*x)^26 * s := by gcongr
    _ = _ := by field_simp

/-- Pointwise deduction of the optimal-time bound from the tradeoff.
The constant is chosen before the problem size, budgets and algorithm. -/
theorem optimal_space_of_tradeoff {p A C : ℝ} (hp : 0 < p) (ha : 0 < A)
    (hc : 0 < C) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N S T : ℕ) [NeZero N], 2 ≤ N → 1 ≤ T →
      (T:ℝ) ≤ A * (N:ℝ) ^ (1/3:ℝ) →
      ∀ alg : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        p ≤ collisionSuccess alg →
        ((N:ℝ) * collisionSuccess alg)^9 ≤
          (C * (1 + log (2 * (N:ℝ)))^d)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) →
        (N:ℝ) ^ (1/3:ℝ) ≤ K * (1 + log (2 * (N:ℝ)))^(9*d) * S := by
  obtain ⟨B,hB,hblock⟩ := block_le_space hp ha
  refine ⟨A^26 / p^9 * C^9 * B, by positivity, ?_⟩
  intro n s t _ hn ht htime alg hsuccess h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl := Real.log_nonneg (show 1 ≤ 2 * (n:ℝ) by linarith)
  have hp' := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)*p by positivity)
    (mul_le_mul_of_nonneg_left hsuccess (Nat.cast_nonneg n)) 9
  apply (isolate_space (by positivity) hp (by positivity) (by positivity)
    ha htime (hp'.trans h) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (hblock n s t hn ht htime alg hsuccess)
    (by positivity : 0 ≤ A^26 / p^9 * (C * (1 + log (2 * (n:ℝ)))^d)^9)).trans_eq
  rw [Nat.mul_comm 9 d, pow_mul]
  ring

end
end Collision.CubeRoot
