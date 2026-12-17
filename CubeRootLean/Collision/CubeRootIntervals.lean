module

public import Collision.CubeRootQuery
public import Collision.CubeRootResponse
import Mathlib.Tactic

/-! # From coherent interval responses to the success probability

Use full blocks of length `b` starting from the end. A short initial
segment costs at most the ordinary query bound, so no skip padding or
assumption about short blocks is needed.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real
noncomputable section

variable {N S T t b d m : ℕ} [NeZero N]

/-- A prefix of this particular execution, obtained by removing suffixes. -/
inductive IsPrefix (P : Circuit (Fin N) (Fin N) (Fin d) (Fin m) T) :
    {t : ℕ} → Circuit (Fin N) (Fin N) (Fin d) (Fin m) t → Prop
  | full : IsPrefix P P
  | cut {t b : ℕ} (L : Circuit (Fin N) (Fin N) (Fin d) (Fin m) t)
      (D : Circuit (Fin N) (Fin N) (Fin d) (Fin m) b) :
      IsPrefix P (L.append D) → IsPrefix P L

/-- A bound on J in (read), tested only on full intervals of this circuit. -/
def IntervalBound (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (b : ℕ) (W : ℝ) : Prop :=
  ∀ {t : ℕ} (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
    (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b),
    t + b ≤ T → IsPrefix A.circuit (L.append D) →
    L.responseEnergy D A.init ≤ (b : ℝ) ^ 2 * W

theorem diagonal_of_intervals {W : ℝ} (hb : 1 ≤ b) (hw : (b : ℝ) ≤ W)
    {A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S}
    (step : IntervalBound A b W)
    (P : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
    (ht : t ≤ T) (pre : IsPrefix A.circuit P) :
    P.diagonal A.init ≤ 2 * (t : ℝ) * √W := by
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < b
    · apply (P.diagonal_sum A.init A.init_mass).trans
      have he : (∑ r ∈ range n, √(r : ℝ)) ≤ ∑ _r ∈ range n, √W :=
        sum_le_sum fun r hr => Real.sqrt_le_sqrt
          ((Nat.cast_le.mpr ((mem_range.mp hr).trans h).le).trans hw)
      simpa only [sum_const, card_range, nsmul_eq_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)
    obtain ⟨l,L,D,he⟩ := P.split_exists (n-b) (by omega)
    generalize hq : n - b = q at L D he
    cases he
    have hl : l = b := by omega
    subst l
    refine (L.diagonal_append_response D A.init).trans ?_
    have hp := ih q (by omega) L (by omega) (.cut L D pre)
    have hs := Real.sqrt_le_sqrt (step L D ht pre)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at hs
    push_cast
    linarith only [hp, hs]

/-- The readout bound, with all constants independent of the space. -/
theorem success_of_intervals (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hT : 1 ≤ T) {W : ℝ} (hb : 1 ≤ b) (hw : (b : ℝ) ≤ W)
    (step : IntervalBound A b W) :
    N * collisionSuccess A ≤ 16 * (T : ℝ) ^ 2 * W := by
  have h₁ : (1:ℝ) ≤ W := (by exact_mod_cast hb : (1:ℝ) ≤ b).trans hw
  have h₂ : (1:ℝ) ≤ T := by exact_mod_cast hT
  have h₃ : (1:ℝ) ≤ √W := by simpa using Real.sqrt_le_sqrt h₁
  have he : √((N:ℝ) * collisionSuccess A) ≤ √2 + A.circuit.diagonal A.init := by
    simpa only [collisionSuccess, Fintype.card_fin] using A.extract_diagonal id
  have hd := diagonal_of_intervals hb hw step A.circuit le_rfl .full
  have hl : √((N:ℝ) * collisionSuccess A) ≤ 4 * T * √W := by
    linarith only [he, hd, one_le_mul_of_one_le_of_one_le h₂ h₃,
      show √(2:ℝ) ≤ 2 by norm_num]
  apply (Real.sqrt_le_iff.mp hl).2.trans_eq
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  ring

end
end Collision.CubeRoot
