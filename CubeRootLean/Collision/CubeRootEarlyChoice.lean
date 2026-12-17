module

public import Collision.CubeRootEarlyColumns
public import Collision.CubeRootMask
import Mathlib.Tactic

/-! # Choosing the old-record correction by conditional averaging

For each draw, averaging the candidate multipliers preserves both caps.
Convexity of squared mass controls both costs simultaneously, with no
increase in their common constant. The resulting deterministic correction
is extended by zero to the extra failure columns.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Matrix Finset
open scoped BigOperators Classical
noncomputable section

section Average
variable {Ω I J K : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype K]
  (w : Ω → ℝ) (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)

include hw h1

private theorem mass_mean (v : Ω → J → ℂ) :
    mass (∑ a, w a • v a) ≤ ∑ a, w a * mass (v a) := by
  apply le_trans _ (one_mul _).le
  apply sparse_average w hw v
  intro j
  exact (sum_le_sum fun a _ => by split <;> [exact hw a; exact le_rfl]).trans_eq h1

private theorem hs_mean (A : Ω → Matrix I J ℂ) :
    hs (∑ a, w a • A a) ≤ ∑ a, w a * hs (A a) := by
  simp only [hs, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have he : (∑ a, w a • A a) i = ∑ a, w a • A a i := by
    funext j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]
  rw [he]
  exact mass_mean w hw h1 _

theorem joint_mean {u : ℝ} (R : Ω → I → Matrix J K ℂ)
    (hj : ∀ a, RightCap (R a) u) : RightCap (fun i => ∑ a, w a • R a i) u := by
  intro x
  simp only [Matrix.vecMul_sum, Matrix.vecMul_smul]
  apply (sum_le_sum fun i _ => mass_mean w hw h1 (fun a => x ᵥ* R a i)).trans
  rw [sum_comm]
  simp only [← Finset.mul_sum]
  exact (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hj a x) (hw a)).trans_eq
    (by rw [← Finset.sum_mul, h1, one_mul])

omit [Fintype I] in
theorem single_mean {u : ℝ} (R : Ω → I → Matrix J K ℂ)
    (hs : ∀ a, SingleCap (R a) u) : SingleCap (fun i => ∑ a, w a • R a i) u := by
  intro i x
  simp only [Matrix.vecMul_sum, Matrix.vecMul_smul]
  apply (mass_mean w hw h1 (fun a => x ᵥ* R a i)).trans
  exact (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hs a i x) (hw a)).trans_eq
    (by rw [← Finset.sum_mul, h1, one_mul])

variable {A : Type} [Fintype A]

theorem records_mean (X : Matrix I J ℂ) (Y : A → Matrix I K ℂ)
    (R : Ω → A → Matrix J K ℂ) :
    (∑ i, hs (Y i - X * ∑ a, w a • R a i)) ≤
      ∑ a, w a * (∑ i, hs (Y i - X * R a i)) := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have he : Y i - X * ∑ a, w a • R a i = ∑ a, w a • (Y i - X * R a i) := by
    simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, h1, one_smul,
      Matrix.mul_sum, Matrix.mul_smul]
  rw [he]
  exact hs_mean w hw h1 _

theorem tags_mean (X : Matrix I J ℂ) (P : A → Matrix I K ℂ →ₗ[ℂ] Matrix I K ℂ)
    (R : Ω → A → Matrix J K ℂ) :
    (∑ i, hs (P i (X * ∑ a, w a • R a i))) ≤
      ∑ a, w a * (∑ i, hs (P i (X * R a i))) := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have he : P i (X * ∑ a, w a • R a i) = ∑ a, w a • P i (X * R a i) := by
    simp only [Matrix.mul_sum, Matrix.mul_smul, map_sum, LinearMap.map_smul_of_tower]
  rw [he]
  exact hs_mean w hw h1 _

end Average

variable {N d k t b : ℕ} {ε : ℝ}
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    (T : ℕ) (H : ℝ) (hH : 0 ≤ H)

include hH

theorem early_of_plain (R : Draw N → Fin N → PlainMultiplier N k t)
    (hj : ∀ z, RightCap (R z) (H * ε⁻¹^2 * (ε^3 * T)))
    (hs' : ∀ z, SingleCap (R z) (H * ε⁻¹^2))
    (hr : drawMean μ (fun z => ∑ i,
      hs (plainTarget L D init P z i - plainX L D init P z * R z i)) ≤ H * ε * (ε^3 * T))
    (ht : drawMean μ (fun z => ∑ i, hs (Projectors.P (plainSector D P z) readAddr
      (plainWrong D P z) i (plainX L D init P z * R z i))) ≤ H * ε^3 / ε) :
    Nonempty (Early L D init P μ T H) := by
  have he := μ.pos
  refine ⟨⟨fun z i => extendMultiplier (R z i), fun z => extend_joint
    (mul_nonneg (by positivity) (mul_nonneg he.le (Nat.cast_nonneg T))) (hj z),
    fun z => extend_single (by positivity) (hs' z), ?_, ?_⟩⟩
  · simpa only [extend_record_cost] using hr
  · simpa only [extend_tag_cost] using ht

theorem early_choice {Ω : Type} [Fintype Ω] (w : Draw N → Ω → ℝ)
    (R : Draw N → Ω → Fin N → PlainMultiplier N k t)
    (hw : ∀ z a, 0 ≤ w z a) (h1 : ∀ z, ∑ a, w z a = 1)
    (hj : ∀ z a, RightCap (R z a) (H * ε⁻¹^2 * (ε^3 * T)))
    (hs' : ∀ z a, SingleCap (R z a) (H * ε⁻¹^2))
    (hr : drawMean μ (fun z => ∑ a, w z a * (∑ i,
      hs (plainTarget L D init P z i - plainX L D init P z * R z a i))) ≤ H * ε * (ε^3 * T))
    (ht : drawMean μ (fun z => ∑ a, w z a * (∑ i, hs (Projectors.P
      (plainSector D P z) readAddr (plainWrong D P z) i
      (plainX L D init P z * R z a i)))) ≤ H * ε^3 / ε) :
    Nonempty (Early L D init P μ T H) := by
  refine early_of_plain L D init P μ T H hH (fun z i => ∑ a, w z a • R z a i)
    (fun z => joint_mean (w z) (hw z) (h1 z) (R z) (hj z))
    (fun z => single_mean (w z) (hw z) (h1 z) (R z) (hs' z)) ?_ ?_
  · apply le_trans _ hr
    exact drawMean_mono μ fun z => records_mean (w z) (hw z) (h1 z) _ _ (R z)
  · apply le_trans _ ht
    exact drawMean_mono μ fun z => tags_mean (w z) (hw z) (h1 z) _ _ (R z)

end
end Collision.CubeRoot.Physical
