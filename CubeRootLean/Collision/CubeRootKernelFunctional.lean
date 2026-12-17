module

public import Collision.CubeRootKernelStack
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! # A bounded functional on a finite family of features

The coefficient inequality forces the prescribed values to annihilate
all linear relations among the features. Solving the resulting normal
equations puts the representing vector in the feature span, where the
same inequality bounds its norm. No independence assumption is needed.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset WithLp
open scoped RealInnerProductSpace
noncomputable section

variable {ι β : Type} [Fintype ι] [Fintype β] {A : ℝ}

private def featureMap (g : ι → β → ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ β where
  toFun c := toLp 2 (∑ i, c i • g i)
  map_add' c d := by
    simp only [PiLp.add_apply, add_smul, sum_add_distrib]
    rfl
  map_smul' r c := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, ← smul_sum]
    rfl

private theorem pair_inner (u v : EuclideanSpace ℝ β) :
    pair u.ofLp v.ofLp = ⟪v, u⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rfl

/-- A bounded functional on the coefficient combinations of the features
has a representing vector of bounded squared norm. -/
theorem exists_functional (g : ι → β → ℝ) (a : ι → ℝ) (_hA : 0 ≤ A)
    (h : ∀ c : ι → ℝ, |∑ i, c i * a i|^2 ≤
      A^2 * pair (∑ i, c i • g i) (∑ i, c i • g i)) :
    ∃ u : β → ℝ, (∀ i, pair u (g i) = a i) ∧ pair u u ≤ A^2 := by
  classical
  let L := featureMap g
  let v : EuclideanSpace ℝ ι := toLp 2 a
  have hb (c : EuclideanSpace ℝ ι) : ⟪c,v⟫^2 ≤ A^2 * ‖L c‖^2 := by
    rw [real_inner_comm, ← pair_inner, ← real_inner_self_eq_norm_sq, ← pair_inner]
    simpa only [sq_abs, pair] using! h c.ofLp
  have hv : v ∈ LinearMap.range (L.adjoint ∘ₗ L) := by
    rw [LinearMap.range_adjoint_comp_self, ← LinearMap.orthogonal_ker,
      Submodule.mem_orthogonal]
    intro c hc
    have hh := hb c
    rw [LinearMap.mem_ker] at hc
    rw [hc, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  obtain ⟨c,hc⟩ := hv
  change L.adjoint (L c) = v at hc
  refine ⟨(L c).ofLp, ?_, ?_⟩
  · intro i
    have he : (L (EuclideanSpace.single i 1)).ofLp = g i := by
      simp [L, featureMap, PiLp.single_apply, ite_smul]
    rw [← he, pair_inner, ← LinearMap.adjoint_inner_right, hc,
      EuclideanSpace.inner_single_left]
    simp [v]
  · rw [pair_inner, real_inner_self_eq_norm_sq]
    have hh := hb c
    rw [← hc, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, sq] at hh
    rcases (sq_nonneg ‖L c‖).eq_or_lt with hz | hp
    · rw [← hz]
      exact sq_nonneg _
    · exact le_of_mul_le_mul_right hh hp

end
end Collision.CubeRoot.Kernel
