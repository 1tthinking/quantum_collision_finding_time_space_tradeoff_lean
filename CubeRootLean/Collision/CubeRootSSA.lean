module

public import Collision.CubeRootEnsemble
public import QuantumInfo.Entropy.SSA
import Mathlib.Tactic

/-! # Entropy under a partial trace

Strong subadditivity applied to a uniform classical–quantum ensemble.
The conditional entropy of the discarded register is concave.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real
open scoped ComplexOrder BigOperators
noncomputable section

variable {I R J : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [Fintype J] [DecidableEq J]

private theorem entropy_state (ρ : MState R) : Sᵥₙ ρ = entropy ρ.m := by
  rw [entropy_spectrum ρ.Hermitian]
  rfl

private def firstTwo (P : Matrix (I × R × J) (I × R × J) ℂ) : Matrix (I × R) (I × R) ℂ :=
  Matrix.of fun a b => ∑ j, P (a.1,a.2,j) (b.1,b.2,j)

private theorem entropy_ssa {P : Matrix (I × R × J) (I × R × J) ℂ}
    (hp : P.PosSemidef) (ht : P.trace = 1) :
    entropy P + entropy P.traceLeft.traceRight ≤
      entropy (firstTwo P) + entropy P.traceLeft := by
  let ρ : MState (I × R × J) :=
    { M := ⟨P,hp.isHermitian⟩
      nonneg := HermitianMat.zero_le_iff.mpr hp
      tr := by change P.trace.re = 1; rw [ht]; rfl }
  have h := Sᵥₙ_strong_subadditivity ρ
  simp only [entropy_state] at h
  exact h

omit [Fintype R] [DecidableEq R] in
theorem ensemble_mean (A : I → Matrix R R ℂ) :
    (ensemble A).traceLeft = 𝔼 i, A i := by
  ext a b
  simp only [ensemble, Matrix.traceLeft, Matrix.of_apply, ite_true, mul_sum,
    expect, card_univ, Matrix.smul_apply, Matrix.sum_apply, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

omit [Fintype R] [DecidableEq R] [DecidableEq J] in
private theorem firstTwo_ensemble (A : I → Matrix (R × J) (R × J) ℂ) :
    firstTwo (ensemble A) = ensemble (fun i => (A i).traceRight) := by
  ext a b
  by_cases h : a.1 = b.1 <;>
    simp [firstTwo, ensemble, Matrix.traceRight, h, smul_sum]

theorem entropy_forget [Nonempty I] (A : I → Matrix (R × J) (R × J) ℂ)
    (ha : ∀ i, (A i).PosSemidef) (ht : ∀ i, (A i).trace = 1) :
    entropy (𝔼 i, A i).traceRight - entropy (𝔼 i, A i) ≤
      𝔼 i, (entropy (A i).traceRight - entropy (A i)) := by
  have h := entropy_ssa (ensemble_pos A ha) (ensemble_trace A ht)
  rw [ensemble_mean, firstTwo_ensemble, entropy_ensemble A ha ht,
    entropy_ensemble _ (fun i => (ha i).traceRight) (by simp [ht])] at h
  rw [expect_sub_distrib]
  linarith only [h]

end
end Collision.CubeRoot
