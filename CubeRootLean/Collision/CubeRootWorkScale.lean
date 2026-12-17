module

public import Collision.CubeRootRecordPotential
import Mathlib.Tactic

/-! # Homogeneity and the dimension bound for conditional entropy

The conditional work potential is homogeneous even on states of trace
zero. The bound by trace times log dimension allows a sum over classical
data whose total mass is at most one.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Real Matrix Finset Polynomial
open scoped ComplexOrder BigOperators
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}

theorem entropy_smul {s : ℝ} (hs : 0 ≤ s) (hp : P.PosSemidef) :
    entropy (s • P) = P.trace.re * negMulLog s + s * entropy P := by
  let p := hp.isHermitian.eigenvalues
  have hc : (s • P).charpoly = ∏ j, (X - C ((s * p j : ℝ) : ℂ)) := by
    conv_lhs =>
      rw [hp.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul,
        ← Matrix.mul_smul, charpoly_mul_comm, ← mul_assoc]
    simp [← diagonal_smul, charpoly_diagonal, Complex.real_smul, p]
  have hr : (s • P).charpoly.roots = Multiset.map (fun i => ((s * p i : ℝ) : ℂ)) univ.val := by
    rw [hc, Polynomial.roots_prod]
    · simp [-Complex.ofReal_mul]
    · simp [-Complex.ofReal_mul, Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h := (hp.smul hs).isHermitian
  rw [h.roots_charpoly_eq_eigenvalues] at hr
  have he := congrArg (fun u : Multiset ℂ => (u.map fun z => negMulLog z.re).sum) hr
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re, Finset.sum_map_val] at he
  have ht : ∑ j, p j = P.trace.re := (trace_eigen hp).symm
  rw [entropy_spectrum h, he, entropy_spectrum hp.isHermitian]
  simp only [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, ht, p]

theorem workPotential_smul {s : ℝ} (hs : 0 ≤ s) (hp : P.PosSemidef) :
    workPotential (s • P) = s * workPotential P := by
  have ht : workPotential (s • P) = entropy (s • P) - negMulLog (s * P.trace.re) := by
    rw [workPotential, trace_smul, Complex.smul_re, smul_eq_mul]
    simp [negMulLog]
  rw [ht, entropy_smul hs hp, negMulLog_mul, workPotential]
  unfold negMulLog
  ring

theorem workPotential_le_log [Nonempty I] (hp : P.PosSemidef) :
    workPotential P ≤ P.trace.re * log (Fintype.card I) := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n; positivity
  let p := hp.isHermitian.eigenvalues
  have ht : ∑ j, p j = P.trace.re := (trace_eigen hp).symm
  have h := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ : I => n⁻¹)
    (p := p) (by intros; positivity) (by simp [n, Fintype.card_ne_zero])
    (fun i _ => hp.eigenvalues_nonneg i)
  simp only [smul_eq_mul, ← mul_sum, ht, negMulLog_mul] at h
  simp only [negMulLog, log_inv] at h
  rw [workPotential, entropy_spectrum hp.isHermitian]
  change (∑ j, negMulLog (p j)) + _ ≤ _ * log n
  unfold negMulLog
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp
  linarith only [h]

end
end Collision.CubeRoot.LocalFit
