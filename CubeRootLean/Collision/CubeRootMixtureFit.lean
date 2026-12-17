module

public import Collision.CubeRootMixtureReveal
public import Collision.CubeRootPrefixBudget
import all Collision.CubeRootRank
import Mathlib.Tactic

/-! # Combining the two costs of a fitted record

The information cost depends only on the rank of the work state. This
permits an arbitrarily large number of possible Kraus outcomes.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real PartialCompression LocalFit Sampling
open scoped BigOperators Classical Matrix ComplexOrder Matrix.Norms.L2Operator
noncomputable section

namespace LocalFit

theorem workPotential_le_rank {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}
    (hp : P.PosSemidef) {M : ℕ} (hM : 0 < M) (hr : P.rank ≤ M) :
    workPotential P ≤ P.trace.re * log M := by
  let p := hp.isHermitian.eigenvalues
  have ht : ∑ i, p i = P.trace.re := (trace_eigen hp).symm
  have hn (i) : 0 ≤ p i := hp.eigenvalues_nonneg i
  have hz : 0 ≤ P.trace.re := hp.trace_nonneg.1
  rcases hz.eq_or_lt with h0 | h0
  · have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp (ht.trans h0.symm)
    have h (i) : hp.isHermitian.eigenvalues i = 0 := he i (mem_univ _)
    simp [workPotential, entropy_spectrum hp.isHermitian, h, ← h0]
  let s := P.trace.re⁻¹
  have hs : 0 < s := inv_pos.mpr h0
  have hsum : ∑ i, s * p i = 1 := by rw [← mul_sum, ht]; exact inv_mul_cancel₀ h0.ne'
  have hr' : Fintype.card {i // s * p i ≠ 0} ≤ M := by
    rw [hp.isHermitian.rank_eq_card_non_zero_eigs] at hr
    simpa [hs.ne', p] using hr
  have h := Circuit.spectral_entropy (fun i => s * p i) (fun i => mul_nonneg hs.le (hn i))
    M hM hr'
  rw [hsum, one_mul, add_le_add_iff_right] at h
  have he : (∑ i, -(s * p i) * log (s * p i)) = s * workPotential P := by
    rw [workPotential, entropy_spectrum hp.isHermitian, mul_add, mul_sum]
    change (∑ i, -(s * p i) * log (s * p i)) =
      (∑ i, s * negMulLog (p i)) + s * (P.trace.re * log P.trace.re)
    conv_rhs => rhs; rw [← ht, sum_mul, mul_sum]
    rw [← sum_add_distrib, ht]
    refine sum_congr rfl fun i _ => ?_
    by_cases hpi : p i = 0
    · simp [hpi]
    rw [log_mul hs.ne' hpi, show log s = -log P.trace.re from log_inv _, negMulLog]
    ring
  rw [he] at h
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [← mul_assoc, show s * P.trace.re = 1 from inv_mul_cancel₀ h0.ne', one_mul]
  exact h

end LocalFit

namespace Records

variable {X Y I J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {m c ε ρ : ℝ}
  (A : (X → Bool) → Matrix I (Database X Y × J) ℂ)

def mixtureFitError (ρ c m : ℝ) (b : X → Bool) : ℝ :=
  mean (fun F => ∑ d, (mixtureReveal A F d).fitError c m b) ρ

omit [DecidableEq J] in
theorem mixture_potential {M : ℕ} (hM : 0 < M)
    (F : X → Bool) (hrank : (A F).rank ≤ M) (ht : (gram (A F)).trace.re ≤ 1) :
    ∑ d, (mixtureReveal A F d).potential workPotential (fun _ => false) ≤ log M := by
  let W := fun d => restrictColumns (A F) (fun j => outside (F,F) j.1) d
  have hw (d) : (gram (W d)).rank ≤ M := by
    apply (Matrix.rank_mul_le_left ..).trans
    apply le_trans _ hrank
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    by_cases he : outside (F,F) j.1 = d
    · have hc : (W d).col j = (A F).col j := by
        funext r
        simp [W,Matrix.col,restrictColumns,he]
      rw [hc]
      exact Submodule.subset_span ⟨j,rfl⟩
    · have hc : (W d).col j = 0 := by
        funext r
        simp [W,Matrix.col,restrictColumns,he]
      rw [hc]
      exact Submodule.zero_mem _
  simp only [mixtureReveal,revealColumns_start _ _ _ (workPotential_zero I)]
  apply (sum_le_sum fun d _ => workPotential_le_rank (gram_pos (W d)) hM (hw d)).trans
  rw [← sum_mul, ← Complex.re_sum, ← Matrix.trace_sum, show ∑ d, gram (W d) = gram (A F)
    from restrictColumns_gram _ _]
  exact mul_le_of_le_one_left (log_nonneg (by exact_mod_cast hM)) ht

theorem mixture_fit_bound [Nonempty Y] {M : ℕ} (hM : 0 < M)
    (hrank : ∀ F, (A F).rank ≤ M) (ht : ∀ F, (gram (A F)).trace.re ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hc : 0 ≤ c) (hm : 0 ≤ m) :
    sampleCost ε (mixtureFitError A ρ c m) ≤
      8 * (log M / ε + sampleCost ε (mixtureBadMass A ρ c m)) := by
  unfold mixtureFitError mixtureBadMass
  rw [sampleCost_blocks ρ (fun F d => (mixtureReveal A F d).fitError c m),
    sampleCost_blocks ρ (fun F d => (mixtureReveal A F d).bad c m)]
  have hF (F : X → Bool) :
      ∑ d, sampleCost ε ((mixtureReveal A F d).fitError c m) ≤
      8 * (log M / ε + ∑ d, sampleCost ε ((mixtureReveal A F d).bad c m)) := by
    apply (sum_le_sum fun d _ => (mixtureReveal A F d).fit_budget he he' hc hm).trans
    rw [← mul_sum, sum_add_distrib, ← sum_div]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right (mixture_potential A hM F (hrank F) (ht F)) he.le) le_rfl)
      (by norm_num)
  rw [mean, mean]
  apply (sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (hF F) (weight_nonneg hr hr' F)).trans_eq
  simp only [mul_left_comm (weight ρ _) (8:ℝ), ← mul_sum, mul_add, sum_add_distrib,
    ← sum_mul, weight_sum, one_mul]

end Records
end
end Collision.CubeRoot
