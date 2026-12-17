module

public import Collision.CubeRootPoolLoss
import Mathlib.Tactic

/-! # All sampled query groups

The quantum and scalar forgetting bounds are weighted by the mass of
a group. The change of conditional probabilities is summed over groups
before charging it to the entropy of the group label.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real Sampling Records
open scoped BigOperators Classical ComplexOrder
noncomputable section

variable {A V B I J : Type} [Fintype A] [Fintype V] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq V] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {ε a : ℝ}

theorem sampleCost_le (he : 0 < ε) (he' : ε ≤ 1) {f g : (A → Bool) → ℝ}
    (h : ∀ b, f b ≤ g b) : sampleCost ε f ≤ sampleCost ε g := by
  apply div_le_div_of_nonneg_right _ he.le
  apply intervalIntegral.integral_mono_on he.le ((continuous_mean f).intervalIntegrable _ _)
    ((continuous_mean g).intervalIntegrable _ _)
  exact fun θ hθ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (h b) (weight_nonneg hθ.1 (hθ.2.trans he') b)

theorem sampleCost_mul (c : ℝ) (f : (A → Bool) → ℝ) :
    sampleCost ε (fun b => c * f b) = c * sampleCost ε f := by
  simpa only [Fintype.sum_unique] using
    sampleCost_sum (ε := ε) (fun _ : Unit => c) (fun _ => f)

omit [DecidableEq B] in
theorem sampleCost_sums (f : B → (A → Bool) → ℝ) :
    sampleCost ε (fun b => ∑ u, f u b) = ∑ u, sampleCost ε (f u) := by
  simpa only [one_mul] using sampleCost_sum (ε := ε) (fun _ => 1) f

variable (X : Matrix I J ℂ) (ζ : A → J → Option V)
  (g : I → Option B) (addr : B → A) (c m : ℝ)

def groupCost (b : A → Bool) :=
  ∑ u, if b (addr u) then
    poolLoss X (omitLabel ζ (addr u)) g (some u) c m (ζ (addr u)) b else 0

def groupFlat (u : B) :=
  flatCost (rowsOf X g (some u)) (omitLabel ζ (addr u)) (ζ (addr u))

def groupQuantum (u : B) :=
  quantumCost (rowsOf X g (some u)) (omitLabel ζ (addr u)) (ζ (addr u))

theorem groupCost_le (b : A → Bool) :
    groupCost X ζ g addr c m b ≤
      1014 * ((∑ u, groupFlat X ζ g addr u b) + ∑ i, sectorRelative X ζ g b i) +
      16 * ∑ u, groupQuantum X ζ g addr u b := by
  let f (u : B) := if b (addr u) then relCost X ζ g (some u) b else 0
  have hf : ∑ u, f u ≤ ∑ i, sectorRelative X ζ g b i := by
    let s : Option B → Prop := fun x => x.elim False (fun u => b (addr u) = true)
    have h := relBlock_bound X ζ s g b
    rw [Fintype.sum_option] at h
    rw [ite_eq_right (show ¬s none from id), zero_add] at h
    apply le_trans _ h
    refine sum_le_sum fun u _ => ?_
    cases hu : b (addr u) <;> simp [s, f, hu, relCost]
  apply le_trans _ (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hf _) (by norm_num : (0:ℝ) ≤ 1014)) _)
  rw [← sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  unfold f
  split
  · rename_i hb
    exact poolLoss_omit X ζ g (some u) c m (addr u) b hb
  · have h₁ : 0 ≤ groupFlat X ζ g addr u b :=
      sum_nonneg fun _ _ => splitCost_nonneg _ _ _ _ _
    have h₂ : 0 ≤ groupQuantum X ζ g addr u b :=
      sum_nonneg fun _ _ => splitCost_nonneg _ _ _ _ _
    linarith

theorem sampled_groups (he : 0 < ε) (he' : ε ≤ 1) (ha : 0 < a) :
    sampleCost ε (groupCost X ζ g addr c m) ≤
      1030 * ((∑ u, blockProb g (gram X) (some u)) * log (Fintype.card (Option V)) / ε) +
      1014 * (sectorPrice a g (gram X) / ε) := by
  let q := (∑ u, blockProb g (gram X) (some u)) * log (Fintype.card (Option V)) / ε
  have hf : ∑ u, sampleCost ε (groupFlat X ζ g addr u) ≤ q := by
    apply (sum_le_sum fun u _ => sampled_forget (flattenWork (rowsOf X g (some u)))
      (fun i j => omitLabel ζ (addr u) i j.2) (fun j => ζ (addr u) j.2) he he').trans_eq
    simp only [gram, ← hs_trace, hs_flattenWork, hs_rowsOf, ← sum_div, ← Finset.sum_mul]
    rfl
  have hq : ∑ u, sampleCost ε (groupQuantum X ζ g addr u) ≤ q := by
    apply (sum_le_sum fun u _ => sampled_forget (rowsOf X g (some u))
      (omitLabel ζ (addr u)) (ζ (addr u)) he he').trans_eq
    simp only [gram, ← hs_trace, hs_rowsOf, ← sum_div, ← Finset.sum_mul]
    rfl
  apply (sampleCost_le he he' (groupCost_le X ζ g addr c m)).trans
  rw [sampleCost_add, sampleCost_mul, sampleCost_mul, sampleCost_add,
    sampleCost_sums, sampleCost_sums (groupQuantum X ζ g addr)]
  have hr := sampled_sectorRelative X ζ he he' ha g
  change _ ≤ 1030 * q + _
  linarith only [hf,hq,hr]

omit [DecidableEq J] in
theorem sampled_refit_loss (he : 0 < ε) (he' : ε ≤ 1) (ha : 0 < a) :
    sampleCost ε ((revealColumns X ζ).loss g) ≤ sectorPrice a g (gram X) / ε := by
  refine (revealColumns X ζ).loss_budget _ he he' fun b => ?_
  apply (sum_le_sum fun z _ => pinchCost_le_price ha g
    (gram_pos ((revealColumns X ζ).X b z))).trans_eq
  rw [sectorPrice_sum, revealColumns_partition]

end
end Collision.CubeRoot.LocalFit
