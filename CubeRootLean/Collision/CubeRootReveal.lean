module

public import Collision.CubeRootRecordTag
public import Collision.CubeRootPartnerSingle
public import Collision.CubeRootSampling
import Mathlib.Tactic

/-! # Sampling the records of a measured ensemble

A string uses the blank everywhere outside the sample. Revealing one
new coordinate splits each work Gram matrix into a family indexed by
the label at that address, including the blank. Summing any potential
over the refined strings is an exact reindexing.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators Matrix.Norms.L2Operator
noncomputable section

open Function Sampling
variable {A V I J K : Type} [Fintype A] [Fintype V] [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq A] [DecidableEq V] [DecidableEq I] [DecidableEq K]

abbrev StringAt (A V : Type) := A → Option V

/-- Work matrices before and after revealing a nonsampled address.
The second equality specifies what the columns measure. -/
structure Reveal (A V I J K : Type) [Fintype V] [Fintype J] [Fintype K]
    [DecidableEq A] [DecidableEq V] where
  X : (A → Bool) → StringAt A V → Matrix I J ℂ
  Y : (A → Bool) → StringAt A V → A → Option V → Matrix I K ℂ
  total : ∀ b z i, (∑ y, gram (Y b z i y)) = gram (X b z)
  next : ∀ b z i y, b i = false → gram (Y b z i y) =
    if z i = none then gram (X (update b i true) (update z i y)) else 0
  sampled : ∀ b z i y, b i = true → gram (Y b z i y) =
    if y = none then gram (X b z) else 0

omit [Fintype A] [Fintype V] [DecidableEq V] in
private def swapSlot (i : A) : StringAt A V × Option V ≃ StringAt A V × Option V :=
  ⟨fun w => (update w.1 i w.2, w.1 i), fun w => (update w.1 i w.2, w.1 i),
    by intro w; simp, by intro w; simp⟩

theorem slot_sum (i : A) (f : StringAt A V → ℝ) :
    (∑ z : StringAt A V, ∑ y : Option V, if z i = none then f (update z i y) else 0) =
      ∑ z, f z := by
  let h (w : StringAt A V × Option V) := if w.2 = none then f w.1 else 0
  have hh := (swapSlot i (V := V)).sum_comp h
  simpa only [Fintype.sum_prod_type, h, swapSlot, Equiv.coe_fn_mk, sum_ite_eq',
    mem_univ, ite_true] using hh

namespace Reveal
variable (R : Reveal A V I J K) (f : Matrix I I ℂ → ℝ)

def potential (b : A → Bool) := ∑ z, f (gram (R.X b z))

def cost (b : A → Bool) :=
  ∑ z, ∑ i, (f (gram (R.X b z)) - ∑ y, f (gram (R.Y b z i y)))

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem step (hf : f 0 = 0) (b : A → Bool) (i : A) :
    (∑ z, (f (gram (R.X b z)) - ∑ y, f (gram (R.Y b z i y)))) =
    if b i then 0 else R.potential f b - R.potential f (update b i true) := by
  cases h : b i
  · rw [sum_sub_distrib]
    simp only [Bool.false_eq_true, ite_false, R.next _ _ i _ h, apply_ite f, hf, potential]
    rw [slot_sum i (fun z => f (gram (R.X (update b i true) z)))]
  · simp [R.sampled _ _ i _ h, apply_ite f, hf]

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem cost_eq (hf : f 0 = 0) :
    R.cost f = remaining (fun b => -R.potential f b) := by
  funext b
  rw [cost, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [R.step f hf, increment]
  cases h : b i
  · have h1 := update_eq_self i b
    rw [h] at h1
    simp only [Bool.false_eq_true, ite_false, h1, neg_sub_neg]
  · simp

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem average_cost {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hf : f 0 = 0)
    (hn : ∀ b z, 0 ≤ f (gram (R.X b z)))
    (hd : ∀ b z i, 0 ≤ f (gram (R.X b z)) - ∑ y, f (gram (R.Y b z i y))) :
    (∫ θ in (0:ℝ)..ε, mean (R.cost f) θ) / ε ≤ R.potential f (fun _ => false) / ε := by
  let F := fun b => -R.potential f b
  have hinc (i : A) (b : A → Bool) : 0 ≤ increment F i b := by
    have h := R.step f hf (update b i false) i
    simp only [update_self, Bool.false_eq_true, ite_false, update_idem] at h
    rw [increment]
    dsimp only [F]
    rw [neg_sub_neg, ← h]
    exact sum_nonneg fun z _ => hd _ z i
  have hz : mean F 0 = F (fun _ => false) := by
    unfold mean
    rw [sum_eq_single (fun _ => false)]
    · simp [weight]
    · intro b _ hb
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
      have hi' : b i = true := Bool.eq_true_of_not_eq_false hi
      rw [weight, prod_eq_zero (mem_univ i) (by simp [hi']), zero_mul]
    · simp
  have hn' : mean F ε ≤ 0 := by
    apply sum_nonpos
    intro b _
    exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg he.le he' b)
      (neg_nonpos.mpr (sum_nonneg fun z _ => hn b z))
  rw [R.cost_eq f hf]
  refine div_le_div_of_nonneg_right ((sampleder_interval F le_rfl he.le he' hinc).trans ?_) he.le
  rw [hz]
  change mean F ε - -R.potential f (fun _ => false) ≤ _
  rw [sub_neg_eq_add]
  exact add_le_of_nonpos_left hn'

end Reveal

end
end Collision.CubeRoot.LocalFit
