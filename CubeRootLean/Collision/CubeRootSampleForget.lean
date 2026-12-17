module

public import Collision.CubeRootSplitEntropy
import Mathlib.Tactic

/-! # Budget for forgetting one sampled label

The sample reveals an arbitrary coordinate family ζ. The separate
label ℓ can be the recorded value of a single query address omitted
from ζ. The work can be restricted to any group before using the bound.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real Function Sampling
open scoped ComplexOrder BigOperators Classical
noncomputable section

variable {A V D I J : Type} [Fintype A] [Fintype V] [Fintype D] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq V] [DecidableEq I] [DecidableEq D] [DecidableEq J]
    (X : Matrix I J ℂ) (ζ : A → J → Option V) (ℓ : J → D)

abbrev splitReveal (d : D) := revealColumns (restrictColumns X ℓ d) ζ

def splitPrice (b : A → Bool) :=
  (∑ d, (splitReveal X ζ ℓ d).potential entropy b) -
    (revealColumns X ζ).potential entropy b

def splitCost (b : A → Bool) (i : A) :=
  ∑ z, forgetInfo (fun d => (splitReveal X ζ ℓ d).X b z)
    (fun y d => (splitReveal X ζ ℓ d).Y b z i y)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem splitReveal_sum (b : A → Bool) (z : StringAt A V) :
    ∑ d, gram ((splitReveal X ζ ℓ d).X b z) = gram ((revealColumns X ζ).X b z) := by
  have he d : (splitReveal X ζ ℓ d).X b z =
      restrictColumns ((revealColumns X ζ).X b z) ℓ d := by
    ext i j
    simp only [splitReveal, revealColumns, restrictColumns, of_apply]
    split_ifs <;> rfl
  simp_rw [he]
  exact restrictColumns_gram _ _

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem splitReveal_y (b : A → Bool) (z : StringAt A V) (i : A) (y : Option V) :
    ∑ d, gram ((splitReveal X ζ ℓ d).Y b z i y) =
      gram ((revealColumns X ζ).Y b z i y) := by
  have he d : (splitReveal X ζ ℓ d).Y b z i y =
      restrictColumns ((revealColumns X ζ).Y b z i y) ℓ d := by
    ext a j
    simp only [splitReveal, revealColumns, restrictColumns, of_apply]
    split_ifs <;> rfl
  simp_rw [he]
  exact restrictColumns_gram _ _

omit [DecidableEq J] in
theorem splitPrice_bounds [Nonempty D] (b : A → Bool) :
    0 ≤ splitPrice X ζ ℓ b ∧
      splitPrice X ζ ℓ b ≤ (gram X).trace.re * log (Fintype.card D) := by
  unfold splitPrice Reveal.potential
  rw [sum_comm, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun z _ => sub_nonneg.mpr ?_
    rw [← splitReveal_sum X ζ ℓ]
    exact entropy_le_split _
  · conv_rhs => rw [← revealColumns_partition X ζ b, trace_sum, Complex.re_sum, sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [← splitReveal_sum X ζ ℓ]
    exact split_le_entropy _

theorem splitCost_nonneg (b : A → Bool) (i : A) :
    0 ≤ splitCost X ζ ℓ b i := by
  refine sum_nonneg fun z _ => ?_
  have hh := average_forget_info (fun d => (splitReveal X ζ ℓ d).X b z)
    (fun y d => (splitReveal X ζ ℓ d).Y b z i y)
    (fun d => (splitReveal X ζ ℓ d).total b z i) (fun _ => 1) (fun _ => zero_le_one)
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 8)
  exact le_trans (by unfold hs mass; positivity) hh

omit [DecidableEq J] in
theorem splitCost_eq (b : A → Bool) (i : A) :
    splitCost X ζ ℓ b i =
      if b i then 0 else splitPrice X ζ ℓ b - splitPrice X ζ ℓ (update b i true) := by
  have he : entropy (0 : Matrix I I ℂ) = 0 := by
    simpa [workPotential] using workPotential_zero I
  unfold splitCost forgetInfo
  simp only [pool_gram, splitReveal_sum, splitReveal_y]
  rw [sum_sub_distrib, sum_comm, (revealColumns X ζ).step entropy he b i]
  simp_rw [fun d => (splitReveal X ζ ℓ d).step entropy he b i]
  cases b i <;> simp only [ite_true, Bool.false_eq_true, ite_false, sum_const_zero,
    splitPrice, sum_sub_distrib] <;> ring

theorem sampled_forget_start [Nonempty D] {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    sampleCost ε (fun b => ∑ i, splitCost X ζ ℓ b i) ≤
      splitPrice X ζ ℓ (fun _ => false) / ε := by
  let f (b : A → Bool) := -splitPrice X ζ ℓ b
  have h (b) (i) : increment f i b = splitCost X ζ ℓ (update b i false) i := by
    simp only [increment, f, splitCost_eq, update_self, Bool.false_eq_true, ite_false,
      update_idem, neg_sub_neg]
  have heq : (fun b => ∑ i, splitCost X ζ ℓ b i) = remaining f := by
    funext b
    refine sum_congr rfl fun i _ => ?_
    cases hi : b i
    · rw [ite_eq_right (by decide : ¬false = true), h, ← hi, update_eq_self]
    · simp [splitCost_eq, hi]
  rw [heq]
  have hinc : ∀ i b, 0 ≤ increment f i b := fun i b => by
    rw [h]
    exact splitCost_nonneg _ _ _ _ _
  have hz : mean f 0 = f (fun _ => false) := by
    unfold mean
    rw [sum_eq_single (fun _ => false)]
    · simp [weight]
    · intro b _ hb
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
      have hi' : b i = true := Bool.eq_true_of_not_eq_false hi
      rw [weight, prod_eq_zero (mem_univ i) (by simp [hi']), zero_mul]
    · simp
  have hm : mean f ε ≤ 0 :=
    sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (weight_nonneg he.le he' b)
      (neg_nonpos.mpr (splitPrice_bounds X ζ ℓ b).1)
  apply div_le_div_of_nonneg_right _ he.le
  apply (sampleder_interval f le_rfl he.le he' hinc).trans
  rw [hz]
  change mean f ε - -splitPrice X ζ ℓ (fun _ => false) ≤ _
  rw [sub_neg_eq_add]
  exact add_le_of_nonpos_left hm

theorem sampled_forget [Nonempty D] {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    sampleCost ε (fun b => ∑ i, splitCost X ζ ℓ b i) ≤
      (gram X).trace.re * log (Fintype.card D) / ε :=
  (sampled_forget_start X ζ ℓ he he').trans
    (div_le_div_of_nonneg_right (splitPrice_bounds X ζ ℓ _).2 he.le)

end
end Collision.CubeRoot.LocalFit
