module

public import Collision.Quadrature
public import Collision.MaskFilter

/-! Independent copies of the finite moment-matching mask. Measuring whether a
specified address is erased has probability `δ`, even after the other address
multipliers are averaged with arbitrary prescribed visit counts. -/

@[expose] public section
namespace Collision.PhaseMask.FiniteLaw
open Function Finset
open scoped BigOperators
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {b : ℕ} {δ c : ℝ} (law : FiniteLaw b δ c)

abbrev Atom := Option (Fin law.size)
abbrev Table (X : Type) := X → law.Atom

def value (a : law.Atom) : ℂ := a.elim 0 law.phase
def prob (a : law.Atom) : ℝ := a.elim δ law.weight

def sector (ω : law.Table X) (x : Option X) : ℂ := x.elim (c:ℂ) (fun i => law.value (ω i))
def weightTable (ω : law.Table X) : ℝ := ∏ x, law.prob (ω x)

omit [Fintype X] [DecidableEq X] in
theorem contract (hc : 0 ≤ c) (hc1 : c ≤ 1) (ω : law.Table X) (x : Option X) : ‖law.sector ω x‖ ≤ 1 := by
  cases x with
  | none => simpa [sector, abs_of_nonneg hc] using hc1
  | some i => cases h : ω i <;> simp [sector, value, h, law.unit_norm]

omit [DecidableEq X] in
theorem nonneg_table (hδ : 0 ≤ δ) (ω : law.Table X) : 0 ≤ law.weightTable ω := by
  apply prod_nonneg; intro i _; cases h : ω i <;> simp [prob, hδ, law.nonneg]

theorem sum_table : (∑ ω : law.Table X, law.weightTable ω) = 1 := by
  change (∑ ω : law.Table X, ∏ x, law.prob (ω x)) = 1
  rw [← Fintype.prod_sum]
  simp [Fintype.sum_option, prob, law.total]

def mono {V : Type} [Fintype V] (Z : V → ℂ) (v : V → ℕ) : ℂ := ∏ x, (Z x)^(v x)

/-- Pinning one coordinate to the zero atom contributes its probability exactly
once, irrespective of how many of the remaining addresses a history revisits. -/
theorem pin_moment (j : X) (v : X → ℕ) (hv : ∀ i, v i ≤ b) :
    (∑ ω : law.Table X, (if ω j = none then (law.weightTable ω : ℂ) else 0) * mono (law.value ∘ ω) v) =
      (δ:ℂ) * mono (fun i => if i = j then 0 else (c:ℂ)) v := by
  let p (i : X) (a : law.Atom) : ℂ := if i = j ∧ a ≠ none then 0 else law.prob a
  have hp (ω : law.Table X) : (if ω j = none then (law.weightTable ω:ℂ) else 0) = ∏ i, p i (ω i) := by
    by_cases h : ω j = none
    · simp only [h, ite_true, weightTable, Complex.ofReal_prod]; congr 1; funext i
      by_cases hi : i = j <;> simp [p, hi, h]
    · rw [ite_eq_right h]; exact (prod_eq_zero (i := j) (mem_univ _) (by simp [p,h])).symm
  have one_site (i : X) : (∑ a : law.Atom, p i a * law.value a ^ v i) =
      (if i = j then (δ:ℂ) else 1) * (if i = j then (0:ℂ) else c) ^ v i := by
    by_cases h : i = j
    · simp [p, h, value, prob]
    · simpa [p, h, Fintype.sum_option, value, prob] using law.moments (v i) (hv i)
  simp_rw [hp, mono, ← prod_mul_distrib, comp_apply]
  rw [← Fintype.prod_sum (fun (i : X) (a : law.Atom) => p i a * law.value a ^ v i)]
  simp_rw [one_site, prod_mul_distrib]
  simp

/-- The probability that the random mask erases a given address. -/
theorem marginal (j : X) : (∑ ω : law.Table X, if ω j = none then law.weightTable ω else 0) = δ := by
  have h := law.pin_moment j (fun _ => 0) (fun _ => Nat.zero_le _)
  have hr := congrArg Complex.re h
  simpa [mono, Complex.re_sum, apply_ite Complex.re] using hr

end
end Collision.PhaseMask.FiniteLaw
