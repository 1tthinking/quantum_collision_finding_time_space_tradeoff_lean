module

public import Collision.CubeRootHellinger
public import Collision.CubeRootClippedFit
import Mathlib.Tactic

/-! # Comparing record probabilities before and after forgetting

Use three comparisons in the order prescribed by the conditioning data.
The first and last add the sector to the conditioning. The middle one
adds the record to be forgotten within this sector. In every relative
entropy the more conditioned distribution comes first.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Real Matrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section

variable {V Z : Type} [Fintype V] [Fintype Z]

def classicalLaw (p : V → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1

/-- The first law vanishes wherever the second one vanishes. -/
def classicalSupported (p q : V → ℝ) : Prop := ∀ y, q y = 0 → p y = 0

def classicalEntropy (p : V → ℝ) : ℝ := ∑ y, negMulLog (p y)

def classicalRelative (p q : V → ℝ) : ℝ :=
  ∑ y, p y * (log (p y) - log (q y))

/-- The scalar Hellinger estimate also holds when both entries are zero. -/
theorem hellinger_entry {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) :
    (√x - √y)^2 ≤ x * (log x - log y) - x + y := by
  rcases hy.eq_or_lt with h | h
  · simp [hs h.symm, h.symm]
  have he := hellinger_scalar hx h
  unfold negMulLog at he
  linarith only [he]

theorem hellinger_classical (p q : V → ℝ) (hp : classicalLaw p) (hq : classicalLaw q)
    (hs : classicalSupported p q) :
    (∑ y, (√(p y) - √(q y))^2) ≤ classicalRelative p q := by
  apply (sum_le_sum fun y _ => hellinger_entry (hp.1 y) (hq.1 y) (hs y)).trans_eq
  rw [sum_add_distrib, sum_sub_distrib, hp.2, hq.2, sub_add_cancel]
  rfl

/-- Compare the laws given the old sample, the old sample and sector,
the full sample and sector, and finally just the full sample. -/
theorem scale_path (p a b q : V → ℝ)
    (hp : classicalLaw p) (ha : classicalLaw a) (hb : classicalLaw b) (hq : classicalLaw q)
    (hap : classicalSupported a p) (hba : classicalSupported b a)
    (hbq : classicalSupported b q) :
    (∑ y, (√(p y) - √(q y))^2) ≤
      3 * (classicalRelative a p + classicalRelative b a + classicalRelative b q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (hellinger_classical a p ha hp hap) (hellinger_classical b a hb ha hba))
    (hellinger_classical b q hb hq hbq)) (by norm_num : (0:ℝ) ≤ 3))
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y _ => ?_
  generalize √(p y) = x
  generalize √(a y) = r
  generalize √(b y) = s
  generalize √(q y) = t
  linarith only [sq_nonneg ((x - r) - (r - s)), sq_nonneg ((r - s) - (s - t)),
    sq_nonneg ((x - r) - (s - t))]

omit [Fintype V] in
/-- On a positive-weight block the conditional law is supported on the
mixture. A zero-weight block need not satisfy any support constraint. -/
theorem classical_support_of_mixture (w : Z → ℝ) (P : Z → V → ℝ) (q : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hp : ∀ z y, 0 ≤ P z y)
    (hm : ∀ y, ∑ z, w z * P z y = (∑ z, w z) * q y) {z : Z} (hz : 0 < w z) :
    classicalSupported (P z) q := by
  intro y hy
  have h := hm y
  rw [hy, mul_zero] at h
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (hp i y))).mp h z
    (mem_univ z)
  exact (mul_eq_zero.mp he).resolve_left hz.ne'

/-- Conditional information for arbitrary block masses. No division by a
possibly zero total mass is used. -/
theorem classical_information_weighted (w : Z → ℝ) (P : Z → V → ℝ) (q : V → ℝ)
    (hm : ∀ y, ∑ z, w z * P z y = (∑ z, w z) * q y) :
    (∑ z, w z * classicalRelative (P z) q) =
      (∑ z, w z) * classicalEntropy q - ∑ z, w z * classicalEntropy (P z) := by
  simp only [classicalRelative, classicalEntropy, negMulLog, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset Z)), ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, hm, neg_mul, mul_neg, sum_neg_distrib]
  ring

/-- Average relative entropy against a probability mixture is the
classical information gained by learning the mixture index. -/
theorem classical_information (w : Z → ℝ) (P : Z → V → ℝ) (q : V → ℝ)
    (hw : ∑ z, w z = 1) (hm : ∀ y, ∑ z, w z * P z y = q y) :
    (∑ z, w z * classicalRelative (P z) q) =
      classicalEntropy q - ∑ z, w z * classicalEntropy (P z) := by
  simpa only [hw, one_mul] using classical_information_weighted w P q
    (fun y => by rw [hw, one_mul, hm])

/-- Sum the path over the forgotten record at one fixed sector. The
middle comparison becomes conditional information. Both outer comparisons
are left in a form that can be summed over sectors by the same identity. -/
theorem scale_path_conditional (w : Z → ℝ) (p a : V → ℝ) (b q : Z → V → ℝ)
    (hw : ∀ z, 0 ≤ w z)
    (hp : classicalLaw p) (ha : classicalLaw a) (hb : ∀ z, classicalLaw (b z))
    (hq : ∀ z, classicalLaw (q z))
    (hap : 0 < ∑ z, w z → classicalSupported a p)
    (hm : ∀ y, ∑ z, w z * b z y = (∑ z, w z) * a y)
    (hbq : ∀ z, 0 < w z → classicalSupported (b z) (q z)) :
    (∑ z, w z * ∑ y, (√(p y) - √(q z y))^2) ≤
      3 * ((∑ z, w z) * classicalRelative a p +
        ((∑ z, w z) * classicalEntropy a - ∑ z, w z * classicalEntropy (b z)) +
        ∑ z, w z * classicalRelative (b z) (q z)) := by
  rw [← classical_information_weighted w b a hm, sum_mul, ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rcases (hw z).eq_or_lt with hz | hz
  · simp [← hz]
  have ht := hz.trans_le (single_le_sum (s := univ) (fun i _ => hw i) (mem_univ z))
  have hba := classical_support_of_mixture w b a hw (fun i => (hb i).1) hm hz
  rw [← mul_add, ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (scale_path p a (b z) (q z) hp ha (hb z) (hq z) (hap ht) hba (hbq z hz)) hz.le

section Clipping

variable {I J K H A : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype H] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Apply the scale comparison to all nonblank clipped fits. The
information costs still include the blank outcome. The block mass is
that of the restricted rows W, which can depend on the sector. -/
theorem clipped_scale_path (X : Matrix I J ℂ) (Y : A → V → Matrix I K ℂ)
    (W : Matrix H J ℂ) (c m : ℝ) (p a b q : A → Option V → ℝ)
    (hp : ∀ i, classicalLaw (p i)) (ha : ∀ i, classicalLaw (a i))
    (hb : ∀ i, classicalLaw (b i)) (hq : ∀ i, classicalLaw (q i))
    (hap : ∀ i, classicalSupported (a i) (p i)) (hba : ∀ i, classicalSupported (b i) (a i))
    (hbq : ∀ i, classicalSupported (b i) (q i)) :
    (∑ y, ∑ i, hs (W * clipped X Y c m (fun j v => p j (some v)) y i -
      W * clipped X Y c m (fun j v => q j (some v)) y i)) ≤
      (507 * ∑ i, (classicalRelative (a i) (p i) + classicalRelative (b i) (a i) +
        classicalRelative (b i) (q i))) * hs W := by
  apply (sum_le_sum fun y _ => clipped_hs_lip X Y W c m (fun j v => p j (some v))
    (fun j v => q j (some v)) y).trans
  rw [← sum_mul, ← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_right _ (by unfold hs mass; positivity)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := scale_path _ _ _ _ (hp i) (ha i) (hb i) (hq i) (hap i) (hba i) (hbq i)
  rw [Fintype.sum_option] at he
  linarith only [he, sq_nonneg (√(p i none) - √(q i none))]

end Clipping

end
end Collision.CubeRoot.LocalFit
