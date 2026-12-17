module

public import Collision.CubeRootForcing
public import Collision.CubeRootMaskLaw
import Mathlib.Tactic

/-! # Masked trajectory comparisons on actual circuits

For each mask there is a single sequence of replacement inputs, shared
by every prospective partner. A comparison run on the table changed at
that partner can have arbitrary initial data and two kinds of errors.
Only errors away from the retained pair get the sparse factor.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Function Circuit
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Q] [Fintype B]
  {r : ℝ} {t b : ℕ}

abbrev PairField (X Y B : Type) (t : ℕ) (E : Type) :=
  AddressPair X → (X → Y) → Y → History B t → E

/-- An approximate solution to (forced) for every outcome of the mask. -/
structure Comparison (X Y Q B : Type) [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B] (t b : ℕ) (r : ℝ) where
  rates : ℕ
  coins : ℕ
  law : MaskLaw X (Fin rates) (Fin coins) r
  x : MaskSample X (Fin rates) (Fin coins) → ResponseInput X Y Q B (History B t)
  initial : PairField X Y B t (MaskSample X (Fin rates) (Fin coins) → Q → ℂ)
  own : PairField X Y B t (MaskSample X (Fin rates) (Fin coins) → ErrorIndex B Q b → ℂ)
  other : PairField X Y B t (MaskSample X (Fin rates) (Fin coins) → ErrorIndex B Q b → ℂ)
  support : ∀ p H z h j, ∃ i, ∀ ω, 0 < law.cond p ω → other p H z h ω j ≠ 0 →
    i ≠ p.left ∧ i ≠ p.right ∧ ω.2.1 i = true

namespace Comparison
variable (C : Comparison X Y Q B t b r)
  (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)

abbrev Sample := MaskSample X (Fin C.rates) (Fin C.coins)

/-- Sum over retained pairs using the common lower bound r/2 on retention.
The unconditioned mask weights dominate these weights. -/
def cost {I : Type} [Fintype I] (v : PairField X Y B t (C.Sample → I → ℂ)) : ℝ :=
  r/2 * ∑ p, 𝔼 H, 𝔼 z, ∑ h, ∑ ω, C.law.cond p ω * mass (v p H z h ω)

def replacement : PairField X Y B t (C.Sample → Outcomes B b × Q → ℂ) :=
  fun p H z h ω u => D.forced (fun n P => L.recordInput init n P - C.x ω n P)
    p H z (h,u.1) u.2

def last : PairField X Y B t (C.Sample → Outcomes B b × Q → ℂ) :=
  fun p H z h ω => D.corrected (C.x ω) p H z h (C.initial p H z h ω)
    (C.own p H z h ω + C.other p H z h ω)

def endpoint : PairField X Y B t (C.Sample → Outcomes B b × Q → ℂ) :=
  fun p H z h ω => C.last D p H z h ω -
    fun u => D.runSegment (C.initial p H z h ω)
      (update (update H p.left z) p.right z) u.1 u.2

theorem response_cost :
    r/2 * L.responseEnergy D init ≤
      4 * (C.cost (C.replacement L D init) + C.cost (C.endpoint D) +
        b * C.cost C.own + 2*r * (b * C.cost C.other)) := by
  have hp (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t) :=
    L.response_mask D init p H z h (C.law.cond p) (C.law.cond_nonneg p)
      (C.law.cond_sum p) r C.x (C.initial p H z h) (C.own p H z h) (C.other p H z h)
      (C.law.cond_support p _ (C.support p H z h))
  have he : L.responseEnergy D init =
      ∑ p, 𝔼 H, 𝔼 z, ∑ h, mass (fun u : Outcomes B b × Q =>
        L.response D init p H z (h,u.1) u.2) := by
    simp only [responseEnergy, Fintype.sum_prod_type, mass]
  rw [he]
  have hs := sum_le_sum (s := univ) fun p _ => expect_le_expect (s := univ) fun H _ =>
    expect_le_expect (s := univ) fun z _ => sum_le_sum (s := univ) fun h _ => hp p H z h
  apply (mul_le_mul_of_nonneg_left hs (half_pos C.law.pos).le).trans_eq
  unfold cost replacement
  simp only [endpoint, last, sum_add_distrib, expect_add_distrib,
    ← mul_sum, ← mul_expect]
  ring

theorem endpoint_cost :
    C.cost (C.endpoint D) ≤ 2 * (C.cost (C.last D) + C.cost C.initial) := by
  have hp (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t) (ω : C.Sample) :
      C.law.cond p ω * mass (C.endpoint D p H z h ω) ≤
        2 * (C.law.cond p ω * mass (C.last D p H z h ω) +
             C.law.cond p ω * mass (C.initial p H z h ω)) := by
    let v := C.last D p H z h ω
    let w := C.initial p H z h ω
    let G := update (update H p.left z) p.right z
    let u := fun a : Outcomes B b × Q => D.runSegment w G a.1 a.2
    have hu : mass u ≤ mass w := by
      simpa only [mass, u, Fintype.sum_prod_type] using D.diagSegment_mass G w
    have ha : mass (v - u) ≤ 2 * (mass v + mass u) := by
      simp only [mass, Pi.sub_apply, ← sum_add_distrib, mul_sum]
      exact sum_le_sum fun j _ => by
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v j) (u j)) 2,
          sq_nonneg (‖v j‖ - ‖u j‖)]
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha.trans (by gcongr)) (C.law.cond_nonneg p ω)
  have hs := sum_le_sum (s := univ) fun p _ => expect_le_expect (s := univ) fun H _ =>
    expect_le_expect (s := univ) fun z _ => sum_le_sum (s := univ) fun h _ =>
    sum_le_sum (s := univ) fun ω _ => hp p H z h ω
  apply (mul_le_mul_of_nonneg_left hs (half_pos C.law.pos).le).trans_eq
  simp only [cost, sum_add_distrib, expect_add_distrib, ← mul_sum, ← mul_expect]
  ring

def inputCost : ℝ :=
  ∑ ω, C.law.weight ω * D.forcingEnergy (fun n P => L.recordInput init n P - C.x ω n P)

set_option maxHeartbeats 900000 in
theorem replacement_cost :
    C.cost (C.replacement L D init) ≤ 4 * (b:ℝ) * C.inputCost L D init := by
  let f (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t) (ω : C.Sample) :=
    mass (C.replacement L D init p H z h ω)
  calc
    _ ≤ ∑ p, 𝔼 H, 𝔼 z, ∑ h, ∑ ω, C.law.weight ω * f p H z h ω := by
      simp only [cost, mul_sum, mul_expect]
      refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun z _ =>
        sum_le_sum fun h _ => sum_le_sum fun ω _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (C.law.cond_mul_le p ω) (by unfold mass; positivity)
    _ = ∑ ω, C.law.weight ω * (∑ p, 𝔼 H, 𝔼 z, ∑ h, f p H z h ω) := by
      conv_lhs =>
        enter [2,p,2,H,2,z]
        rw [sum_comm]
      conv_lhs =>
        enter [2,p,2,H]
        rw [expect_sum_comm]
      conv_lhs =>
        enter [2,p]
        rw [expect_sum_comm]
      rw [sum_comm]
      simp only [mul_sum, mul_expect]
    _ ≤ _ := by
      rw [inputCost, mul_sum]
      refine sum_le_sum fun ω _ => ?_
      rw [mul_left_comm (4 * (b:ℝ))]
      apply mul_le_mul_of_nonneg_left _ (C.law.weight_nonneg ω)
      unfold f replacement
      simpa only [mass, Fintype.sum_prod_type, forced_sub, Pi.sub_apply] using
        D.forced_stability (L.recordInput init) (C.x ω)

end Comparison
end
end Collision.CubeRoot
