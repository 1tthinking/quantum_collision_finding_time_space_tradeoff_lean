module

public import Collision.CubeRootRecords
import Mathlib.Tactic

/-! # Averaging the physical comparison costs

The lower bound on retention lets us replace the conditional mask
distribution by the original one with an explicit test on the pair.
Within a mask sample the comparison can use a mixture of record samples.
Only its record marginal enters the final four cost estimates.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix Circuit
open scoped BigOperators Classical
noncomputable section

namespace Comparison

variable {X Y Q B I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Q]
  [Fintype B] [Fintype I] {r : ℝ} {t b : ℕ} (C : Comparison X Y Q B t b r)
  (v : PairField X Y B t (C.Sample → I → ℂ))

/-- Cost of a field at a single mask sample, restricted to retained pairs. -/
def sampleCost (ω : C.Sample) : ℝ :=
  ∑ p, 𝔼 H, 𝔼 z, ∑ h, if ω.2.1 p.left = true ∧ ω.2.1 p.right = false then
    mass (v p H z h ω) else 0

def inputSample (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (ω : C.Sample) : ℝ :=
  D.forcingEnergy (fun n P => L.recordInput init n P - C.x ω n P)

set_option maxHeartbeats 900000 in
theorem cost_le_sampleCost :
    C.cost v ≤ ∑ ω, C.law.weight ω * C.sampleCost v ω := by
  let f (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t) (ω : C.Sample) :=
    if ω.2.1 p.left = true ∧ ω.2.1 p.right = false then mass (v p H z h ω) else 0
  calc
    _ ≤ ∑ p, 𝔼 H, 𝔼 z, ∑ h, ∑ ω, C.law.weight ω * f p H z h ω := by
      simp only [cost, mul_sum, mul_expect]
      refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun z _ =>
        sum_le_sum fun h _ => sum_le_sum fun ω _ => ?_
      rw [← mul_assoc]
      by_cases hp : ω.2.1 p.left = true ∧ ω.2.1 p.right = false
      · rw [show f p H z h ω = mass (v p H z h ω) from ite_eq_left hp]
        exact mul_le_mul_of_nonneg_right (C.law.cond_mul_le p ω) (by unfold mass; positivity)
      · simp [MaskLaw.cond, hp, f]
    _ = _ := by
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
      simp only [sampleCost, f, mul_sum, mul_expect]

/-- The aggregate cost is bounded by the unconditional retained sum. -/
theorem cost_le_retained : C.cost v ≤ ∑ ω, C.law.weight ω *
    (∑ p, 𝔼 H, 𝔼 z, ∑ h, if ω.2.1 p.left = true ∧ ω.2.1 p.right = false then
      mass (v p H z h ω) else 0) :=
  C.cost_le_sampleCost v

omit [Fintype Y] in
/-- Average a sample-wise comparison through a prescribed record marginal.
No pointwise bound is needed on a zero-weight sample. -/
theorem sample_bound {J : Type} [Fintype J] {c : C.Sample → J → ℝ} {w : J → ℝ}
    (hm : ∀ f : J → ℝ, ∑ ω, C.law.weight ω * (∑ i, c ω i * f i) = ∑ i, w i * f i)
    {a d : ℝ} (f : C.Sample → ℝ) (g : J → ℝ)
    (h : ∀ ω, 0 < C.law.weight ω → a * f ω ≤ d * ∑ i, c ω i * g i) :
    a * (∑ ω, C.law.weight ω * f ω) ≤ d * ∑ i, w i * g i := by
  rw [← hm g, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm a, mul_left_comm d]
  rcases (C.law.weight_nonneg ω).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h ω hp) hp.le

end Comparison

namespace RecordData

variable {N d k t b T : ℕ} {ε H : ℝ}
    {L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t}
    {D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b}
    {init : Fin k → Fin d → ℂ} {P : IntervalBasis D}
    {μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3)}
    (r : RecordData L D init P μ T H)
    (X' : Fin r.n → Matrix (Row d k b) (Fin r.j) ℂ)
    (W : Fin r.n → Fin N → Matrix (Row d k b) (Fin r.j) ℂ)
    (C : Comparison (Fin N) (Fin N) (Fin d) (Fin k) t b (ε^3))
    (c : C.Sample → Fin r.n → ℝ)

/-- The four physical comparisons before averaging over the mask law.
The weights `c ω` may include the conditional table and label averages. -/
structure SampleBounds : Prop where
  marginal : ∀ f : Fin r.n → ℝ, ∑ ω, C.law.weight ω * (∑ a, c ω a * f a) =
    ∑ a, r.w a * f a
  input : ∀ ω, 0 < C.law.weight ω → 4 * C.inputSample L D init ω ≤
    H * b * ∑ a, c ω a * (∑ i, hs (r.Y a i - X' a * r.R a i))
  endpoints : ∀ ω, 0 < C.law.weight ω →
    2 * (C.sampleCost (C.last D) ω + C.sampleCost C.initial ω) ≤
      H * ∑ a, c ω a * (∑ j, ∑ i, hs (W a j * r.R a i))
  own : ∀ ω, 0 < C.law.weight ω → C.sampleCost C.own ω ≤
    H * b * ∑ a, c ω a * (∑ j, ∑ i,
      hs (Projectors.Q (sectorAt D P (r.z a).1) readAddr i (W a j * r.R a i)))
  other : ∀ ω, 0 < C.law.weight ω → C.sampleCost C.other ω ≤
    H * b * ∑ a, c ω a * (∑ j, ∑ i,
      hs (Projectors.P (sectorAt D P (r.z a).1) readAddr (r.wrong a) i (W a j * r.R a i)))

variable {r X' W C c}

theorem SampleBounds.input_cost (h : r.SampleBounds X' W C c) :
    4 * C.inputCost L D init ≤
      H * b * ∑ a, r.w a * (∑ i, hs (r.Y a i - X' a * r.R a i)) :=
  C.sample_bound h.marginal (C.inputSample L D init) _ h.input

theorem SampleBounds.endpoint_cost (h : r.SampleBounds X' W C c) :
    2 * (C.cost (C.last D) + C.cost C.initial) ≤
      H * ∑ a, r.w a * (∑ j, ∑ i, hs (W a j * r.R a i)) := by
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (C.cost_le_sampleCost (C.last D)) (C.cost_le_sampleCost C.initial))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [← Finset.sum_add_distrib, ← mul_add]
  exact C.sample_bound h.marginal
    (fun ω => C.sampleCost (C.last D) ω + C.sampleCost C.initial ω) _ h.endpoints

theorem SampleBounds.own_cost (h : r.SampleBounds X' W C c) :
    C.cost C.own ≤ H * b * ∑ a, r.w a * (∑ j, ∑ i,
      hs (Projectors.Q (sectorAt D P (r.z a).1) readAddr i (W a j * r.R a i))) := by
  apply (C.cost_le_sampleCost C.own).trans
  rw [← one_mul (∑ ω, _)]
  exact C.sample_bound h.marginal _ _ (fun ω hp => by rw [one_mul]; exact h.own ω hp)

theorem SampleBounds.other_cost (h : r.SampleBounds X' W C c) :
    C.cost C.other ≤ H * b * ∑ a, r.w a * (∑ j, ∑ i,
      hs (Projectors.P (sectorAt D P (r.z a).1) readAddr (r.wrong a) i (W a j * r.R a i))) := by
  apply (C.cost_le_sampleCost C.other).trans
  rw [← one_mul (∑ ω, _)]
  exact C.sample_bound h.marginal _ _ (fun ω hp => by rw [one_mul]; exact h.other ω hp)

theorem physical_of_samples (r : RecordData L D init P μ T H)
    (h : ∀ (X' : Fin r.n → Matrix (Row d k b) (Fin r.j) ℂ)
      (W : Fin r.n → Fin N → Matrix (Row d k b) (Fin r.j) ℂ),
      (∀ a, ∃ B, X' a = r.U a (r.z a).2.1 * B) →
      (∀ a i, ∃ B, X' a + W a i = changed (r.z a) (r.U a) i * B) →
      ∃ (C : Comparison (Fin N) (Fin N) (Fin d) (Fin k) t b (ε^3))
        (c : C.Sample → Fin r.n → ℝ), r.SampleBounds X' W C c) : r.Physical := by
  intro X' W hx hw
  obtain ⟨C,c,hc⟩ := h X' W hx hw
  exact ⟨C,hc.input_cost,hc.endpoint_cost,hc.own_cost,hc.other_cost⟩

end RecordData
end
end Collision.CubeRoot
