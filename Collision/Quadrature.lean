module

public import Collision.PhaseMask
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Exact finite quadrature for the phase mask. Only the first `b` moments can
appear in a `b`-query block. Carathéodory's theorem lets us use a finite probability
space for all subsequent phase averages and random hidden sets. -/

@[expose] public section
namespace Collision.PhaseMask
open MeasureTheory Metric Set Complex Real Finset
open scoped BigOperators
noncomputable section

private theorem compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Set E) (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  have := isCompact_iff_compactSpace.mp hs
  let bary (k : ℕ) (p : (Convexity.StdSimplex ℝ (Fin k)) × (Fin k → s)) : E := ∑ i, p.1.weights i • (p.2 i).val
  have hcont (k : ℕ) : Continuous (bary k)  := by
    refine continuous_finsetSum _ fun i _ => ?_
    apply Continuous.smul
    · exact (Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst
    · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  let n := Module.finrank ℝ E + 2
  have he : convexHull ℝ s = ⋃ k : Fin n, Set.range (bary k) := by
    ext x
    constructor
    · intro hx
      obtain ⟨I, hI, z, w, hz, hind, hw, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin I).symm
      let k : Fin n := ⟨Fintype.card I, by have := hind.card_le_finrank_succ; have := (vectorSpan ℝ (Set.range z)).finrank_le; dsimp [n]; omega⟩
      let weights : Convexity.StdSimplex ℝ (Fin k.val) := {
        weights := Finsupp.equivFunOnFinite.symm (fun i => w (e i))
        nonneg i := by simpa using (hw (e i)).le
        total := by simpa [Finsupp.sum_fintype] using (e.sum_comp w).trans hsum }
      apply Set.mem_iUnion.mpr
      refine ⟨k, ⟨(weights, fun i => ⟨z (e i), hz ⟨_, rfl⟩⟩), ?_⟩⟩
      simpa [bary, weights] using (e.sum_comp (fun i => w i • z i)).trans hcomb
    · intro hx
      obtain ⟨k, ⟨⟨w,z⟩,rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype (fun i => w.weights i) (fun i => (z i).val) w.weights_nonneg w.total_of_fintype
        (fun i => (z i).property) rfl
  rw [he]
  exact isCompact_iUnion fun k => isCompact_range (hcont k.val)

private theorem quadrature {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℂ → E) (hf : ContinuousOn f (sphere 0 1)) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (z : I → ℂ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, ‖z i‖ = 1) ∧ ∑ i, w i • f (z i) = circleAverage f 0 1 := by
  classical
  let s := f '' sphere 0 1
  have hs : IsCompact s := (isCompact_sphere (0:ℂ) 1).image_of_continuousOn hf
  have hm : circleAverage f 0 1 ∈ convexHull ℝ s := by
    rw [circleAverage_eq_intervalAverage]
    rw [uIoc_of_le (by positivity)]
    apply (convex_convexHull ℝ s).set_average_mem (compact_hull s hs).isClosed
    · simp [Real.volume_Ioc]; positivity
    · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    · filter_upwards with θ
      exact subset_convexHull ℝ _ ⟨_, circleMap_mem_sphere (0:ℂ) (by norm_num : 0 ≤ (1:ℝ)) θ, rfl⟩
    · exact (hf.circleIntegrable zero_le_one).1
  obtain ⟨I,hI,w,v,hw,hsum,hv,he⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose z hz hzf using hv
  exact ⟨I,hI,w,z,hw,hsum,(fun i => by simpa [mem_sphere] using hz i), by simpa only [hzf] using he⟩

/-- A finite phase law with a distinguished erasure outcome and unit-norm
visible phases. Add the mass `δ` at zero to the displayed visible weights. -/
structure FiniteLaw (b : ℕ) (δ c : ℝ) where
  size : ℕ
  phase : Fin size → ℂ
  weight : Fin size → ℝ
  unit_norm : ∀ i, ‖phase i‖ = 1
  nonneg : ∀ i, 0 ≤ weight i
  total : δ + ∑ i, weight i = 1
  moments : ∀ m ≤ b, (δ:ℂ) * 0^m + ∑ i, (weight i : ℂ)*(phase i)^m = (c:ℂ)^m

/-- The Poisson phase law of Lemma 5.4 has a finite realization for every bounded block length. -/
theorem finite_law (b : ℕ) {c δ : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (hδ : 0 ≤ δ)
    (hscale : δ*(1+c) ≤ 1-c) : Nonempty (FiniteLaw b δ c) := by
  let v (z : ℂ) (m : Fin (b+1)) := (poissonKernel 0 (c:ℂ) z - δ) • (z^m.val)
  have hf : ContinuousOn v (sphere 0 1) := by
    apply continuousOn_pi.mpr
    intro m
    exact ((kernel_continuous hc hc1).sub continuousOn_const).smul (continuousOn_id.pow _)
  obtain ⟨I,hI,w,z,hw,hsum,hz,hv⟩ := quadrature v hf
  let e := (Fintype.equivFin I).symm
  let p (i : I) := w i * (poissonKernel 0 (c:ℂ) (z i) - δ)
  have hp (i : I) : 0 ≤ p i := mul_nonneg (hw i) (density_nonneg hc hc1 hδ hscale (hz i))
  have hci : CircleIntegrable v 0 1 := hf.circleIntegrable zero_le_one
  have eqm (m : Fin (b+1)) : (δ:ℂ)*0^m.val + ∑ i, (p i:ℂ)*(z i)^m.val = (c:ℂ)^m.val := by
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (b+1) => ℂ) m
    have h := congrArg (fun f => f m) hv
    have hl := L.circleAverage_comp_comm hci
    have target := moment hc hc1 δ m.val
    unfold average at target
    change _ + circleAverage (fun z => v z m) 0 1 = _ at target
    change circleAverage (fun z => v z m) 0 1 = circleAverage v 0 1 m at hl
    rw [hl, ← h] at target
    simpa [p, v, Finset.sum_apply, Complex.real_smul, mul_assoc] using target
  have htot := eqm (0 : Fin (b+1))
  have hsum' : δ + ∑ i, p i = 1 := by exact_mod_cast (by simpa using htot : (δ:ℂ) + ∑ i, (p i:ℂ) = 1)
  refine ⟨⟨Fintype.card I, z ∘ e, p ∘ e, fun i => hz _, fun i => hp _, ?_, ?_⟩⟩
  · simpa [Function.comp_def, e.sum_comp] using hsum'
  · intro m hm
    simpa only [Function.comp_apply, (e.sum_comp (fun i => (p i:ℂ)*(z i)^m))] using (eqm ⟨m,by omega⟩)

end
end Collision.PhaseMask
