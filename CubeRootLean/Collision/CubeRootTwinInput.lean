module

public import Collision.CubeRootTwinRuns
public import Collision.CubeRootTapeInput
import Mathlib.Tactic

/-! # Input and endpoint costs for the two physical runs

The prequery error at a hidden old address is the difference between a
centered run and the first combination of runs. At a visible address it
vanishes. Both endpoints are read from the same difference column.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Circuit Finset Function
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} {r : ℝ}
    (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (B : Draw N → Fin N → Multiplier N k t)
    (F : Draw N → Fin N → Fin N → Multiplier N k t)
    (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) r)

private theorem slotCost_zero : D.slotCost (fun _ _ _ => 0) = 0 := by
  induction D with
  | start => rfl
  | step _ _ _ ih => simp [slotCost, ih, mass]

/-- Bound the full forcing energy for one mask and auxiliary table. -/
theorem input_bound (ω : TwinSample N) :
    let C := (runs L init B F).comparison L D init (twinLaw μ)
    C.inputSample L D init ω ≤
      𝔼 G, 𝔼 y, ∑ i, ∑ h, 9 * (b : ℝ) *
        mass (col (target L D init P (draw ω G y) i -
          X L D init P (draw ω G y) * B (draw ω G y) i) (twinRight ω G) h) := by
  change D.forcingEnergy (fun n D' => L.recordInput init n D' -
    (runs L init B F).input L init ω n D') ≤ _
  rw [forcingEnergy_slots]
  refine expect_le_expect fun G _ => expect_le_expect fun y _ =>
    sum_le_sum fun i _ => sum_le_sum fun h _ => ?_
  change D.slotCost (fun n D' o => L.recordInput init n D' G y i (h,o) -
    (runs L init B F).input L init ω n D' G y i (h,o)) ≤ _
  by_cases hi : ω.2.1 i = true
  · have h₁ := before_read L D init P B F ω G y h i hi
    dsimp only at h₁
    rw [col_sub, target_read L D init P ω G y h i hi, ← h₁]
    simp only [RunFamily.input, hi, ite_true, record_cut]
    let u := (runs L init B F).before ω G y i h
    exact slotCost_phaseRows_sub D P (labelInput L init G h i y) (labelTable G i y)
      u.v (u.oracle ω.2.1 (update G i y))
  · simp only [RunFamily.input, ite_eq_right hi, sub_self, slotCost_zero]
    exact mul_nonneg (by positivity : 0 ≤ 9 * (b : ℝ)) (Resolvent.mass_nonneg _)

private theorem mass_outcomes (f : Outcomes (Fin k) b → Fin d → ℂ) :
    mass (fun o : Outcomes (Fin k) b × Fin d => f o.1 o.2) = ∑ o, mass (f o) := by
  rw [mass, Fintype.sum_prod_type]
  rfl

/-- For a hidden first address, the difference column controls the
initial and final costs together. -/
theorem endpoint_bound (p : AddressPair (Fin N)) (G : Table N) (y : Fin N) (h : Hist k t)
    (ω : TwinSample N) (hi : ω.2.1 p.left = true) :
    let C := (runs L init B F).comparison L D init (twinLaw μ)
    mass (C.initial p G y h ω) + mass (C.last D p G y h ω) ≤
      3 * mass (col (delta L D init P B F (draw ω G y) p.right p.left) (twinRight ω G) h) := by
  have hd := diff_read L D init P B F ω G y h p hi
  have hl := (runs L init B F).last L D init (twinLaw μ) p G y h ω hi
  dsimp only at hd hl ⊢
  rw [hl, ← hd]
  let u := (runs L init B F).after ω G y p h
  let v := (runs L init B F).before ω G y p.left h
  let H := update G p.left y
  let H' := update H p.right y
  rw [mass_outcomes (fun o => u.atCut ω.2.1 H' D o - v.atCut ω.2.1 H D o)]
  exact endpoint_phaseRows_sub D P u.v (u.oracle ω.2.1 H') v.v (v.oracle ω.2.1 H)

end
end Collision.CubeRoot.Physical
