module

public import Collision.CubeRootTwinBounds
public import Collision.CubeRootTwinCost
public import Collision.CubeRootTwinInput
public import Collision.CubeRootPhysicalRecord
import Mathlib.Tactic

/-! # From early multipliers to actual circuit comparisons

A common right factor for the baseline and one right factor per updated
table suffice. The same early multiplier is applied after either factor,
so the difference in the two runs represents exactly the partner change.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Circuit Matrix Finset
open scoped BigOperators Classical
noncomputable section

variable {N d k t b T : ℕ} {ε H : ℝ}
    {L : Block N d k t} {D : Block N d k b} {init : Fin k → Fin d → ℂ}
    {P : IntervalBasis D} {μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3)}

private theorem mean_pos (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    {f : Draw N → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ drawMean μ f :=
  sum_nonneg fun ω _ => mul_nonneg (μ.weight_nonneg ω)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => hf _)

private theorem two_pos (μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3))
    (f : Draw N → Fin N → Fin N → Message N d k t b) :
    0 ≤ drawMean μ (fun z => ∑ j, ∑ i, hs (f z j i)) :=
  mean_pos μ fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Resolvent.mass_nonneg _

set_option maxHeartbeats 2000000 in
theorem Early.physical (e : Early L D init P μ T H) (hn : 2 ≤ N) (hc : 36 ≤ H) :
    e.Physical := by
  intro X' W hx hw
  change ∀ z, ∃ B : Multiplier N k t, X' z = X L D init P z * B at hx
  change ∀ z j, ∃ B : Multiplier N k t, X' z + W z j = Xnew L D init P z j * B at hw
  choose B₀ hb using hx
  choose F₀ hf using hw
  let B (z : Draw N) (i : Fin N) := B₀ z * e.R z i
  let F (z : Draw N) (j i : Fin N) := F₀ z j * e.R z i
  have hX (z i) : X L D init P z * B z i = X' z * e.R z i := by
    rw [hb z, Matrix.mul_assoc]
  have hd (z j i) : delta L D init P B F z j i = W z j * e.R z i := by
    unfold delta
    rw [hX]
    unfold F
    rw [← Matrix.mul_assoc, ← hf, Matrix.add_mul, add_sub_cancel_left]
  let u := runs L init B F
  let C := u.comparison L D init (twinLaw μ)
  let A := delta L D init P B F
  have h12 : 12 ≤ H := by linarith
  have hb12 := mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg (α := ℝ) b)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · have hh := twin_input_cost μ u L D init
      (fun z i => target L D init P z i - X L D init P z * B z i)
      (by positivity : 0 ≤ 9 * (b : ℝ)) (input_bound L D init P B F μ)
    simp only [hX] at hh
    apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans
    rw [← mul_assoc, ← mul_assoc, show (4:ℝ)*9 = 36 by norm_num]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
      (mean_pos μ fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => Resolvent.mass_nonneg _)
  · have hi := twin_cost μ u L D init C.initial A (by norm_num : (0:ℝ) ≤ 3)
      (fun p G y h ω hl _ => (le_add_of_nonneg_right (Resolvent.mass_nonneg _)).trans
        (endpoint_bound L D init P B F μ p G y h ω hl))
    have he := twin_cost μ u L D init (C.last D) A (by norm_num : (0:ℝ) ≤ 3)
      (fun p G y h ω hl _ => (le_add_of_nonneg_left (Resolvent.mass_nonneg _)).trans
        (endpoint_bound L D init P B F μ p G y h ω hl))
    apply (mul_le_mul_of_nonneg_left (add_le_add he hi) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← add_mul, ← mul_assoc, show (2:ℝ)*(3+3) = 12 by norm_num]
    apply (mul_le_mul_of_nonneg_right h12 (two_pos μ A)).trans
    simp only [A, hd, le_refl]
  · let Y := fun (z : Draw N) j i => Projectors.Q (sectorAt D P z.1) readAddr i (A z j i)
    have hh := twin_cost μ u L D init C.own Y (by positivity : 0 ≤ 12 * (b:ℝ))
      (own_bound L D init P B F μ hn)
    apply (hh.trans (mul_le_mul_of_nonneg_right hb12 (two_pos μ Y))).trans
    simp only [Y, A, hd, le_refl]
  · let Y := fun (z : Draw N) j i => Projectors.P (sectorAt D P z.1) readAddr (wrong D P z) i (A z j i)
    have hh := twin_cost μ u L D init C.other Y (by positivity : 0 ≤ 12 * (b:ℝ))
      (other_bound L D init P B F μ hn)
    apply (hh.trans (mul_le_mul_of_nonneg_right hb12 (two_pos μ Y))).trans
    simp only [Y, A, hd, le_refl]

theorem Early.records_physical (e : Early L D init P μ T H) (hn : 2 ≤ N)
    (hc : 36 ≤ H) (hi : ∑ j, mass (init j) ≤ 1) :
    ∃ r : RecordData L D init P μ T H, r.Physical :=
  e.toRecord hi (e.physical hn hc)

end
end Collision.CubeRoot.Physical
