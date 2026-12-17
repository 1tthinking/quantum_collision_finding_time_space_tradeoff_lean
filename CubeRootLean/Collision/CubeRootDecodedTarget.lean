module

public import Collision.CubeRootFitMap
public import Collision.CubeRootSampleTargets
import Mathlib.Tactic

/-! # Decoding the record targets

On an unsampled hidden address the selected label is replaced by a
blank. This extracts its centered physical response exactly. The
targets omitted at sampled addresses cost at most their record mass.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix PartialCompression Real Function Circuit LocalFit
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} (F U : Mask N) (L : Block N d k t) (D : Block N d k b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D) (z : DB N)

def marked (V : Matrix (WorkRow d k b) (Col N k t) ℂ) (i y : Fin N) :=
  restrictColumns V (labels k t F i) (some y)

theorem target_detach (y i : Fin N) :
    recordTarget ((ensemble F L D init P z).Y U) y i * detach (sampledString (labels k t F) U) =
      if U i then 0 else marked F (Records.trajectoryBlock L D init P F z) i y := by
  ext r ⟨E,h⟩
  rw [mul_detach]
  cases he : U i <;>
    simp [recordTarget, sampleColumns, ensemble, revealColumns, restrictColumns, extraLabel,
      he, marked]

theorem marked_decode (y i : Fin N) :
    (√(N:ℝ) • marked F (Records.trajectoryBlock L D init P F z) i y) *
      onHistory (Hist k t) ((unrecord F).comp (eraseCell i y)) =
      slice F z (centered L D init P F y i) := by
  cases hi : F i
  · have hz : marked F (Records.trajectoryBlock L D init P F z) i y = 0 := by
      ext r ⟨E,h⟩
      simp [marked, restrictColumns, labels, Records.hiddenLabel, hi]
    rw [hz, smul_zero, Matrix.zero_mul]
    ext r ⟨G,h⟩
    simp [slice, centered, restrictColumns, hi]
  · ext r ⟨G,h⟩
    rw [Matrix.smul_mul, Matrix.smul_apply, mul_history, LinearMap.comp_apply,
      centered_slice F z L D init P G i y hi]
    let v := fun H => slice F z (base L D init P) r (H,h)
    have hm : eraseCell i y (fun E =>
        marked F (Records.trajectoryBlock L D init P F z) i y r (E,h)) =
        eraseCell i y (encode (Records.mask (F,F)).toList v) := by
      funext E
      simp only [eraseCell_apply, marked, restrictColumns, labels, Records.hiddenLabel, of_apply,
        hi, update_self, ite_true, v, trajectory_slice]
    rw [hm, unrecord_erase_encode F i y v G hi]
    have hn : 0 < N := Fin.pos i
    exact smul_inv_smul₀ (by positivity : √(N:ℝ) ≠ 0) _

theorem target_leave (y i : Fin N) :
    (√(N:ℝ) • recordTarget ((ensemble F L D init P z).Y U) y i) * leave F U k t i y =
      if U i then 0 else slice F z (centered L D init P F y i) := by
  rw [leave, ← Matrix.mul_assoc, Matrix.smul_mul, target_detach]
  cases he : U i
  · exact marked_decode F L D init P z y i
  · simp

private theorem marked_mean [NeZero N] (V : Matrix (WorkRow d k b) (Col N k t) ℂ) :
    (𝔼 y, ∑ i, hs (if U i then √(N:ℝ) • marked F V i y else 0)) = dropped V F U := by
  have hn : 0 < N := NeZero.pos _
  rw [expect_sum_comm, dropped]
  refine sum_congr rfl fun i _ => ?_
  cases hi : U i
  · simp [hit,hi,hs,mass]
  · simp only [ite_true, hs_scale, Real.sq_sqrt (Nat.cast_nonneg _),
      Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]
    unfold hs
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [mass, Fintype.sum_prod_type]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    cases hi' : F i <;> cases he : E i <;>
      simp [hit,hi,hi',marked,restrictColumns,labels,Records.hiddenLabel,he,
        apply_ite (‖·‖), ite_pow]

theorem centered_dropped [NeZero N] :
    (𝔼 y, ∑ i, hs (if U i then slice F z (centered L D init P F y i) else 0)) ≤
      dropped (Records.trajectoryBlock L D init P F z) F U := by
  rw [← marked_mean F U]
  refine expect_le_expect fun y _ => sum_le_sum fun i _ => ?_
  split
  · rw [← marked_decode]
    exact (contract_history (Hist k t) ((unrecord F).comp (eraseCell i y))
      (fun x => (unrecord_mass F _).trans (eraseCell_mass i y x))).hs_le _
  · unfold hs mass
    simp

end
end Collision.CubeRoot.Physical
