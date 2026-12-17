module

public import Collision.CubeRootEncodedRows
public import Collision.CubeRootCellDecode
public import Collision.CubeRootPoolRefit
import Mathlib.Tactic

/-! # Actual multipliers on the physical histories

First record the hidden entries and copy the sampled string. Apply the
fit in its own sample block, select the matching string, replace the
predicted entry by a blank, and undo the recording transformation.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix PartialCompression Real Function Circuit LocalFit
open scoped BigOperators Classical
noncomputable section

abbrev Expanded (N k t : ℕ) := Col N k t × DB N
variable {N d k t b : ℕ} {I : Type} (F U : Mask N)

abbrev labels (k t : ℕ) (F : Mask N) := Records.hiddenLabel (Y := Fin N) (B := Fin k) (t := t) F

def enter (k t : ℕ) : Matrix (Index N k t) (Expanded N k t) ℂ :=
  onHistory (Hist k t) (recordCells F) * attach (sampledString (labels k t F) U)

def leave (k t : ℕ) (i y : Fin N) : Matrix (Expanded N k t) (Index N k t) ℂ :=
  detach (sampledString (labels k t F) U) *
    onHistory (Hist k t) ((unrecord F).comp (eraseCell i y))

theorem enter_contract (k t : ℕ) : Contract (enter F U k t) :=
  (contract_history _ _ fun x => (recordCells_mass F x).le).mul (contract_attach _)

theorem leave_contract (k t : ℕ) (i y : Fin N) : Contract (leave F U k t i y) :=
  (contract_detach _).mul (contract_history _ _
    fun x => (unrecord_mass F (eraseCell i y x)).trans (eraseCell_mass i y x))

theorem leave_apply (W : Matrix I (Expanded N k t) ℂ)
    (i y : Fin N) (r : I) (G : Table N) (h : Hist k t) :
    (W * leave F U k t i y) r (G,h) =
    unrecord F (eraseCell i y (fun E =>
      W r ((E,h),sampledString (labels k t F) U (E,h)))) G := by
  rw [leave, ← Matrix.mul_assoc, mul_history, LinearMap.comp_apply]
  simp only [mul_detach]

variable (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (z : DB N) (c m : ℝ)

abbrev ensemble :=
  revealColumns (Records.trajectoryBlock L D init P F z) (labels k t F)

def fitted (y i : Fin N) : PlainMultiplier N k t :=
  let R := ensemble F L D init P z
  enter F U k t * scaledRecordMap (R.X U) (R.Y U) (R.prob U) c m y i * leave F U k t i y

theorem fitted_caps [NeZero N] (hc : 0 ≤ c) (hm : 0 ≤ m) (y : Fin N) :
    SingleCap (fitted F U L D init P z c m y) (3*c) ∧
    RightCap (fitted F U L D init P z c m y) (3*c*m) := by
  let R := ensemble F L D init P z
  have hh := (record_fit_scaled (R.X U) (R.Y U) (R.prob U) hc hm
    (R.total U) (R.prob_nonneg U) (R.prob_trace U)).1 y
  exact caps_comp (by positivity) hm _ _ _ (enter_contract F U k t)
    (fun i => leave_contract F U k t i y) hh

theorem slice_enter :
    slice F z (base L D init P) * enter F U k t =
      sampleColumns ((ensemble F L D init P z).X U) := by
  rw [enter, ← Matrix.mul_assoc, mul_attach]
  have he : slice F z (base L D init P) * onHistory (Hist k t) (recordCells F) =
      Records.trajectoryBlock L D init P F z := by
    ext r ⟨E,h⟩
    rw [mul_history, recordCells_apply]
    exact trajectory_slice F z L D init P r E h
  rw [he]
  ext r ⟨a,w⟩
  simp only [sampleColumns, ensemble, revealColumns, restrictColumns, of_apply]

theorem fitted_eq (y i : Fin N) :
    let R := ensemble F L D init P z
    slice F z (base L D init P) * fitted F U L D init P z c m y i =
      (sampleColumns (R.X U) * scaledRecordMap (R.X U) (R.Y U) (R.prob U) c m y i) *
        leave F U k t i y := by
  dsimp only [fitted]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, slice_enter]

theorem fitted_full (y i : Fin N) :
    slice F z (base L D init P) * fitted F U L D init P z c m y i =
      √(N:ℝ) • (fullFit (Records.trajectoryBlock L D init P F z) (labels k t F) c m U i y *
        leave F U k t i y) := by
  rw [fitted_eq, scaledRecordMap, Matrix.mul_smul, recordMap, sampleColumns_mul,
    Matrix.smul_mul, Fintype.card_fin]
  rfl

end
end Collision.CubeRoot.Physical
