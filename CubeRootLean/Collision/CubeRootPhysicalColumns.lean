module

public import Collision.CubeRootPartnerCircuit
import Mathlib.Tactic

/-! # Physical purifications at a circuit cut

Each column specifies a complete resampling table and a history from
the executed prefix. The extra column for each table carries the missing
probability in its own row. Retaining all table coordinates gives the
same column type for every mask and every visible entry change.
-/

@[expose] public section
namespace Collision.CubeRoot
open Circuit Matrix LocalFit Real
open scoped ComplexOrder BigOperators Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- Add the square root of the unreported probability on an orthogonal
row and column. -/
def failureColumns (A : Matrix I J ℂ) : Matrix (Option I) (Option J) ℂ :=
  Matrix.of fun i j => match i, j with
    | none, none => (↑(√(1 - (gram A).trace.re)) : ℂ)
    | some r, some c => A r c
    | _, _ => 0

theorem gram_failureColumns (A : Matrix I J ℂ) (ht : (gram A).trace.re ≤ 1) :
    gram (failureColumns A) = withFailure (gram A) := by
  have he : (↑(√(1 - (gram A).trace.re)) : ℂ) * ↑(√(1 - (gram A).trace.re)) =
      1 - (gram A).trace := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr ht)]
    have hi := (Complex.nonneg_iff.mp (gram_pos A).trace_nonneg).2
    apply Complex.ext <;> simp [← hi]
  rw [gram]
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_option, conjTranspose_apply, failureColumns,
      withFailure, of_apply, map_zero, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add, add_zero, Complex.star_def, Complex.conj_ofReal, he]
  rfl

variable {N d k t b : ℕ}
    (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
    (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

abbrev PhysicalCol (N k t : ℕ) := Table N × Option (History (Fin k) t)

/-- The unmasked columns before adjoining the failure coordinate. -/
def trajectoryColumns (G : Table N) :
    Matrix (WorkRow d k b) (History (Fin k) t) ℂ :=
  D.trajectoryMatrix (L.run init G) (fun _ => G) (phaseRows D P)

theorem trajectoryColumns_trace (hi : ∑ j, mass (init j) ≤ 1) (G : Table N) :
    (gram (trajectoryColumns L D init P G)).trace.re ≤ 1 :=
  D.signRows_trace (fun u => (P u).encode) (fun u => (P u).sign)
    (fun u => (P u).iso) (fun u => (P u).sector) _ ((L.run_mass_le init G).trans hi) G

theorem trajectoryColumns_gram (hi : ∑ j, mass (init j) ≤ 1) (G : Table N) :
    gram (failureColumns (trajectoryColumns L D init P G)) = message L D init P G :=
  gram_failureColumns _ (trajectoryColumns_trace L D init P hi G)

/-- One block of columns for every resampling table. Each block has the
inverse square root of the table count as its amplitude weight. -/
def physicalColumns (m : Fin N → Bool) (G : Table N) :
    Matrix (Row d k b) (PhysicalCol N k t) ℂ :=
  mixedColumns (fun H => failureColumns (trajectoryColumns L D init P H)) m G

theorem physicalColumns_purifies (hi : ∑ j, mass (init j) ≤ 1) (m : Fin N → Bool) :
    Purifies L D init P m (physicalColumns L D init P m) := by
  intro G
  have he : message L D init P =
      fun H => gram (failureColumns (trajectoryColumns L D init P H)) :=
    funext fun H => (trajectoryColumns_gram L D init P hi H).symm
  rw [he]
  exact (mixed_gram (fun H => failureColumns (trajectoryColumns L D init P H)) m G).symm

variable (m : Fin N → Bool) (G H : Table N)

theorem physicalColumns_some (i : WorkRow d k b) (h : History (Fin k) t) :
    physicalColumns L D init P m G (some i) (H, some h) =
      (√(Fintype.card (Table N) : ℝ))⁻¹ •
        trajectoryColumns L D init P (fun j => if m j then H j else G j) i h := rfl

theorem physicalColumns_failure :
    physicalColumns L D init P m G none (H, none) =
      (√(Fintype.card (Table N) : ℝ))⁻¹ •
        (↑(√(1 - (gram (trajectoryColumns L D init P
          (fun j => if m j then H j else G j))).trace.re)) : ℂ) := rfl

@[simp] theorem physicalColumns_none_some (h : History (Fin k) t) :
    physicalColumns L D init P m G none (H, some h) = 0 := by
  simp [physicalColumns, mixedColumns, failureColumns]

@[simp] theorem physicalColumns_some_none (i : WorkRow d k b) :
    physicalColumns L D init P m G (some i) (H, none) = 0 := by
  simp [physicalColumns, mixedColumns, failureColumns]

end
end Collision.CubeRoot
