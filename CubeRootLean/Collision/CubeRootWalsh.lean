module

public import Collision.Query
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Walsh basis for the answer register

Each step applies one normalized Hadamard transform to the high bit.
The sign of translation by XOR is the parity of the bits set in both
the frequency and the translated word.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset
open scoped BigOperators
noncomputable section

scoped instance bitVecFintype (w : ℕ) : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2^w)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

variable {w : ℕ}

/-- A true bit denotes a minus sign in the Walsh basis. -/
def walshSign : {w : ℕ} → BitVec w → BitVec w → Bool
  | 0, _, _ => false
  | w+1, ν, x => (ν.msb && x.msb) ^^ walshSign (ν.setWidth w) (x.setWidth w)

namespace Walsh

def halfWord (a : Bool) :
    (BitVec (w+1) → ℂ) →ₗ[ℂ] (BitVec w → ℂ) where
  toFun v j := v (BitVec.cons a j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hadamard (a : Bool) (s t : ℂ) : ℂ :=
  (if a then s - t else s + t) / (↑(√2) : ℂ)

def step (F : (BitVec w → ℂ) →ₗ[ℂ] (BitVec w → ℂ)) :
    (BitVec (w+1) → ℂ) →ₗ[ℂ] (BitVec (w+1) → ℂ) where
  toFun v ν := hadamard ν.msb (F (halfWord false v) (ν.setWidth w))
    (F (halfWord true v) (ν.setWidth w))
  map_add' v z := by
    funext ν
    simp only [map_add, Pi.add_apply, hadamard]
    split <;> ring
  map_smul' c v := by
    funext ν
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, hadamard]
    split <;> ring

end Walsh
open Walsh

/-- Normalized Walsh–Hadamard transform on `w` bits. -/
def walsh : (w : ℕ) → (BitVec w → ℂ) →ₗ[ℂ] (BitVec w → ℂ)
  | 0 => LinearMap.id
  | w+1 => step (walsh w)

private theorem walsh_cons (v : BitVec (w+1) → ℂ) (a : Bool) (ν : BitVec w) :
    walsh (w+1) v (BitVec.cons a ν) =
      hadamard a (walsh w (halfWord false v) ν) (walsh w (halfWord true v) ν) := by
  simp only [walsh, step, LinearMap.coe_mk, AddHom.coe_mk, BitVec.msb_cons,
    BitVec.setWidth_cons]

private theorem shift_half (v : BitVec (w+1) → ℂ) (x : BitVec w) (a b : Bool) :
    halfWord a (fun j => v (j ^^^ BitVec.cons b x)) =
      fun j => halfWord (a ^^ b) v (j ^^^ x) := by
  funext j
  change v (BitVec.cons a j ^^^ BitVec.cons b x) = v (BitVec.cons (a ^^ b) (j ^^^ x))
  rw [BitVec.cons_xor_cons]

/-- Shifting the input by XOR multiplies each frequency by its character. -/
theorem walsh_shift (v : BitVec w → ℂ) (x ν : BitVec w) :
    walsh w (fun j => v (j ^^^ x)) ν =
      (if walshSign ν x then -1 else 1 : ℂ) * walsh w v ν := by
  induction w with
  | zero =>
    change v (ν ^^^ x) = (1:ℂ) * v ν
    rw [one_mul, Subsingleton.elim (ν ^^^ x) ν]
  | succ w ih =>
    revert x ν
    rw [BitVec.forall_cons_iff]
    intro b x
    rw [BitVec.forall_cons_iff]
    intro a ν
    simp only [walsh_cons, walshSign, BitVec.msb_cons, BitVec.setWidth_cons, shift_half, ih]
    cases a <;> cases b <;> cases h : walshSign ν x <;> simp [hadamard] <;> ring

private theorem mass_halves (v : BitVec (w+1) → ℂ) :
    mass v = mass (halfWord false v) + mass (halfWord true v) := by
  let e : Bool × BitVec w ≃ BitVec (w+1) :=
    ⟨fun p => BitVec.cons p.1 p.2, fun x => (x.msb, x.setWidth w),
      by rintro ⟨b,z⟩; simp, fun x => BitVec.cons_msb_setWidth x⟩
  unfold mass
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

private theorem hadamard_mass (s t : ℂ) :
    ‖hadamard false s t‖^2 + ‖hadamard true s t‖^2 = ‖s‖^2 + ‖t‖^2 := by
  simp only [hadamard, Bool.false_eq_true, ite_false, ite_true, norm_div, div_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [parallelogram_law_with_norm ℂ s t]

/-- The Walsh basis preserves the squared mass, including width zero. -/
theorem walsh_mass (v : BitVec w → ℂ) : mass (walsh w v) = mass v := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [mass_halves, mass_halves v, ← ih (halfWord false v), ← ih (halfWord true v)]
    simp only [mass, ← sum_add_distrib]
    refine sum_congr rfl fun ν _ => ?_
    change ‖walsh (w+1) v (BitVec.cons false ν)‖^2 +
      ‖walsh (w+1) v (BitVec.cons true ν)‖^2 = _
    rw [walsh_cons, walsh_cons, hadamard_mass]

private theorem walsh_half (v : BitVec (w+1) → ℂ) (a : Bool) :
    halfWord a (walsh (w+1) v) =
      (↑(√2) : ℂ)⁻¹ • (if a then walsh w (halfWord false v) - walsh w (halfWord true v)
        else walsh w (halfWord false v) + walsh w (halfWord true v)) := by
  funext ν
  change walsh (w+1) v (BitVec.cons a ν) = _
  rw [walsh_cons]
  cases a <;> simp [hadamard, div_eq_inv_mul]

/-- Applying the same basis change again recovers the original amplitudes. -/
theorem walsh_involutive (w : ℕ) : Function.Involutive (walsh w) := by
  induction w with
  | zero => exact fun _ => rfl
  | succ w ih =>
    intro v
    funext ν
    revert ν
    rw [BitVec.forall_cons_iff]
    intro a ν
    have hs : (↑(√2) : ℂ)^2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have hpos : (↑(√2) : ℂ) ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    rw [walsh_cons, walsh_half, walsh_half]
    simp only [Bool.false_eq_true, ite_true, ite_false, map_smul, map_add, map_sub, ih _,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
    cases a <;> simp [hadamard, halfWord] <;> field_simp <;> rw [hs] <;> ring

end
end Collision.CubeRoot
