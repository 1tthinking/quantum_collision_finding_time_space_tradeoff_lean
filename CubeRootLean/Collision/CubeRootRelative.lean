module

public import Collision.CubeRootSylvester
public import Collision.CubeRootEntropy
public import Collision.CubeRootScalarIntegral
import Mathlib.Tactic

/-! # Resolvent integral for matrix relative entropy

In the eigenbases of Q and P the resolvent is an entrywise scalar
kernel. A zero eigenvalue of Q carries no weight when P is supported
on Q. This gives an absolutely integrable representation without
regularizing the matrices.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]
  {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef)

def supported : Prop :=
  ∀ i j, eigen hq i = 0 → eigen hp j = 0 ∨ overlap hq hp i j = 0

/-- D(P || Q) including the linear correction for unequal trace. -/
def relative : ℝ :=
  (∑ j, ∑ i, ‖overlap hq hp i j‖^2 *
    (eigen hp j * (log (eigen hp j) - log (eigen hq i)))) + Q.trace.re - P.trace.re

def integrand (s : ℝ) : ℝ := ((fit hq hp s * P).trace.re - P.trace.re/(1+s)) / s

theorem overlap_sum (j : I) : ∑ i, ‖overlap hq hp i j‖^2 = 1 :=
  cols_sum (star (basis hq) * basis hp) j

theorem trace_fit (s : ℝ) :
    (fit hq hp s * P).trace.re = ∑ j, ∑ i, ‖overlap hq hp i j‖^2 *
      ((eigen hp j)^2/(s * eigen hq i + eigen hp j)) := by
  let U := (basis hq).val
  let V := (basis hp).val
  let D := diagonal (fun i => (eigen hp i : ℂ))
  have hu : U * star U = 1 := Unitary.coe_mul_star_self _
  have hv : V * star V = 1 := Unitary.coe_mul_star_self _
  have ht : (fit hq hp s * P).trace =
      ((overlap hq hp)ᴴ * (kernel hq hp s * D) * D).trace := by
    have ha : (overlap hq hp)ᴴ = star V * U := by
      unfold overlap U V
      rw [conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose, star_star]
    have he : kernel hq hp s * D = star U * fit hq hp s * V :=
      (fit_in_basis hq hp s).symm
    have hb : V * D = P * V := (eigen_right hp).symm
    rw [ha, he, Matrix.mul_assoc _ _ D, Matrix.mul_assoc _ V D, hb, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (star V) U (star U), hu,
      Matrix.mul_one, Matrix.mul_assoc (star V), Matrix.mul_assoc (star V),
      Matrix.trace_mul_comm (star V)]
    simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
  rw [ht, Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Matrix.mul_diagonal]
  let z := overlap hq hp i j
  let y := eigen hp j
  let x := s * eigen hq i + y
  have hh : star z * (z / (x:ℂ) * (y:ℂ)) * y =
      (↑(‖z‖^2 * (y^2/x)) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def, Complex.ofReal_pow]
    ring
  exact (congrArg Complex.re hh).trans (Complex.ofReal_re _)

theorem trace_eigen : P.trace.re = ∑ j, eigen hp j := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, eigen]

def term (i j : I) (s : ℝ) := ‖overlap hq hp i j‖^2 *
  (((eigen hp j)^2/(s * eigen hq i + eigen hp j) - eigen hp j/(1+s))/s)

theorem integrand_sum (s : ℝ) : integrand hq hp s = ∑ j, ∑ i, term hq hp i j s := by
  rw [integrand, trace_fit, trace_eigen hp, sum_div, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [term, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib, ← sum_mul, overlap_sum,
    one_mul]

theorem term_integral (hs : supported hq hp) (i j : I) :
    IntegrableOn (term hq hp i j) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi 0, term hq hp i j s) =
      ‖overlap hq hp i j‖^2 * (eigen hp j * (log (eigen hp j) - log (eigen hq i))) := by
  rcases (hp.eigenvalues_nonneg j).eq_or_lt with hj | hj
  · have hz : eigen hp j = 0 := hj.symm
    have ht : term hq hp i j = fun _ => 0 := by funext t; simp [term,hz]
    simp [ht, hz, IntegrableOn]
  rcases (hq.eigenvalues_nonneg i).eq_or_lt with hi | hi
  · have hz := (hs i j hi.symm).resolve_left hj.ne'
    have ht : term hq hp i j = fun _ => 0 := by funext t; simp [term,hz]
    simp [ht, hz, IntegrableOn]
  refine ⟨(scalar_integrable hj hi).const_mul _, ?_⟩
  unfold term
  rw [integral_const_mul, scalar_integral hj hi]

theorem integrand_integrable (hs : supported hq hp) :
    IntegrableOn (integrand hq hp) (Set.Ioi 0) := by
  rw [funext (integrand_sum hq hp)]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    (term_integral hq hp hs i j).1

theorem relative_integral (hs : supported hq hp) :
    relative hq hp = (∫ s in Set.Ioi 0, integrand hq hp s) + Q.trace.re - P.trace.re := by
  rw [relative, funext (integrand_sum hq hp)]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ =>
    (term_integral hq hp hs i j).1)]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => (term_integral hq hp hs i j).1)]
  exact sum_congr rfl fun i _ => (term_integral hq hp hs i j).2.symm

end
end Collision.CubeRoot.LocalFit
