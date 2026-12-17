module

public import Collision.CubeRootRelative
public import Collision.CubeRootMultiplier
public import Collision.CubeRootHellinger
import Mathlib.Tactic

/-! # A quantitative form of the resolvent variational principle

Completing the square in the optimization for relative entropy gives
two error terms. The first measures the error of the produced matrix
on the columns of Y. The second is its counterpart on the columns of X.
-/

@[expose] public section
namespace Collision.CubeRoot.LocalFit
open Finset Matrix Real MeasureTheory
open scoped ComplexOrder BigOperators
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I]
  {Q P : Matrix I I ℂ} (hq : Q.PosSemidef) (hp : P.PosSemidef) {s : ℝ}

def pairing (A B : Matrix I I ℂ) := (A * Bᴴ).trace.re
def action (Q P : Matrix I I ℂ) (s : ℝ) (V : Matrix I I ℂ) := s • (Q * V) + V * P
def score (Q P : Matrix I I ℂ) (s : ℝ) (V : Matrix I I ℂ) :=
  2 * pairing V P - pairing (action Q P s V) V
def err (P : Matrix I I ℂ) (Z : Matrix I I ℂ) := (Z * P * Zᴴ).trace.re

omit [DecidableEq I] in
theorem err_nonneg (hp : P.PosSemidef) (Z : Matrix I I ℂ) : 0 ≤ err P Z :=
  (hp.mul_mul_conjTranspose_same Z).trace_nonneg.1

omit [DecidableEq I] in
theorem err_gram (Y : Matrix I K ℂ) (Z : Matrix I I ℂ) :
    err (gram Y) Z = hs (Z * Y) := by
  rw [err, gram, hs_trace, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq I] in
theorem pair_symm (A B : Matrix I I ℂ) : pairing A B = pairing B A := by
  have h := congrArg Complex.re (Matrix.trace_conjTranspose (A * Bᴴ))
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_re, pairing] using h.symm

omit [DecidableEq I] in
theorem pair_action (hq : Q.PosSemidef) (hp : P.PosSemidef) (s : ℝ) (A B : Matrix I I ℂ) :
    pairing (action Q P s A) B = pairing A (action Q P s B) := by
  unfold pairing action
  rw [conjTranspose_add, conjTranspose_smul, star_trivial, conjTranspose_mul,
    conjTranspose_mul, hq.isHermitian.eq, hp.isHermitian.eq, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_add,
    trace_smul, trace_smul, ← Matrix.mul_assoc A P, ← Matrix.mul_assoc A Bᴴ Q,
    Matrix.trace_mul_cycle A Bᴴ Q]

omit [DecidableEq I] in
theorem pair_sub_left (A B C : Matrix I I ℂ) : pairing (A-B) C = pairing A C - pairing B C := by
  rw [pairing, Matrix.sub_mul, trace_sub, Complex.sub_re]
  rfl

omit [DecidableEq I] in
theorem pair_sub_right (A B C : Matrix I I ℂ) : pairing A (B-C) = pairing A B - pairing A C := by
  rw [pairing, conjTranspose_sub, Matrix.mul_sub, trace_sub, Complex.sub_re]
  rfl

omit [DecidableEq I] in
theorem pair_energy (Q P : Matrix I I ℂ) (s : ℝ) (Z : Matrix I I ℂ) :
    pairing (action Q P s Z) Z = s * err Q Zᴴ + err P Z := by
  rw [action, pairing, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul,
    Complex.add_re, Complex.smul_re, smul_eq_mul, Matrix.trace_mul_cycle Q Z Zᴴ,
    err, err, conjTranspose_conjTranspose]

omit [DecidableEq I] in
/-- Every solution attains the same optimum. The score deficit of any
competitor is exactly the weighted squared distance to a solution. -/
theorem score_gap (hq : Q.PosSemidef) (hp : P.PosSemidef) {F : Matrix I I ℂ} (hf : action Q P s F = P) (Z : Matrix I I ℂ) :
    (F * P).trace.re - score Q P s Z =
      s * err Q (F-Z)ᴴ + err P (F-Z) := by
  have ha : action Q P s (F-Z) = P - action Q P s Z := by
    calc
      _ = action Q P s F - action Q P s Z := by
        simp only [action, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
        abel
      _ = _ := by rw [hf]
  have hb : pairing F P = (F*P).trace.re := by rw [pairing,hp.isHermitian.eq]
  rw [← pair_energy, ha, pair_sub_left, pair_sub_right, pair_sub_right,
    pair_symm P F, pair_symm P Z, hb, pair_action hq hp, hf, score]
  ring

theorem score_fit (hs : 0 < s) :
    score Q P s (fit hq hp s) = (fit hq hp s * P).trace.re := by
  rw [score, show action Q P s (fit hq hp s) = P from equation hq hp hs,
    pair_symm P, pairing, hp.isHermitian.eq]
  ring

theorem score_le (hs : 0 < s) (Z : Matrix I I ℂ) :
    err P (fit hq hp s - Z) ≤ (fit hq hp s * P).trace.re - score Q P s Z := by
  rw [score_gap hq hp (show action Q P s _ = P from equation hq hp hs)]
  exact le_add_of_nonneg_left (mul_nonneg hs.le (err_nonneg hq _))

theorem score_max (hs : 0 < s) (Z : Matrix I I ℂ) :
    score Q P s Z ≤ (fit hq hp s * P).trace.re :=
  sub_nonneg.mp ((err_nonneg hp _).trans (score_le hq hp hs Z))

end
end Collision.CubeRoot.LocalFit
