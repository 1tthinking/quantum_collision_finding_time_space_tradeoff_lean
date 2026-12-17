module

public import Collision.CubeRootResolution
public import Collision.CubeRootSpectralPinch
public import Collision.CubeRootAveragePinch
import Mathlib.Tactic

/-! # Evaluating the logarithmic cross term

Summing all unused spectral resolutions converts the kernel numerator
to the difference of two relative entropies on the same pair of states.
The linear trace corrections cancel under pinching.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Real Matrix LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I] {P Q p q : Matrix I I ℂ}

def logM (F : Resolution P) := ∑ i, log (F.val i) • F.proj i

theorem logM_adj (F : Resolution P) : (logM F)ᴴ = logM F := by
  simp only [logM, conjTranspose_sum, conjTranspose_smul, star_trivial, F.herm]

private theorem eval_diff {ι : Type} [Fintype ι] (A B : ι → Matrix I I ℂ)
    (ha : ∑ i, A i = 1) (hb : ∑ i, B i = 1) (u v : ι → ℝ) (Z : Matrix I I ℂ) :
    (∑ i, ∑ j, (u i - v j) * (Z * A i * B j).trace.re) =
       (Z * (∑ i, u i • A i)).trace.re - (Z * (∑ j, v j • B j)).trace.re := by
  simp only [sub_mul, sum_sub_distrib]
  congr 1
  · simp only [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, hb,
      Matrix.mul_one]
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, Complex.smul_re, smul_eq_mul]
  · rw [sum_comm]
    simp only [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ha, Matrix.mul_one]
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, Complex.smul_re, smul_eq_mul]

theorem relative_logM (hq : Q.PosDef) (hp : P.PosDef) :
    relative hq.posSemidef hp.posSemidef =
      (P * logM (spectral hp)).trace.re - (P * logM (spectral hq)).trace.re +
        Q.trace.re - P.trace.re := by
  rw [relative_spectral, eval_diff _ _ (spectral hp).total (spectral hq).total]
  rfl

theorem log_op (F : Resolution P) (E : Resolution p) :
    (∑ i, (2 * log (ratio F E i)) • op F E i) = logM F - logM E := by
  have he (a i : I) : 2 * log (ratio F E (a,i)) = log (F.val i) - log (E.val a) := by
    have hi := F.pos i
    have ha := E.pos a
    simp only [ratio, log_div (by positivity : √(F.val i) ≠ 0)
      (by positivity : √(E.val a) ≠ 0), log_sqrt hi.le, log_sqrt ha.le]
    ring
  simp only [Fintype.sum_prod_type, he, op, sub_smul, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    simp only [← Finset.smul_sum, ← Matrix.sum_mul, E.total, Matrix.one_mul, logM]
  · simp only [← Finset.smul_sum, ← Matrix.mul_sum, F.total, Matrix.mul_one, logM]

theorem log_mixed (F : Resolution P) (E : Resolution p) (G : Resolution Q) (D : Resolution q) :
    (∑ i, ∑ j, 2 * log (ratio F E i / ratio G D j) * dg P (op F E) (op G D) i j) =
      (P * (logM F - logM E)).trace.re - (P * (logM G - logM D)).trace.re := by
  have he (i j : I × I) : 2 * log (ratio F E i / ratio G D j) =
      2 * log (ratio F E i) - 2 * log (ratio G D j) := by
    rw [log_div (ratio_pos F E i).ne' (ratio_pos G D j).ne', mul_sub]
  have ha : (∑ i, (op F E i)ᴴ) = 1 := by
    rw [← conjTranspose_sum, op_sum, conjTranspose_one]
  simp only [he,dg]
  rw [eval_diff _ _ ha (op_sum G D), log_op]
  have hm := congrArg Matrix.conjTranspose (log_op F E)
  simp only [conjTranspose_sum, conjTranspose_smul, star_trivial, conjTranspose_sub, logM_adj] at hm
  rw [hm]

variable [DecidableEq B] (g : I → B)

theorem block_log_trace (E : Resolution (pinch g Q)) :
    (P * logM (blockResolution g E)).trace = (pinch g P * logM E).trace := by
  simp only [logM, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine sum_congr rfl fun i _ => ?_
  change _ • (P * pinch g (E.proj i)).trace = _ • _
  rw [← trace_pinch_of_fixed g (fixed g (E.proj i)), Matrix.trace_mul_comm (pinch g P),
    trace_pinch_of_fixed g (fixed g P), Matrix.trace_mul_comm]
  rfl

variable [Fintype B]

def sectorResolution (hp : P.PosDef) := blockResolution g (spectral (pinch_pd g hp))

theorem log_drop (hq : Q.PosDef) (hp : P.PosDef) :
    (∑ i, ∑ j, 2 * log (ratio (spectral hp) (sectorResolution g hp) i /
      ratio (spectral hq) (sectorResolution g hq) j) *
      dg P (op (spectral hp) (sectorResolution g hp)) (op (spectral hq) (sectorResolution g hq)) i j) =
        drop g hq.posSemidef hp.posSemidef := by
  rw [log_mixed, drop, relative_logM hq hp,
    relative_logM (pinch_pd g hq) (pinch_pd g hp)]
  simp only [sectorResolution, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    block_log_trace, pinch_trace]
  ring

end
end Collision.CubeRoot.Kernel
