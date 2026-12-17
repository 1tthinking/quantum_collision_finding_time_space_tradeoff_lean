module

public import Collision.CubeRootSpectralData
import Mathlib.Tactic

/-! # Spectral resolutions after measuring the block label -/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I] [DecidableEq B] (g : I → B)
  {P Q : Matrix I I ℂ}

omit [DecidableEq I] in
theorem trace_pinch_of_fixed {Z : Matrix I I ℂ} (hz : pinch g Z = Z) (A : Matrix I I ℂ) :
    (pinch g A * Z).trace = (A * Z).trace := by
  rw [← pinch_right g hz, pinch_trace]

/-- Pinching each component retains the eigenvalue equation even for
repeated eigenvalues in different sectors. -/
def blockResolution (E : Resolution (pinch g P)) : Resolution (pinch g P) where
  val := E.val
  proj i := pinch g (E.proj i)
  pos := E.pos
  herm i := by
    have hh : ∀ j k, star (E.proj i k j) = E.proj i j k :=
      fun j k => congrFun (congrFun (E.herm i) j) k
    ext j k
    by_cases h : g j = g k
    · simp [pinch, h, hh]
    · simp [pinch, h, Ne.symm h]
  total := by
    ext j k
    by_cases h : g j = g k
    · have ht := congrFun (congrFun E.total j) k
      simpa only [Matrix.sum_apply, pinch, Matrix.of_apply, ite_eq_left h] using ht
    · have hn : j ≠ k := fun e => h (congrArg g e)
      simp [pinch, h, hn]
  eig i := by
    rw [← pinch_left g (fixed g P), E.eig]
    ext j k
    by_cases h : g j = g k <;> simp [pinch,h]

theorem block_fixed (E : Resolution (pinch g P)) (i : I) :
    pinch g ((blockResolution g E).proj i) = (blockResolution g E).proj i :=
  fixed g _

variable [Fintype B]

theorem pinch_pd (hp : P.PosDef) : (pinch g P).PosDef := by
  have hps := pinch_pos g hp.posSemidef
  refine hps.posDef_iff_mulVec_injective.mpr ?_
  apply (injective_iff_map_eq_zero (Matrix.mulVecLin (pinch g P))).mpr
  intro v hv
  change pinch g P *ᵥ v = 0 at hv
  funext i
  let w : I → ℂ := fun j => if g i = g j then v j else 0
  have hw : star w ⬝ᵥ (P *ᵥ w) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases h : g i = g j
    · have he : (P *ᵥ w) j = 0 := by
        rw [← Pi.zero_apply (M := fun _ : I => ℂ) j, ← hv]
        simp only [mulVec, dotProduct, w, pinch, Matrix.of_apply]
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : g j = g k <;> simp [h, hk]
      rw [he, mul_zero]
    · simp [w,h]
  have hz : w = 0 := by
    by_contra hn
    exact (hp.dotProduct_mulVec_pos hn).ne' hw
  simpa [w] using congrFun hz i

end
end Collision.CubeRoot.Kernel
