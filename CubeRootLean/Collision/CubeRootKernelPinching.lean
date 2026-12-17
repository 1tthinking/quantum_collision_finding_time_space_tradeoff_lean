module

public import Collision.CubeRootSpectralLog
public import Collision.CubeRootKernelSelf
public import Collision.CubeRootKernelSigned
public import Collision.CubeRootKernelNorm
public import Collision.CubeRootKernelGram
import Mathlib.Tactic

/-! # Two errors controlled by the same information loss

The spectral coefficient and positivity assumptions in the scalar
kernel comparison are derived here for the actual pair of positive
definite matrices. The two factors can be rectangular.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Finset Matrix Real LocalFit
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I]
  {P Q p q : Matrix I I ℂ}

theorem mixed_ratio (F : Resolution P) (E : Resolution p) (G : Resolution Q) (D : Resolution q)
    (i j : I × I) :
    lg p (ratio F E) (ratio G D) (op F E) (op G D) i j =
      ratio G D j / ratio F E i * dg P (op F E) (op G D) i j := by
  have he : (E.proj i.1 * F.proj i.2 * (G.proj j.2 * D.proj j.1)).trace.re =
      (F.proj i.2 * E.proj i.1 * (D.proj j.1 * G.proj j.2)).trace.re := by
    have h := congrArg Complex.re (Matrix.trace_conjTranspose
      (F.proj i.2 * E.proj i.1 * (D.proj j.1 * G.proj j.2)))
    rw [conjTranspose_mul, Matrix.trace_mul_comm] at h
    simpa only [conjTranspose_mul, F.herm, E.herm, D.herm, G.herm,
      Complex.star_def, Complex.conj_re] using h
  unfold lg dg op
  rw [conjTranspose_mul, conjTranspose_mul, F.herm, E.herm, D.herm, G.herm,
    ← Matrix.mul_assoc p, E.eig, ← Matrix.mul_assoc P, F.eig]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, he]
  have h₁ := F.pos i.2
  have h₂ := E.pos i.1
  have hh : ratio F E i ^ 2 * E.val i.1 = F.val i.2 := by
    rw [ratio, div_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le, div_mul_cancel₀ _ h₂.ne']
  have hx := ratio_pos F E i
  rw [← hh]
  field_simp

variable [DecidableEq B] [Fintype B] (s : I → B)

abbrev specRatio (hp : P.PosDef) := ratio (spectral hp) (sectorResolution s hp)
abbrev specOp (hp : P.PosDef) := op (spectral hp) (sectorResolution s hp)

theorem pinching_forms (hq : Q.PosDef) (hp : P.PosDef) :
    let A := specOp s hp
    let B := specOp s hq
    let x := specRatio s hp
    let y := specRatio s hq
    let p := pinch s P
    difference K x y (dg P A A) (dg P B B) (dg P A B) +
    difference K x y (lg p x x A A) (lg p y y B B) (lg p x y A B) ≤
      drop s hq.posSemidef hp.posSemidef := by
  intro A B x y p
  have ha : ∑ i, A i = 1 := op_sum _ _
  have hb : ∑ i, B i = 1 := op_sum _ _
  rw [← log_drop s hq hp]
  exact cross_bound (ratio_pos _ _) (ratio_pos _ _) (weighted_H_dg P _ _) (weighted_H_dg P _ _)
    (weighted_K_lg s P _ _ (block_fixed s _)) (weighted_K_lg s P _ _ (block_fixed s _))
    (dg_total P ha hb) (mixed_ratio _ _ _ _) (signedGram_dg_row hp.posSemidef ha hb)
    (signedGram_dg_col hp.posSemidef ha hb) (signedGram_dg_pos hp.posSemidef A B)

variable {β J L : Type} [Fintype β] [Fintype J] [Fintype L]

def Dmap (hp : P.PosDef) (v : I × I → β → ℝ) := expand v (specOp s hp)

def Lmap (hp : P.PosDef) (v : I × I → β → ℝ) :=
  expand v (fun i => specRatio s hp i • (specOp s hp i)ᴴ)

theorem pinching_norm (hq : Q.PosDef) (hp : P.PosDef)
    (C : Matrix I J ℂ) (c : Matrix I L ℂ) (hC : C * Cᴴ = P) (hc : c * cᴴ = pinch s P)
    {v w : I × I → β → ℝ}
    (hv : ∀ i j, pair (v i) (v j) = K (specRatio s hp i) (specRatio s hp j))
    (hw : ∀ i j, pair (w i) (w j) = K (specRatio s hq i) (specRatio s hq j))
    (hvw : ∀ i j, pair (v i) (w j) = K (specRatio s hp i) (specRatio s hq j)) :
    hs ((Dmap s hp v - Dmap s hq w) * C) + hs ((Lmap s hp v - Lmap s hq w) * c) ≤
      drop s hq.posSemidef hp.posSemidef := by
  have h := pinching_forms s hq hp
  dsimp only at h
  rw [difference_dg _ _ C hC hv hw hvw, difference_lg _ _ c hc hv hw hvw] at h
  exact h

/-- Equation (1) of SimplerProof.md. The two feature systems are
constructed together, with their mixed moments, on the two spectra. -/
theorem pinching_estimate (hq : Q.PosDef) (hp : P.PosDef) :
    let C := CFC.sqrt P
    let c := CFC.sqrt (pinch s P)
    ∃ v w : I × I → Bool × ((I × I) ⊕ (I × I)) → ℝ,
      (∀ i j, pair (v i) (v j) = K (specRatio s hp i) (specRatio s hp j)) ∧
      (∀ i j, pair (w i) (w j) = K (specRatio s hq i) (specRatio s hq j)) ∧
      (∀ i j, pair (v i) (w j) = K (specRatio s hp i) (specRatio s hq j)) ∧
      hs ((Dmap s hp v - Dmap s hq w) * C) + hs ((Lmap s hp v - Lmap s hq w) * c) ≤
        drop s hq.posSemidef hp.posSemidef := by
  intro C c
  let x := Sum.elim (specRatio s hp) (specRatio s hq)
  have hx : ∀ i, 0 < x i := by
    rintro (i|i) <;> exact ratio_pos _ _ i
  obtain ⟨f,_,_,hg,_⟩ := mixed_exists x hx
  have hC : C * Cᴴ = P := by
    have he : Cᴴ = C := (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [he]
    exact CFC.sqrt_mul_sqrt_self _ hp.posSemidef.nonneg
  have hc : c * cᴴ = pinch s P := by
    have he : cᴴ = c := (CFC.sqrt_nonneg _).isSelfAdjoint
    rw [he]
    exact CFC.sqrt_mul_sqrt_self _ (pinch_pos s hp.posSemidef).nonneg
  have h₁ := fun i j => hg (.inl i) (.inl j)
  have h₂ := fun i j => hg (.inr i) (.inr j)
  have h₃ := fun i j => hg (.inl i) (.inr j)
  exact ⟨fun i => f (.inl i),fun i => f (.inr i),h₁,h₂,h₃,
    pinching_norm s hq hp C c hC hc (v := fun i => f (.inl i))
      (w := fun i => f (.inr i)) h₁ h₂ h₃⟩

end
end Collision.CubeRoot.Kernel
