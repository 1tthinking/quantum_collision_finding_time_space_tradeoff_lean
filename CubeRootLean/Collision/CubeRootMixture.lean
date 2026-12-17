module

public import Collision.CubeRootRank
import Mathlib.Tactic

/-! # Masked work states

True mask bits denote hidden entries. Resampling them independently leaves
a positive mixture. Stacking its purifying columns over the resampled tables
keeps all columns in the same trajectory space.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Function
open scoped BigOperators ComplexOrder
noncomputable section

variable {X Y R J : Type} [Fintype X] [DecidableEq X] [Fintype Y]

private theorem matrix_expect {I : Type} [Fintype I] (f : I → Matrix R R ℂ) :
    (𝔼 i, f i) = (Fintype.card I : ℝ)⁻¹ • ∑ i, f i := by
  ext r s
  simp only [expect, card_univ, Matrix.smul_apply, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem pos_expect {I : Type} [Fintype I] (f : I → Matrix R R ℂ)
    (hf : ∀ i, (f i).PosSemidef) : (𝔼 i, f i).PosSemidef := by
  rw [matrix_expect]
  exact (Matrix.posSemidef_sum univ (fun i _ => hf i)).smul (by positivity)

/-- Conditional work state given the entries outside the hidden set. -/
def mixed (M : (X → Y) → Matrix R R ℂ) (m : X → Bool) (H : X → Y) : Matrix R R ℂ :=
  𝔼 G : X → Y, M (fun i => if m i then G i else H i)

variable {M : (X → Y) → Matrix R R ℂ}

theorem mixed_pos (hM : ∀ H, (M H).PosSemidef) (m : X → Bool) (H : X → Y) :
    (mixed M m H).PosSemidef :=
  pos_expect _ (fun _ => hM _)

variable [Nonempty Y]

theorem mixed_trace [Fintype R] (hM : ∀ H, (M H).trace.re ≤ 1)
    (m : X → Bool) (H : X → Y) : (mixed M m H).trace.re ≤ 1 := by
  have ht : (mixed M m H).trace.re =
      𝔼 G : X → Y, (M (fun i => if m i then G i else H i)).trace.re := by
    simp only [mixed, expect, Matrix.trace_smul, Matrix.trace_sum, Complex.smul_re,
      Complex.re_sum]
  rw [ht]
  exact expect_le univ_nonempty fun _ _ => hM _

/-- Hiding one additional coordinate averages the state with that entry
revealed over the uniform value at the coordinate. -/
theorem mixed_step (M : (X → Y) → Matrix R R ℂ) (m : X → Bool) (i : X) (H : X → Y) :
    mixed M (update m i true) H = 𝔼 z, mixed M (update m i false) (update H i z) := by
  let swap : Y × (X → Y) ≃ Y × (X → Y) :=
    ⟨fun (z,G) => (G i, update G i z), fun (z,G) => (G i, update G i z),
     by rintro ⟨z,G⟩; simp, by rintro ⟨z,G⟩; simp⟩
  let f (G : X → Y) := M (fun j => if update m i true j then G j else H j)
  have pair (g : Y × (X → Y) → Matrix R R ℂ) :
      (𝔼 p, g p) = 𝔼 z, 𝔼 G, g (z, G) := by
    simpa only [univ_product_univ] using expect_product univ univ g
  calc
    mixed M (update m i true) H = 𝔼 p : Y × (X → Y), f p.2 := by
      rw [pair]
      exact (Fintype.expect_const (ι := Y) (𝔼 G, f G)).symm
    _ = 𝔼 p : Y × (X → Y), f (update p.2 i p.1) :=
      (Fintype.expect_equiv swap _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [pair]
      refine expect_congr rfl fun z _ => expect_congr rfl fun G _ => ?_
      apply congrArg M
      funext j
      by_cases h : j = i <;> simp [h, update_of_ne]

omit [Nonempty Y] in
/-- One copy of every column per resampled table, divided by the square
root of the number of tables. -/
def mixedColumns (V : (X → Y) → Matrix R J ℂ) (m : X → Bool) (H : X → Y) :
    Matrix R ((X → Y) × J) ℂ :=
  Matrix.of fun r p => ((√(Fintype.card (X → Y) : ℝ))⁻¹ : ℝ) •
    V (fun i => if m i then p.1 i else H i) r p.2

omit [Nonempty Y] in
theorem mixed_gram [Fintype J] (V : (X → Y) → Matrix R J ℂ) (m : X → Bool) (H : X → Y) :
    mixed (fun G => V G * (V G).conjTranspose) m H =
      mixedColumns V m H * (mixedColumns V m H).conjTranspose := by
  let c : ℝ := (√(Fintype.card (X → Y) : ℝ))⁻¹
  have hc : (c : ℂ) ^ 2 = (↑((Fintype.card (X → Y) : ℝ)⁻¹) : ℂ) := by
    rw [← Complex.ofReal_pow, show c ^ 2 = _ by
      unfold c
      rw [inv_pow, Real.sq_sqrt (by positivity)]]
  rw [mixed, matrix_expect]
  ext r s
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    mixedColumns, Matrix.of_apply, Fintype.sum_prod_type, Complex.real_smul, star_mul,
    Complex.star_def, Complex.conj_ofReal, mul_sum]
  refine sum_congr rfl fun G _ => sum_congr rfl fun j _ => ?_
  rw [← hc]
  unfold c
  ring

/-- The same entropy bound applies after conditioning on any visible table.
The normalization can be included in the fixed linear map on the rows. -/
theorem mixed_work_entropy_trace [Fintype R] [DecidableEq R] [Fintype J]
    {N d k b S : ℕ} (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b) (hd : d ≤ 2^S)
    (v : (Fin N → Fin N) → J → Fin d → ℂ)
    (F : (Circuit.TrajectoryRow (Fin N) (Fin d) (Fin k) b → ℂ) →ₗ[ℂ] (R → ℂ))
    (m : Fin N → Bool) (H : Fin N → Fin N) :
    let V := fun G => D.trajectoryMatrix (v G) (fun _ => G) F
    let t := (mixed (fun G => V G * (V G).conjTranspose) m H).trace.re
    Circuit.workEntropy (mixedColumns V m H) + t ≤
      t * (S * Real.log 2 + b * Real.log ((N : ℝ)^2 + 1)) + 1 := by
  let table (p : (Fin N → Fin N) × J) := fun i => if m i then p.1 i else H i
  let c := (√(Fintype.card (Fin N → Fin N) : ℝ))⁻¹
  dsimp only
  rw [mixed_gram]
  exact D.work_entropy_trace hd (fun p => v (table p) p.2) table (c • F)

end
end Collision.CubeRoot
