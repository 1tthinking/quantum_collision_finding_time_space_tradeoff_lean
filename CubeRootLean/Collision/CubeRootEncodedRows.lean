module

public import Collision.CubeRootRowMap
import Mathlib.Tactic

/-! # Compression respects a fixed visible assignment -/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Matrix PartialCompression Real Function Circuit LocalFit
open scoped BigOperators Classical
noncomputable section

abbrev DB (N : ℕ) := Database (Fin N) (Fin N)
abbrev Col (N k t : ℕ) := DB N × Hist k t
abbrev Mask (N : ℕ) := Fin N → Bool

variable {N d k t b : ℕ} (F : Mask N) (z : DB N)

theorem outside_update (E : DB N) {i : Fin N} (hi : F i = true) (a : Option (Fin N)) :
    Records.outside (F,F) (update E i a) = Records.outside (F,F) E := by
  funext j
  by_cases h : j = i
  · simp [Records.outside, h, hi]
  · simp [Records.outside, update_of_ne h]

theorem visible_change (G : Table N) {i : Fin N} (hi : F i = true) (a : Fin N) :
    visible F (update G i a) = visible F G := by
  funext j
  by_cases h : j = i
  · simp [visible,Records.outside, h, hi]
  · simp [visible,Records.outside, update_of_ne h]

theorem encode_slice (v : Table N → ℂ) (E : DB N) :
    encode (Records.mask (F,F)).toList (fun G => if visible F G = z then v G else 0) E =
      if Records.outside (F,F) E = z then encode (Records.mask (F,F)).toList v E else 0 := by
  have hh (xs : List (Fin N)) (hx : ∀ i ∈ xs, F i = true) (e : DB N) :
      encode xs (fun G => if visible F G = z then v G else 0) e =
        if Records.outside (F,F) e = z then encode xs v e else 0 := by
    induction xs generalizing e with
    | nil =>
      let f := labelEmbedding (Fin N) (Fin N)
      by_cases he : e ∈ Set.range f
      · obtain ⟨G,rfl⟩ := he
        simp only [encode, onCells, PartialCompression.ordinary, f,
          (labelEmbedding (Fin N) (Fin N)).injective.extend_apply]
        rfl
      · unfold f at he
        simp [encode, onCells, PartialCompression.ordinary, extend_apply' _ _ _ he]
    | cons j xs ih =>
      have hj := hx j (by simp)
      have hxs : ∀ i ∈ xs, F i = true := fun i hi => hx i (by simp [hi])
      change cell j (encode xs _) e = if _ then cell j (encode xs v) e else 0
      rw [cell_expansion, cell_expansion]
      simp only [ih hxs, outside_update F _ hj]
      split <;> simp_all only [smul_zero, sum_const_zero]
  apply hh
  simp [Records.mask]

variable (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D)

theorem trajectory_encode (r : WorkRow d k b) (E : DB N) (h : Hist k t) :
    encode (Records.mask (F,F)).toList (fun G => base L D init P r (G,h)) E =
      Records.trajectoryPrefix L D init P F r (E,h) := by
  let W := WorkRow d k b
  let c := (√(Fintype.card (Table N):ℝ))⁻¹
  let f : HiddenDatabase.Wave W →ₗ[ℝ] ℂ :=
    { toFun := fun v => c • v r
      map_add' := fun _ _ => by simp [smul_add]
      map_smul' := fun a v => by simp [mul_left_comm] }
  have ht := encode_map (Records.mask (F,F)).toList f
    (fun G => WithLp.toLp 2 (fun a => trajectoryColumns L D init P G a h)) E
  simp only [Records.trajectoryPrefix, Matrix.of_apply, one_div, Real.sqrt_inv]
  exact ht

theorem trajectory_slice (r : WorkRow d k b) (E : DB N) (h : Hist k t) :
    encode (Records.mask (F,F)).toList (fun G => slice F z (base L D init P) r (G,h)) E =
      Records.trajectoryBlock L D init P F z r (E,h) := by
  change encode _ (fun G => if visible F G = z then base L D init P r (G,h) else 0) E = _
  rw [encode_slice F z (fun G => base L D init P r (G,h)), trajectory_encode]
  rfl

theorem centered_slice (G : Table N) (i y : Fin N) (hi : F i = true)
    (r : WorkRow d k b) (h : Hist k t) :
    let v := fun H => slice F z (base L D init P) r (H,h)
    slice F z (centered L D init P F y i) r (G,h) =
      v (update G i y) - 𝔼 a, v (update G i a) := by
  dsimp only
  have he : recordRows L D init P G h i y r =
      trajectoryColumns L D init P (update G i y) r h -
      𝔼 a, trajectoryColumns L D init P (update G i a) r h := by
    simp only [recordRows, labelInput, trajectory_scalar, map_smul, Finset.sum_apply,
      Pi.smul_apply, Fintype.sum_option, labelCoeff, labelTable, Option.isSome_none,
      Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Option.getD_none,
      Option.getD_some, smul_eq_mul, one_mul, ← Finset.mul_sum, trajectoryColumns,
      trajectoryMatrix, of_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    ring
  simp only [slice, restrictColumns, centered, base, of_apply, hi, ite_true,
    visible_change F _ hi, he]
  by_cases hv : visible F G = z
  · simp only [hv, ite_true, smul_sub, Complex.real_smul, mul_expect]
  · simp [hv]

end
end Collision.CubeRoot.Physical
