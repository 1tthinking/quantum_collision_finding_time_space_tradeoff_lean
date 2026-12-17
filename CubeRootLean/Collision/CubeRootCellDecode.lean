module

public import Collision.CubeRootTrajectoryPrefix
import Mathlib.Tactic

/-! # Decoding one recorded cell

The oracle-register change of basis is a complex-linear involution.
Moving one nonblank label to the blank position before undoing this
change of basis extracts the centered response at that address. Omitting
a different address from all column filters preserves its sign support.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Finset Function PartialCompression
open scoped BigOperators Classical
noncomputable section

variable {N : ℕ}

local notation "Data" => Database (Fin N) (Fin N)

def transformCells (xs : List (Fin N)) : (Data → ℂ) →ₗ[ℂ] (Data → ℂ) where
  toFun := onCells xs
  map_add' v w := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      funext E
      simp only [onCells, ih, Pi.add_apply, cell_expansion, smul_add, sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      funext E
      simp only [onCells, ih, Pi.smul_apply, cell_expansion, smul_sum]
      exact sum_congr rfl fun _ _ => smul_comm ..

def fillCells : (Table N → ℂ) →ₗ[ℂ] (Data → ℂ) where
  toFun := ordinary
  map_add' v w := by
    funext E
    let e := labelEmbedding (Fin N) (Fin N)
    by_cases he : E ∈ Set.range e
    · obtain ⟨G,rfl⟩ := he
      simp only [ordinary,e,e.injective.extend_apply,Pi.add_apply]
    · simp [ordinary, extend_apply' _ _ _ he, e] at *
  map_smul' c v := by
    funext E
    let e := labelEmbedding (Fin N) (Fin N)
    by_cases he : E ∈ Set.range e
    · obtain ⟨G,rfl⟩ := he
      simp only [ordinary,e,e.injective.extend_apply,Pi.smul_apply,RingHom.id_apply]
    · simp [ordinary, extend_apply' _ _ _ he, e] at *

def recordCells (F : Fin N → Bool) : (Table N → ℂ) →ₗ[ℂ] (Data → ℂ) :=
  (transformCells (Records.mask (F,F)).toList).comp fillCells

theorem recordCells_apply (F : Fin N → Bool) (v : Table N → ℂ) :
    recordCells F v = encode (Records.mask (F,F)).toList v := rfl

def unrecord (F : Fin N → Bool) : (Data → ℂ) →ₗ[ℂ] (Table N → ℂ) where
  toFun w G := transformCells (Records.mask (F,F)).toList w (fun j => some (G j))
  map_add' v w := by funext G; simp only [map_add, Pi.add_apply]
  map_smul' c v := by funext G; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

theorem unrecord_apply (F : Fin N → Bool) (w : Data → ℂ) (G : Table N) :
    unrecord F w G =
      onCells (Records.mask (F,F)).toList w (fun j => some (G j)) := rfl

def eraseCell (i y : Fin N) : (Data → ℂ) →ₗ[ℂ] (Data → ℂ) where
  toFun w E := if E i = none then w (update E i (some y)) else 0
  map_add' v w := by funext E; split <;> simp_all
  map_smul' c v := by funext E; split <;> simp_all

theorem eraseCell_apply (i y : Fin N) (w : Data → ℂ) (E : Data) :
    eraseCell i y w E = if E i = none then w (update E i (some y)) else 0 := rfl

private theorem transform_mass (xs : List (Fin N)) (w : Data → ℂ) :
    mass (onCells xs w) = mass w := by
  cases xs with
  | nil => rfl
  | cons j xs =>
    let _ : Nonempty (Fin N) := ⟨j⟩
    exact onCells_mass _ _

theorem unrecord_mass (F : Fin N → Bool) (w : Data → ℂ) :
    mass (unrecord F w) ≤ mass w := by
  refine le_trans ?_ (transform_mass (Records.mask (F,F)).toList w).le
  let e := labelEmbedding (Fin N) (Fin N)
  exact sum_le_sum_of_injOn e e.injective.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

theorem eraseCell_mass (i y : Fin N) (w : Data → ℂ) :
    mass (eraseCell i y w) ≤ mass w := by
  rw [mass, mass, sum_slices i, sum_slices i (fun E => ‖w E‖^2)]
  refine sum_le_sum fun R _ => ?_
  rw [sum_eq_single none]
  · rw [eraseCell_apply, put_self, ite_eq_left rfl, update_put]
    exact single_le_sum (f := fun a => ‖w (put i R a)‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (some y))
  · intro a _ ha
    simp [eraseCell_apply, ha]
  · simp

theorem recordCells_mass (F : Fin N → Bool) (v : Table N → ℂ) :
    mass (recordCells F v) = mass v :=
  (transform_mass _ _).trans (ordinary_mass v)

private theorem commute (j : Fin N) (xs : List (Fin N)) (w : Data → ℂ) :
    cell j (onCells xs w) = onCells xs (cell j w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [onCells, onCells, ← ih]
    by_cases h : j = x
    · rw [h]
    · exact cell_comm h _

private theorem invert (xs : List (Fin N)) (w : Data → ℂ) :
    onCells xs (onCells xs w) = w := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    let _ : Nonempty (Fin N) := ⟨j⟩
    rw [onCells, onCells, ← commute, cell_twice, ih]

theorem unrecord_encode (F : Fin N → Bool) (v : Table N → ℂ) :
    unrecord F (encode (Records.mask (F,F)).toList v) = v := by
  funext G
  rw [unrecord_apply, encode, invert]
  exact (labelEmbedding (Fin N) (Fin N)).injective.extend_apply v 0 G

theorem unrecord_recordCells (F : Fin N → Bool) (v : Table N → ℂ) :
    unrecord F (recordCells F v) = v := unrecord_encode F v

private theorem cell_erase (i y j : Fin N) (h : j ≠ i) (w : Data → ℂ) :
    cell j (eraseCell i y w) = eraseCell i y (cell j w) := by
  funext E
  by_cases he : E i = none <;>
    simp [cell_expansion, eraseCell_apply, update_of_ne h, update_of_ne h.symm,
      update_comm h, he]

private theorem off_erase (xs : List (Fin N)) (i y : Fin N) (h : i ∉ xs) (w : Data → ℂ) :
    onCells xs (eraseCell i y w) = eraseCell i y (onCells xs w) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons, not_or] at h
    rw [onCells, ih h.2, cell_erase i y j (Ne.symm h.1), onCells]

private theorem decode_erase (xs : List (Fin N)) (i y : Fin N) (hi : i ∈ xs)
    (hd : xs.Nodup) (w : Data → ℂ) :
    onCells xs (eraseCell i y (onCells xs w)) = cell i (eraseCell i y (cell i w)) := by
  have h := List.perm_cons_erase hi
  rw [onCells_perm h w, onCells_perm h, onCells, onCells, commute i (xs.erase i) w,
    off_erase _ _ _ hd.not_mem_erase, invert]

private theorem ordinary_blank (v : Table N → ℂ) (i : Fin N) (E : Data) (he : E i = none) :
    ordinary v E = 0 := by
  have h : E ∉ Set.range (labelEmbedding (Fin N) (Fin N)) := by
    rintro ⟨H,rfl⟩
    simp [labelEmbedding] at he
  exact extend_apply' _ _ _ h

private theorem ordinary_change (v : Table N → ℂ) (i y : Fin N) (G : Table N) :
    ordinary v (update (fun j => some (G j)) i (some y)) = v (update G i y) := by
  have he : update (fun j => some (G j)) i (some y) =
      labelEmbedding (Fin N) (Fin N) (update G i y) := by
    funext j
    change update (fun j => some (G j)) i (some y) j = some (update G i y j)
    by_cases h : j = i <;> simp [h, update_of_ne]
  rw [he]
  exact (labelEmbedding (Fin N) (Fin N)).injective.extend_apply v 0 _

private theorem decode_single (i y : Fin N) (v : Table N → ℂ) (G : Table N) :
    cell i (eraseCell i y (cell i (ordinary v))) (fun j => some (G j)) =
      (Real.sqrt (N:ℝ))⁻¹ • (v (update G i y) - 𝔼 a, v (update G i a)) := by
  let E : Data := fun j => some (G j)
  have hb : ordinary v (update E i none) = 0 := ordinary_blank v i _ (update_self ..)
  have hs (a : Fin N) : ordinary v (update E i (some a)) = v (update G i a) :=
    ordinary_change v i a G
  rw [cell_expansion, Fintype.sum_option]
  simp only [eraseCell_apply, update_self, ite_true, update_idem, reduceCtorEq, ite_false,
    smul_zero, sum_const_zero, add_zero, coeff, Fintype.card_fin]
  change (Real.sqrt (N:ℝ))⁻¹ • cell i (ordinary v) (update E i (some y)) = _
  simp only [cell, update_self, QueryBound.comp, PiLp.toLp_apply, update_idem, hb, hs,
    smul_zero, add_zero, Extraction.mean, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Extracting one recorded label contributes the centered response,
with the reciprocal square root of the alphabet size. -/
theorem unrecord_erase_encode (F : Fin N → Bool) (i y : Fin N) (v : Table N → ℂ)
    (G : Table N) (hi : F i = true) :
    unrecord F (eraseCell i y (encode (Records.mask (F,F)).toList v)) G =
      (Real.sqrt (N:ℝ))⁻¹ • (v (update G i y) - 𝔼 a, v (update G i a)) := by
  have hm : i ∈ (Records.mask (F,F)).toList := by simp [Records.mask, hi]
  rw [unrecord_apply, encode, decode_erase _ _ _ hm (nodup_toList _)]
  exact decode_single i y v G

private theorem filtered_cell (F : Fin N → Bool) (j : Fin N) (v : Table N → ℂ)
    (p : Data → Bool) (hj : F j = true) (hp : ∀ E a, p (update E j a) = p E) :
    cell j (fun E => if p E then encode (Records.mask (F,F)).toList v E else 0) =
      (fun E => if p E then
        onCells ((Records.mask (F,F)).toList.erase j) (ordinary v) E else 0) := by
  let _ : Nonempty (Fin N) := ⟨j⟩
  have hm : j ∈ (Records.mask (F,F)).toList := by simp [Records.mask, hj]
  have he : cell j (encode (Records.mask (F,F)).toList v) =
      onCells ((Records.mask (F,F)).toList.erase j) (ordinary v) := by
    rw [encode, onCells_perm (List.perm_cons_erase hm), onCells, cell_twice]
  rw [← he]
  funext E
  cases hx : p E <;> simp [cell_expansion, hp, hx]

private theorem filtered_zero (F : Fin N → Bool) (j : Fin N) (v : Table N → ℂ)
    (p : Data → Bool) (hj : F j = true) (hp : ∀ E a, p (update E j a) = p E)
    (E : Data) (hv : ∀ H : Table N, some (H j) = E j → v H = 0) :
    cell j (fun E => if p E then encode (Records.mask (F,F)).toList v E else 0) E = 0 := by
  rw [filtered_cell F j v p hj hp]
  dsimp only
  split
  · apply onCells_zero_fibre _ j (nodup_toList _).not_mem_erase (E j) _ _ E rfl
    intro D hD
    let e := labelEmbedding (Fin N) (Fin N)
    by_cases hd : D ∈ Set.range e
    · obtain ⟨H,rfl⟩ := hd
      exact (e.injective.extend_apply v 0 H).trans (hv H hD)
    · exact extend_apply' _ _ _ hd
  · rfl

/-- Extracting a different address preserves the original label constraint,
provided the filter ignores the constrained address. -/
theorem unrecord_erase_support (F : Fin N → Bool) (i y j : Fin N) (v : Table N → ℂ)
    (G : Table N) (p : Data → Bool) (good : Fin N → Prop)
    (hij : j ≠ i) (hj : F j = true) (hp : ∀ E a, p (update E j a) = p E)
    (hv : ∀ H : Table N, ¬good (H j) → v H = 0) (hg : ¬good (G j)) :
    unrecord F (eraseCell i y
      (fun E => if p E then encode (Records.mask (F,F)).toList v E else 0)) G = 0 := by
  have hm : j ∈ (Records.mask (F,F)).toList := by simp [Records.mask, hj]
  rw [unrecord_apply, onCells_perm (List.perm_cons_erase hm), onCells, commute,
    cell_erase i y j hij]
  apply onCells_zero_fibre _ j (nodup_toList _).not_mem_erase (some (G j)) _ _ _ rfl
  intro E he
  rw [eraseCell_apply]
  split
  · apply filtered_zero F j v p hj hp
    intro H hH
    rw [update_of_ne hij, he] at hH
    exact hv H (by rw [Option.some.inj hH]; exact hg)
  · rfl

private theorem cell_inner (j : Fin N) (v w : Data → ℂ) :
    (∑ E, cell j v E * star (cell j w E)) = ∑ E, v E * star (w E) := by
  let A : EuclideanSpace ℂ Data →ₗ[ℂ] EuclideanSpace ℂ Data :=
    { toFun := fun x => WithLp.toLp 2 (transformCells [j] x.ofLp)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let U : EuclideanSpace ℂ Data →ₗᵢ[ℂ] EuclideanSpace ℂ Data :=
    { toLinearMap := A
      norm_map' := by
        intro x
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact transform_mass [j] x.ofLp }
  have h := U.inner_map_map (WithLp.toLp 2 w) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
  exact h

/-- Opposite signs give orthogonal columns even after filtering on other cells. -/
theorem unrecord_ortho (F : Fin N → Bool) (j : Fin N) (v w : Table N → ℂ)
    (p : Data → Bool) (good : Fin N → Prop) (hj : F j = true)
    (hp : ∀ E a, p (update E j a) = p E)
    (hv : ∀ H : Table N, ¬good (H j) → v H = 0)
    (hw : ∀ H : Table N, good (H j) → w H = 0) :
    (∑ E, (if p E then encode (Records.mask (F,F)).toList v E else 0) *
      star (if p E then encode (Records.mask (F,F)).toList w E else 0)) = 0 := by
  rw [← cell_inner j (fun E => if p E then encode (Records.mask (F,F)).toList v E else 0)
    (fun E => if p E then encode (Records.mask (F,F)).toList w E else 0)]
  refine sum_eq_zero fun E _ => ?_
  by_cases h : ∃ y, E j = some y ∧ good y
  · obtain ⟨y,hy,hg⟩ := h
    rw [filtered_zero F j w p hj hp E (fun H hH => hw H
      (by rw [Option.some.inj (hH.trans hy)]; exact hg)), star_zero, mul_zero]
  · rw [filtered_zero F j v p hj hp E (fun H hH => hv H
      (fun hg => h ⟨_,hH.symm,hg⟩)), zero_mul]

end
end Collision.CubeRoot.Physical
