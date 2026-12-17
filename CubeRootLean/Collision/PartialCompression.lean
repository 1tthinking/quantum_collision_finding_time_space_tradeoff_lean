module

public import Collision.QueryBound
public import Collision.Influence

/-! Partial compression changes basis only in the oracle register. The queried
address probabilities are unchanged even when the circuit carries Kraus history. -/

@[expose] public section
namespace Collision.PartialCompression

open QueryBound Function Finset
open scoped BigOperators Classical

variable {X Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Database (X Y : Type*) := X → Option Y
abbrev Outside (X Y : Type*) (x : X) := {j : X // j ≠ x} → Option Y

/-- Insert a single cell into a fixed outside database. -/
def put (x : X) (R : Outside X Y x) (a : Option Y) : Database X Y :=
  (Equiv.funSplitAt x (Option Y)).symm (a,R)

omit [Fintype X] [Fintype Y] [Nonempty Y] in
@[simp] theorem put_self (x : X) (R : Outside X Y x) (a : Option Y) : put x R a x = a := by
  simp [put]

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem update_put (x : X) (R : Outside X Y x) (a b : Option Y) :
    update (put x R a) x b = put x R b := by
  ext j
  by_cases hj : j = x
  · subst j; simp
  · simp [put, Equiv.funSplitAt, Equiv.piSplitAt, hj]

omit [Nonempty Y] in
/-- Fubini for a database sliced at a fixed address. -/
theorem sum_slices (x : X) (f : Database X Y → ℝ) :
    ∑ D, f D = ∑ R : Outside X Y x, ∑ a : Option Y, f (put x R a) := by
  rw [← (Equiv.funSplitAt x (Option Y)).symm.sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The local compressed cell, acting on a global array of amplitudes. -/
noncomputable def cell (x : X) (v : Database X Y → E) (D : Database X Y) : E :=
  comp (WithLp.toLp 2 fun a => v (update D x a)) (D x)

omit [Fintype X] [Nonempty Y] in
@[simp] theorem cell_put (x : X) (v : Database X Y → E) (R : Outside X Y x) (a : Option Y) :
    cell x v (put x R a) = comp (WithLp.toLp 2 fun b => v (put x R b)) a := by
  simp [cell, update_put]

/-- Each local change of basis preserves mass. -/
theorem cell_mass (x : X) (v : Database X Y → E) :
    ∑ D, ‖cell x v D‖ ^ 2 = ∑ D, ‖v D‖ ^ 2 := by
  rw [sum_slices x, sum_slices x (fun D => ‖v D‖ ^ 2)]
  apply sum_congr rfl
  intro R _
  let g : Cell Y E := WithLp.toLp 2 fun a => v (put x R a)
  simp only [cell_put]
  change ∑ a, ‖comp g a‖ ^ 2 = ∑ a, ‖g a‖ ^ 2
  rw [← PiLp.norm_sq_eq_of_L2, norm_comp, PiLp.norm_sq_eq_of_L2]

/-- Change to the compressed basis on the listed coordinates. -/
noncomputable def onCells : List X → (Database X Y → E) → (Database X Y → E)
  | [], v => v
  | x :: xs, v => cell x (onCells xs v)

theorem onCells_mass (xs : List X) (v : Database X Y → E) :
    ∑ D, ‖onCells xs v D‖ ^ 2 = ∑ D, ‖v D‖ ^ 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (cell_mass x _).trans ih

/-- Embed ordinary tables by filling every cell with an ordinary label. -/
def labelEmbedding (X Y : Type*) : (X → Y) ↪ Database X Y :=
  ⟨fun H x => some (H x), fun _ _ h => funext fun x => Option.some_injective _ (congrFun h x)⟩

/-- Ordinary truth-table amplitudes, with zero on every table containing blanks. -/
noncomputable def ordinary (v : (X → Y) → E) : Database X Y → E :=
  extend (labelEmbedding X Y) v 0

omit [Nonempty Y] [InnerProductSpace ℝ E] in
theorem ordinary_mass (v : (X → Y) → E) : ∑ D, ‖ordinary v D‖ ^ 2 = ∑ H, ‖v H‖ ^ 2 := by
  let e := labelEmbedding X Y
  have h (D : Database X Y) : ‖ordinary v D‖ ^ 2 = extend e (fun H => ‖v H‖ ^ 2) 0 D := by
    classical
    by_cases hD : D ∈ Set.range e
    · obtain ⟨H,rfl⟩ := hD
      simp [ordinary, e.injective.extend_apply, e]
    · simp [ordinary, e, extend_apply' _ _ _ hD]
  simp_rw [h]
  exact Finset.sum_extend_zero_of_injective _ e.injective (fun _ => mem_univ _)

/-- For a fixed accessible basis amplitude, integrating over the ordinary oracle
or over any partially compressed oracle gives exactly the same squared mass. -/
theorem oracle_marginal (xs : List X) (v : (X → Y) → E) :
    ∑ D, ‖onCells xs (ordinary v) D‖ ^ 2 = ∑ H, ‖v H‖ ^ 2 :=
  (onCells_mass xs _).trans (ordinary_mass _)

/-- Matrix entries of the compression involution in the label-and-blank basis. -/
noncomputable def coeff (a b : Option Y) : ℝ :=
  match a, b with
  | none, none => 0
  | none, some _ => Real.sqrt (Fintype.card Y) * (Fintype.card Y : ℝ)⁻¹
  | some _, none => (Real.sqrt (Fintype.card Y))⁻¹
  | some y, some z => (if y = z then 1 else 0) - (Fintype.card Y : ℝ)⁻¹

omit [Nonempty Y] in
private theorem comp_expansion (v : Cell Y E) (a : Option Y) :
    comp v a = ∑ b, coeff a b • v b := by
  classical
  rw [Fintype.sum_option]
  cases a with
  | none =>
    simp [QueryBound.comp, coeff, Extraction.mean, smul_smul, Finset.smul_sum]
  | some y =>
    simp only [QueryBound.comp, PiLp.toLp_apply, coeff, sub_smul, sum_sub_distrib, ite_smul,
      zero_smul, one_smul, sum_ite_eq, mem_univ, ite_true, ← Finset.smul_sum, Extraction.mean]
    abel

omit [Fintype X] [Nonempty Y] in
/-- The input-coordinate kernel is independent of the rest of the database. -/
theorem cell_expansion (x : X) (v : Database X Y → E) (D : Database X Y) :
    cell x v D = ∑ a, coeff (D x) a • v (update D x a) := comp_expansion _ _

omit [Fintype X] [Nonempty Y] in
/-- Local changes of basis on distinct addresses commute. -/
theorem cell_comm {x j : X} (hxj : x ≠ j) (v : Database X Y → E) :
    cell x (cell j v) = cell j (cell x v) := by
  classical
  funext D
  simp_rw [cell_expansion, Finset.smul_sum, update_of_ne hxj, update_of_ne hxj.symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Function.update_comm hxj, smul_comm]

/-- Applying compression twice restores even a nonphysical cell state. -/
theorem comp_twice (v : Cell Y E) : comp (comp v) = v := by
  let M : ℝ := Fintype.card Y
  let r := Real.sqrt M
  have hM : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have hr : 0 < r := Real.sqrt_pos.mpr hM
  have hm : Extraction.mean (fun y => comp v (some y)) = r⁻¹ • v none := by
    simp only [Extraction.mean, QueryBound.comp, PiLp.toLp_apply, sum_add_distrib, sum_sub_distrib,
      sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    change M⁻¹ • ((∑ y, v (some y)) - (M*M⁻¹) • (∑ y, v (some y)) + (M*r⁻¹) • v none) = _
    rw [mul_inv_cancel₀ hM.ne', one_smul, sub_self, zero_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
  apply PiLp.ext
  intro a
  cases a with
  | none =>
    change r • Extraction.mean (fun y => comp v (some y)) = v none
    rw [hm, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  | some y =>
    change (comp v (some y) - Extraction.mean (fun z => comp v (some z))) + r⁻¹ • comp v none = v (some y)
    rw [hm]
    change ((v (some y) - Extraction.mean (fun z => v (some z))) + r⁻¹ • v none - r⁻¹ • v none)
      + r⁻¹ • (r • Extraction.mean (fun z => v (some z))) = v (some y)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; abel

omit [Fintype X] in
theorem cell_twice (x : X) (v : Database X Y → E) : cell x (cell x v) = v := by
  funext D
  obtain ⟨⟨a,R⟩,rfl⟩ := (Equiv.funSplitAt x (Option Y)).symm.surjective D
  change cell x (cell x v) (put x R a) = _
  simp only [cell_put]
  change comp (comp (WithLp.toLp 2 fun b => v (put x R b))) a = _
  rw [comp_twice]; rfl

/-- A label-controlled map reads only its specified cell. -/
def controlledAt (x : X) (L : Option Y → E →ₗ[ℝ] E) (v : Database X Y → E) (D : Database X Y) :=
  L (D x) (v D)

omit [Fintype X] [Nonempty Y] in
/-- A different cell's transform commutes with the controlled query. -/
theorem cell_controlled {j x : X} (hne : x ≠ j) (L : Option Y → E →ₗ[ℝ] E) (v : Database X Y → E) :
    cell j (controlledAt x L v) = controlledAt x L (cell j v) := by
  funext D
  simp [cell_expansion, controlledAt, update_of_ne hne, map_sum]

omit [Fintype X] [Nonempty Y] in
theorem off_controlled (xs : List X) (x : X) (hx : x ∉ xs) (L : Option Y → E →ₗ[ℝ] E)
    (v : Database X Y → E) : onCells xs (controlledAt x L v) = controlledAt x L (onCells xs v) := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [onCells, ih hx.2, cell_controlled hx.1, onCells]

omit [Fintype X] [Nonempty Y] in
theorem onCells_perm {xs ys : List X} (p : xs.Perm ys) (v : Database X Y → E) :
    onCells xs v = onCells ys v := by
  induction p with
  | nil => rfl
  | cons j _ ih => simp only [onCells, ih]
  | swap a b xs =>
    by_cases hab : a = b
    · simp [hab]
    · exact cell_comm (Ne.symm hab) _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Fintype X] in
/-- Compression on a hidden address conjugates a true query into its
compressed query. All the other hidden addresses commute past that query. -/
theorem on_controlled (xs : List X) (nodup : xs.Nodup) (x : X) (hx : x ∈ xs)
    (L : Option Y → E →ₗ[ℝ] E) (v : Database X Y → E) :
    onCells xs (controlledAt x L v) = cell x (controlledAt x L (cell x (onCells xs v))) := by
  have p := List.perm_cons_erase hx
  rw [onCells_perm p v, onCells_perm p (controlledAt x L v), onCells, onCells,
    cell_twice, off_controlled _ _ (List.Nodup.not_mem_erase nodup)]

omit [Fintype X] [Nonempty Y] in
/-- Any oracle-independent real-linear operation commutes with a change of oracle basis. -/
theorem onCells_map {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (xs : List X) (L : E →ₗ[ℝ] G) (v : Database X Y → E) (D : Database X Y) :
    onCells xs (fun D => L (v D)) D = L (onCells xs v D) := by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih => simp only [onCells, cell_expansion, ih, map_sum, map_smul]

omit [Fintype X] [Nonempty Y] in
/-- A coordinate not included in a change of basis is never mixed with another
value of that coordinate. -/
theorem onCells_zero_fibre (xs : List X) (x : X) (hx : x ∉ xs) (a : Option Y)
    (v : Database X Y → E) (hv : ∀ D, D x = a → v D = 0) (D : Database X Y) (hD : D x = a) :
    onCells xs v D = 0 := by
  induction xs generalizing D with
  | nil => exact hv D hD
  | cons j xs ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [onCells, cell_expansion]
    exact sum_eq_zero fun z _ => by rw [ih hx.2 _ (by simpa [update_of_ne hx.1] using hD), smul_zero]

omit [Nonempty Y] [InnerProductSpace ℝ E] in
theorem ordinary_const (v : E) (D : Database X Y) :
    ordinary (fun _ : X → Y => v) D = if ∀ x, (D x).isSome then v else 0 := by
  classical
  let e := labelEmbedding X Y
  by_cases hd : D ∈ Set.range e
  · obtain ⟨H,rfl⟩ := hd
    rw [ordinary, e.injective.extend_apply]
    simp [e, labelEmbedding]
  · have hn : ¬ ∀ x, (D x).isSome := fun hs => hd
        ⟨fun x => (D x).get (hs x), funext fun x => Option.some_get (hs x)⟩
    rw [ordinary, extend_apply' _ _ _ hd, ite_eq_right hn]; rfl

private theorem cell_const_recorded (x : X) (v : E) (D : Database X Y) (y : Y) (hy : D x = some y) :
    cell x (ordinary (fun _ : X → Y => v)) D = 0 := by
  let k := if ∀ j ≠ x, (D j).isSome then v else 0
  have hb : ordinary (fun _ : X → Y => v) (update D x none) = 0 := by
    rw [ordinary_const, ite_eq_right]; intro h; simpa using h x
  have hs (z : Y) : ordinary (fun _ : X → Y => v) (update D x (some z)) = k := by
    rw [ordinary_const]
    change ite _ v 0 = ite _ v 0
    congr 1
    apply propext
    constructor
    · intro h j hj; simpa [update_of_ne hj] using h j
    · intro h j; by_cases hj : j = x
      · subst j; simp
      · simpa [update_of_ne hj] using h j hj
  rw [cell_expansion, hy, Fintype.sum_option, hb, smul_zero, zero_add]
  have hcard : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [hs, coeff, sub_smul, sum_sub_distrib, ite_smul, zero_smul, one_smul, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- A constant prefix produces blanks on every compressed address. -/
theorem constant_recorded_zero (xs : List X) (nodup : xs.Nodup) (x : X) (hx : x ∈ xs)
    (v : E) (D : Database X Y) (y : Y) (hy : D x = some y) :
    onCells xs (ordinary (fun _ : X → Y => v)) D = 0 := by
  have p : xs.Perm (xs.erase x ++ [x]) := (List.perm_cons_erase hx).trans (List.perm_append_singleton _ _).symm
  rw [onCells_perm p]
  have app (as bs : List X) (g : Database X Y → E) : onCells (as++bs) g = onCells as (onCells bs g) := by
    induction as with | nil => rfl | cons a as ih => simp only [List.cons_append, onCells, ih]
  rw [app]
  apply onCells_zero_fibre (xs.erase x) x (List.Nodup.not_mem_erase nodup) (some y) _ _ D hy
  exact fun D hD => cell_const_recorded x v D y hD

/-- Embed an ordinary-oracle state and change its basis on `xs`. -/
noncomputable def encode (xs : List X) (v : (X → Y) → E) : Database X Y → E := onCells xs (ordinary v)

omit [Nonempty Y] in
private theorem ordinary_map {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (L : E →ₗ[ℝ] G) (v : (X → Y) → E) : ordinary (fun H => L (v H)) = fun D => L (ordinary v D) := by
  funext D
  let e := labelEmbedding X Y
  by_cases hd : D ∈ Set.range e
  · obtain ⟨H,rfl⟩ := hd
    change extend e (fun H => L (v H)) (0 : Database X Y → G) (e H) = L (extend e v 0 (e H))
    simp only [e.injective.extend_apply]
  · change extend e (fun H => L (v H)) (0 : Database X Y → G) D = L (extend e v 0 D)
    rw [extend_apply' _ _ _ hd, extend_apply' _ _ _ hd]; exact (map_zero L).symm

omit [Nonempty Y] in
theorem encode_map {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (xs : List X) (L : E →ₗ[ℝ] G) (v : (X → Y) → E) (D : Database X Y) :
    encode xs (fun H => L (v H)) D = L (encode xs v D) := by
  rw [encode, ordinary_map, onCells_map]; rfl

omit [Nonempty Y] in
/-- Embedding truth tables commutes with reading an address in the label basis. -/
theorem ordinary_controlled (x : X) (L : Option Y → E →ₗ[ℝ] E) (v : (X → Y) → E) :
    ordinary (fun H => L (some (H x)) (v H)) = controlledAt x L (ordinary v) := by
  funext D
  let e := labelEmbedding X Y
  by_cases hd : D ∈ Set.range e
  · obtain ⟨H,rfl⟩ := hd
    change extend e (fun H => L (some (H x)) (v H)) (0 : Database X Y → E) (e H) = L (some (H x)) (extend e v 0 (e H))
    simp only [e.injective.extend_apply]
  · change extend e (fun H => L (some (H x)) (v H)) (0 : Database X Y → E) D = L (D x) (extend e v 0 D)
    rw [extend_apply' _ _ _ hd, extend_apply' _ _ _ hd]; exact (map_zero _).symm

end Collision.PartialCompression