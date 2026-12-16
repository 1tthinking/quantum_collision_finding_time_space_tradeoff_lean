module

public import Collision.PartialCompression
public import Collision.Variance
public import Collision.Cross

/-! # Tests of a hidden label in the centered prefix (equation (5.8))

On the nonblank part of a compressed cell the amplitude is the centered truth-table
amplitude. A test that reads that label and the visible oracle commutes through all
other hidden cells. This identifies its squared norm on both representations. -/

@[expose] public section
namespace Collision.PartialCompression
open Function Finset QueryBound
open scoped BigOperators
noncomputable section
variable {X Y E W : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Center a function at a single address, averaging over a uniform replacement. -/
def centered (j : X) (f : (X → Y) → E) (H : X → Y) : E :=
  f H - Extraction.mean (fun z => f (update H j z))

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem embed_update (H : X → Y) (j : X) (z : Y) :
    update (labelEmbedding X Y H) j (some z) = labelEmbedding X Y (update H j z) := by
  funext k
  change update (fun i => some (H i)) j (some z) k = some (update H j z k)
  by_cases h : k=j <;> simp [h, update_of_ne]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [InnerProductSpace ℝ E] in
private theorem ordinary_label (f : (X → Y) → E) (H : X → Y) : ordinary f (labelEmbedding X Y H) = f H := by
  exact (labelEmbedding X Y).injective.extend_apply ..

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [InnerProductSpace ℝ E] in
private theorem ordinary_off (f : (X → Y) → E) (D : Database X Y) (hD : D ∉ Set.range (labelEmbedding X Y)) :
    ordinary f D = 0 := extend_apply' _ _ _ hD

omit [Fintype X] [Nonempty Y] in
private theorem ordinary_centered (j : X) (f : (X → Y) → E) (D : Database X Y) (hD : (D j).isSome) :
    cell j (ordinary f) D = ordinary (centered j f) D := by
  classical
  by_cases h : D ∈ Set.range (labelEmbedding X Y)
  · obtain ⟨H,rfl⟩ := h
    have hb : update (labelEmbedding X Y H) j none ∉ Set.range (labelEmbedding X Y) := by
      rintro ⟨G,he⟩
      have := congrFun he j
      simp [labelEmbedding] at this
    change (ordinary f (update (labelEmbedding X Y H) j (some (H j))) - Extraction.mean
      (fun z => ordinary f (update (labelEmbedding X Y H) j (some z)))) +
      (√(Fintype.card Y:ℝ))⁻¹ • ordinary f (update (labelEmbedding X Y H) j none) = _
    simp [embed_update, ordinary_label, ordinary_off f _ hb, centered]
  · obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hD
    have hz (a : Option Y) : update D j a ∉ Set.range (labelEmbedding X Y) := by
      rintro ⟨G,he⟩
      apply h
      refine ⟨update G j y, ?_⟩
      rw [← embed_update, he, update_idem, ← hy, update_eq_self]
    rw [cell_expansion, ordinary_off _ _ h]
    exact sum_eq_zero (fun a _ => by rw [ordinary_off _ _ (hz a), smul_zero])

omit [Fintype X] [Nonempty Y] in
private theorem onCells_append (xs ys : List X) (v : Database X Y → E) :
    onCells (xs++ys) v = onCells xs (onCells ys v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [onCells, ih]

omit [Fintype X] [Nonempty Y] in
private theorem controlled_commutes (xs : List X) (A : Database X Y → E →ₗ[ℝ] W)
    (hA : ∀ x ∈ xs, ∀ D a, A (update D x a) = A D) (v : Database X Y → E) :
    onCells xs (fun D => A D (v D)) = fun D => A D (onCells xs v D) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    funext D
    simp only [onCells, cell_expansion, ih (fun k hk => hA k (List.mem_cons_of_mem _ hk)),
      hA x (List.mem_cons_self ..), map_sum, map_smul]

/-- A label-dependent test can be evaluated after partially compressing the entire
hidden set. The test must vanish on a blank at `j`. -/
theorem centered_test (xs : List X) (nd : xs.Nodup) (j : X) (hj : j ∈ xs)
    (A : Database X Y → E →ₗ[ℝ] W) (blank : ∀ D, D j = none → A D = 0)
    (outside : ∀ k ∈ xs, k ≠ j → ∀ D a, A (update D k a) = A D) (f : (X → Y) → E) :
    (∑ H, ‖A (labelEmbedding X Y H) (centered j f H)‖^2) =
    ∑ D, ‖A D (onCells xs (ordinary f) D)‖^2 := by
  classical
  let rest := xs.erase j
  have perm : xs.Perm (rest ++ [j]) := (List.perm_cons_erase hj).trans (List.perm_append_singleton j rest).symm
  have hcomm : ∀ k ∈ rest, ∀ D a, A (update D k a) = A D := by
    intro k hk
    exact outside k (List.mem_of_mem_erase hk) (fun e => List.Nodup.not_mem_erase nd (e ▸ hk))
  let g (H : X → Y) := A (labelEmbedding X Y H) (centered j f H)
  have hloc (D : Database X Y) : A D (cell j (ordinary f) D) = ordinary g D := by
    cases hd : D j with
    | none =>
      have hr : D ∉ Set.range (labelEmbedding X Y) := by rintro ⟨H,rfl⟩; simp [labelEmbedding] at hd
      rw [blank D hd, ordinary_off _ _ hr, LinearMap.zero_apply]
    | some y =>
      rw [ordinary_centered j f D (by simp [hd])]
      by_cases hr : D ∈ Set.range (labelEmbedding X Y)
      · obtain ⟨H,rfl⟩ := hr; simp [ordinary_label, g]
      · simp [ordinary_off _ _ hr]
  rw [onCells_perm perm, onCells_append]
  change _ = ∑ D, ‖A D (onCells rest (cell j (ordinary f)) D)‖^2
  calc _ = ∑ D, ‖ordinary g D‖^2 := (ordinary_mass g).symm
       _ = ∑ D, ‖onCells rest (fun D => A D (cell j (ordinary f) D)) D‖^2 := by
             simp only [hloc, onCells_mass]
       _ = _ := by rw [controlled_commutes rest A hcomm]

end
end Collision.PartialCompression
