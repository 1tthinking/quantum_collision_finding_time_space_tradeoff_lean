module

public import Collision.CubeRootVisibleBase
import Mathlib.Tactic

/-! # Lifting a sliced correction to the physical table columns

Fixing the visible part of a dummy column identifies it bijectively
with the tables in the chosen visible assignment. The lifted operator
acts separately on each such fiber. Averaging the visible assignment
then returns the original sum over all tables.
-/

@[expose] public section
namespace Collision.CubeRoot.Physical
open Matrix Finset LocalFit PartialCompression
open scoped BigOperators Classical
noncomputable section

variable {N d k t b : ℕ} (F : Fin N → Bool)
    (R : SliceMaps N k t) (G : Table N) (y : Fin N)

theorem visible_join (H : Table N) : visible F (joinTable F G H) = visible F G := by
  funext i
  cases h : F i <;> simp [visible,Records.outside,joinTable,h]

private theorem join_join {H C : Table N} (h : visible F H = visible F C) :
    joinTable F C (joinTable F G H) = H := by
  funext i
  have e := congrFun h i
  cases hi : F i
  · simp [visible,Records.outside,hi] at e
    simp [joinTable,hi,e]
  · simp [joinTable,hi]

def joined (a : Index N k t) : Index N k t := (joinTable F G a.1,a.2)

private theorem joined_joined (C : Table N) (a : Index N k t) (h : visible F a.1 = visible F C) :
    joined F C (joined F G a) = a := Prod.ext (join_join F G h) rfl

/-- Exchange the visible part of every column in one fiber. -/
theorem sum_visible {E : Type} [AddCommMonoid E] (C : Table N)
    (f g : Index N k t → E)
    (h : ∀ a, visible F a.1 = visible F C → f a = g (joined F G a)) :
    (∑ a : Index N k t with visible F a.1 = visible F C, f a) =
      ∑ a : Index N k t with visible F a.1 = visible F G, g a := by
  refine sum_bij' (fun a _ => joined F G a) (fun a _ => joined F C a)
    (fun a _ => mem_filter.mpr ⟨mem_univ _, visible_join F G a.1⟩)
    (fun a _ => mem_filter.mpr ⟨mem_univ _, visible_join F C a.1⟩) ?_ ?_ ?_
  · exact fun a ha => joined_joined F G C a (mem_filter.mp ha).2
  · exact fun a ha => joined_joined F C G a (mem_filter.mp ha).2
  · exact fun a ha => h a (mem_filter.mp ha).2

private def carry (C : Table N) (x : Index N k t → ℂ) (a : Index N k t) :=
  if visible F a.1 = visible F G then x (joined F C a) else 0

private theorem carry_mass (C : Table N) (x : Index N k t → ℂ) :
    mass (carry F G C x) = ∑ a : Index N k t with visible F a.1 = visible F C, ‖x a‖^2 := by
  symm
  have h (a : Index N k t) : ‖carry F G C x a‖^2 =
      if visible F a.1 = visible F G then ‖x (joined F C a)‖^2 else 0 := by
    by_cases he : visible F a.1 = visible F G <;> simp [carry,he]
  simp only [mass,h,← sum_filter]
  exact sum_visible F G C _ _ fun a ha => by rw [joined_joined F G C a ha]

private theorem vecMul_lift (C : Table N) (x : Index N k t → ℂ) (i : Fin N)
    (a : Index N k t) (ha : visible F a.1 = visible F C) :
    (x ᵥ* lift F R G y i) a = (carry F G C x ᵥ* R (visible F G) y i) (joined F G a) := by
  simp only [Matrix.vecMul, dotProduct, lift, Matrix.of_apply, ha, carry, mul_ite, ite_mul,
    zero_mul, mul_zero, ← sum_filter]
  exact sum_visible F G C _ _ fun j hj => by rw [joined_joined F G C j hj]; rfl

private theorem lift_cap {α : Type} [Fintype α] (f : α → Fin N) {u : ℝ}
    (h : ∀ x, ∑ a, mass (x ᵥ* R (visible F G) y (f a)) ≤ u * mass x)
    (x : Index N k t → ℂ) :
    ∑ a, mass (x ᵥ* lift F R G y (f a)) ≤ u * mass x := by
  let cost (z : Database (Fin N) (Fin N)) (v : Index N k t → ℂ) :=
    ∑ a : Index N k t with visible F a.1 = z, ‖v a‖^2
  have total (v : Index N k t → ℂ) : mass v = ∑ z, cost z v :=
    (sum_fiberwise univ (fun a : Index N k t => visible F a.1) (fun a => ‖v a‖^2)).symm
  simp only [total]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : ∃ C, visible F C = z
  · obtain ⟨C,rfl⟩ := hz
    have hu := h (carry F G C x)
    rw [carry_mass] at hu
    apply le_trans _ hu
    refine sum_le_sum fun a _ => ?_
    unfold cost mass
    rw [sum_visible F G C _ (fun w => ‖(carry F G C x ᵥ* R (visible F G) y (f a)) w‖^2)
      (fun w hw => by rw [vecMul_lift F R G y C x (f a) w hw])]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  · have h0 (v : Index N k t → ℂ) : cost z v = 0 :=
      sum_eq_zero (fun a ha => (hz ⟨a.1,(mem_filter.mp ha).2⟩).elim)
    simp [h0]

theorem lift_joint {u : ℝ} (h : RightCap (R (visible F G) y) u) :
    RightCap (lift F R G y) u := lift_cap F R G y id h

theorem lift_single {u : ℝ} (h : SingleCap (R (visible F G) y) u) :
    SingleCap (lift F R G y) u := by
  intro i x
  simpa using lift_cap F R G y (fun _ : Unit => i) (u := u)
    (fun v => by simpa using h i v) x


private theorem merge_mean (f : Table N → ℝ) :
    (𝔼 G : Table N, ∑ H, f (joinTable F G H)) = ∑ H, f H := by
  let swap (a : Table N × Table N) := (joinTable F a.1 a.2, joinTable F a.2 a.1)
  have hinv : Function.Involutive swap := by
    intro a
    apply Prod.ext <;> funext i <;> cases hi : F i <;> simp [swap,joinTable,hi]
  let e : Table N × Table N ≃ Table N × Table N := ⟨swap,swap,hinv,hinv⟩
  have he := e.sum_comp (fun a => f a.1)
  simp only [Fintype.sum_prod_type, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum] at he
  change (∑ G, ∑ H, f (joinTable F G H)) = (Fintype.card (Table N) : ℝ) * ∑ H, f H at he
  let : Nonempty (Table N) := ⟨id⟩
  rw [Fintype.expect_eq_sum_div_card, he, mul_div_cancel_left₀ _ (by positivity)]

/-- A visible block need only agree on columns with the prescribed visible
assignment. The extra columns on the right contribute nonnegative mass. -/
theorem visible_mean_le (A : Table N → PlainMessage N d k t b)
    (B : Database (Fin N) (Fin N) → PlainMessage N d k t b)
    (h : ∀ G r a, A G r a = B (visible F G) r (joined F G a)) :
    (𝔼 G, hs (A G)) ≤ ∑ z, hs (B z) := by
  have he (G : Table N) (r : WorkRow d k b) (H : Table N) (u : Hist k t) :
      A G r (H,u) = B (visible F (joinTable F G H)) r (joinTable F G H,u) := by
    rw [visible_join]
    exact h G r (H,u)
  simp only [hs, mass, Fintype.sum_prod_type, he]
  rw [expect_sum_comm, sum_comm (s := (univ : Finset (Database (Fin N) (Fin N))))]
  refine sum_le_sum fun r _ => ?_
  rw [merge_mean F (fun H => ∑ u, ‖B (visible F H) r (H,u)‖^2), sum_comm
    (s := (univ : Finset (Database (Fin N) (Fin N))))]
  refine sum_le_sum fun H _ => ?_
  exact single_le_sum (f := fun z => ∑ u, ‖B z r (H,u)‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ (visible F H))

section Matrices
variable (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (F : Fin N → Bool) (R : SliceMaps N k t) (y : Fin N)

theorem lift_mul (G : Table N) (i : Fin N) (r : WorkRow d k b) (a : Index N k t) :
    (plainX L D init P (F,G,y) * lift F R G y i) r a =
      (slice F (visible F G) (base L D init P) * R (visible F G) y i) r (joined F G a) := by
  simp only [Matrix.mul_apply, lift, Matrix.of_apply, slice, restrictColumns, mul_ite, ite_mul,
    zero_mul, mul_zero, ← sum_filter]
  exact sum_visible F G a.1 _ _ fun j _ => rfl

theorem lift_record :
    (𝔼 G, ∑ i, hs (plainTarget L D init P (F,G,y) i -
      plainX L D init P (F,G,y) * lift F R G y i)) ≤
      ∑ z, ∑ i, hs (slice F z (centered L D init P F y i) -
        slice F z (base L D init P) * R z y i) := by
  rw [expect_sum_comm, sum_comm (s := (univ : Finset (Database (Fin N) (Fin N))))]
  refine sum_le_sum fun i _ => visible_mean_le F _ _ ?_
  intro G r a
  rw [Matrix.sub_apply, Matrix.sub_apply, lift_mul L D init P F R y G i r a]
  congr 1
  simp only [slice,restrictColumns,Matrix.of_apply,joined,visible_join,ite_true]
  rfl

theorem lift_tag :
    (𝔼 G, ∑ i, hs (Projectors.P (plainSector D P (F,G,y)) readAddr
      (plainWrong D P (F,G,y)) i (plainX L D init P (F,G,y) * lift F R G y i))) ≤
      ∑ z, ∑ i, hs (Projectors.P (fullSector D P F) readAddr
        (fullWrong D P y) i (slice F z (base L D init P) * R z y i)) := by
  rw [expect_sum_comm, sum_comm (s := (univ : Finset (Database (Fin N) (Fin N))))]
  refine sum_le_sum fun i _ => visible_mean_le F _ _ ?_
  intro G r a
  rw [Projectors.P_apply, Projectors.P_apply, lift_mul L D init P F R y G i r a]
  rfl

end Matrices

/-- The two sliced estimates supply the decoder on the actual resampling
columns. No multiplicative cost depends on the number of visible bits. -/
theorem decodes_of_slice (L : Block N d k t) (D : Block N d k b) (init : Fin k → Fin d → ℂ)
    (P : IntervalBasis D) (ε : ℝ) (T : ℕ)
    (h : ∀ F U : Fin N → Bool, ∃ R : SliceMaps N k t,
      (∀ z y, RightCap (R z y) (3 * ε⁻¹^2 * (ε^3*T))) ∧
      (∀ z y, SingleCap (R z y) (3 * ε⁻¹^2)) ∧
      (∑ z, 𝔼 y, ∑ i, hs (slice F z (centered L D init P F y i) -
        slice F z (base L D init P) * R z y i)) ≤ 2 * recordCharge L D init P ε T F U ∧
      (∑ z, 𝔼 y, ∑ i, hs (Projectors.P (fullSector D P F) readAddr
        (fullWrong D P y) i (slice F z (base L D init P) * R z y i))) ≤
        2 * tagCharge L D init P ε T F U) :
    Decodes L D init P ε T := by
  intro F U
  obtain ⟨R,hj,hs',hf,ht⟩ := h F U
  refine ⟨lift F R,fun G y => lift_joint F R G y (hj _ y),
    fun G y => lift_single F R G y (hs' _ y), ?_, ?_⟩
  · rw [expect_comm]
    apply (expect_le_expect fun y _ => lift_record L D init P F R y).trans
    rw [expect_sum_comm]
    exact hf
  · rw [expect_comm]
    apply (expect_le_expect fun y _ => lift_tag L D init P F R y).trans
    rw [expect_sum_comm]
    exact ht

end
end Collision.CubeRoot.Physical
