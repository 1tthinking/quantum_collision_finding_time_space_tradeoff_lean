module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Mathlib.Logic.Equiv.Prod

/-! Uniform finite oracles, coordinate resampling, and two-address reports. -/

@[expose] public section

namespace Collision

open scoped BigOperators
open Function Finset

/-- Distinctness is part of a valid report. Invalid reports may be counted as failures. -/
structure AddressPair (X : Type*) where
  left : X
  right : X
  distinct : left ≠ right
  deriving DecidableEq

instance {X : Type*} [Fintype X] [DecidableEq X] : Fintype (AddressPair X) :=
  Fintype.ofEquiv {p : X × X // p.1 ≠ p.2}
    ⟨fun p => ⟨p.1.1, p.1.2, p.2⟩, fun p => ⟨(p.left, p.right), p.distinct⟩,
      fun _ => rfl, fun _ => rfl⟩

/-- A claw is a collision across the two summands of a tagged query register. -/
def clawPair {L R : Type*} (p : L × R) : AddressPair (L ⊕ R) :=
  ⟨.inl p.1, .inr p.2, Sum.inl_ne_inr⟩

variable {X Y R : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype R]

private theorem expect_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a, b) := by
  simpa only [univ_product_univ] using expect_product univ univ f

omit [DecidableEq Y] in
/-- A fresh uniform value can replace any entry of a uniform random table. -/
theorem resample (i : X) (f : (X → Y) → ℝ) :
    (𝔼 H, 𝔼 z, f (update H i z)) = 𝔼 H, f H := by
  let swap : (X → Y) × Y ≃ (X → Y) × Y :=
    ⟨fun (H,z) => (update H i z, H i), fun (H,z) => (update H i z, H i),
      by rintro ⟨H,z⟩; simp, by rintro ⟨H,z⟩; simp⟩
  calc
    _ = 𝔼 p : (X → Y) × Y, f (update p.1 i p.2) := (expect_prod _).symm
    _ = 𝔼 p : (X → Y) × Y, f p.1 := Fintype.expect_equiv swap _ _ fun _ => rfl
    _ = _ := by rw [expect_prod]; simp_rw [Fintype.expect_const]

/-- Forcing the reported pair to a common fresh label gives exactly the uniform
oracle conditioned on that pair colliding. The unconditioned event has weight `1/M`. -/
theorem forceEquality (q : AddressPair X) (f : (X → Y) → ℝ) :
    (𝔼 H, if H q.left = H q.right then f H else 0) =
      (𝔼 H, 𝔼 z, f (update (update H q.left z) q.right z)) / Fintype.card Y := by
  have slice (H : X → Y) :
      (𝔼 z, if (update H q.right z) q.left = (update H q.right z) q.right
        then f (update H q.right z) else 0) = f (update H q.right (H q.left)) / Fintype.card Y := by
    simp only [update_of_ne q.distinct, update_self, Fintype.expect_eq_sum_div_card,
      sum_ite_eq, mem_univ, ite_true]
  calc
    _ = 𝔼 H, 𝔼 z, if (update H q.right z) q.left = (update H q.right z) q.right
          then f (update H q.right z) else 0 :=
      (resample q.right (fun H : X → Y => if H q.left = H q.right then f H else 0)).symm
    _ = (𝔼 H, f (update H q.right (H q.left))) / Fintype.card Y := by
      simp_rw [slice]; rw [expect_div]
    _ = _ := by
      congr 1
      simpa only [update_self] using
        (resample q.left (fun H => f (update H q.right (H q.left)))).symm

/-- Average success of a report distribution `p` for a uniform random oracle. -/
noncomputable def success (pair : R → AddressPair X) (p : (X → Y) → R → ℝ) : ℝ :=
  𝔼 H, ∑ r, if H (pair r).left = H (pair r).right then p H r else 0

theorem success_le_one (pair : R → AddressPair X) (p : (X → Y) → R → ℝ)
    (hn : ∀ H r, 0 ≤ p H r) (hp : ∀ H, ∑ r, p H r ≤ 1) : success pair p ≤ 1 := by
  apply expect_le univ_nonempty
  intro H _
  exact (sum_le_sum fun r _ => by split <;> simp [hn]).trans (hp H)

/-- A report independent of the oracle succeeds with probability `1/M` times
its probability of producing a valid pair. This includes randomized readout. -/
theorem success_independent (pair : R → AddressPair X) (p : R → ℝ) :
    success (Y := Y) pair (fun _ => p) = (∑ r, p r) / Fintype.card Y := by
  unfold success
  rw [expect_sum_comm]
  simp_rw [forceEquality _ (fun _ => _), Fintype.expect_const]
  exact Finset.sum_div .. |>.symm

omit [DecidableEq Y] [Nonempty Y] in
/-- Splitting a uniform table on a disjoint union yields two independent uniform tables. -/
theorem taggedOracle {L U : Type*} [Fintype L] [Fintype U] [DecidableEq L] [DecidableEq U]
    (f : (L ⊕ U → Y) → ℝ) :
    (𝔼 H, f H) = 𝔼 F : L → Y, 𝔼 G : U → Y, f (Sum.elim F G) := by
  calc
    _ = 𝔼 p : (L → Y) × (U → Y), f (Sum.elim p.1 p.2) :=
      Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow L U Y) _ _ fun H => by
        congr 1; funext x; cases x <;> rfl
    _ = _ := expect_prod _

end Collision
