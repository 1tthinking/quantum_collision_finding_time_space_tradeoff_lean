module

public import Collision.Progress
public import Collision.Variance

/-! # Centered collision progress
At a pair of distinct addresses, first remove both conditional means, then evaluate
on a common fresh label. Half the ordered sum counts each unordered pair once. -/

@[expose] public section
namespace Collision
open Function Finset
open scoped BigOperators
noncomputable section

def AddressPair.swap {X : Type*} (p : AddressPair X) : AddressPair X :=
  ⟨p.right, p.left, p.distinct.symm⟩

variable {X Y : Type} [DecidableEq X] [Fintype Y]

def diagDiff (f : (X → Y) → ℂ) (p : AddressPair X) (H : X → Y) (z : Y) : ℂ :=
  Degree.center p.left (Degree.center p.right f) (update (update H p.left z) p.right z)

theorem diagDiff_swap (f : (X → Y) → ℂ) (p : AddressPair X) (H : X → Y) (z : Y) :
    diagDiff f p.swap H z = diagDiff f p H z := by
  simp only [diagDiff, AddressPair.swap, Degree.center_comm p.right p.left,
    update_comm p.distinct.symm]

variable [Fintype X] {Q B R I : Type} [Fintype Q] [Fintype B] [Fintype R] [Fintype I]

def diagMoment (ψ : (X → Y) → R → ℂ) : ℝ :=
  (∑ r, ∑ p : AddressPair X, 𝔼 H, 𝔼 z, ‖diagDiff (fun G => ψ G r) p H z‖ ^ 2) / 2

theorem diagMoment_eq (ψ : (X → Y) → R → ℂ) :
    diagMoment ψ =
    (∑ p : AddressPair X, 𝔼 H, 𝔼 z, ∑ r, ‖diagDiff (fun G => ψ G r) p H z‖ ^ 2) / 2 := by
  unfold diagMoment
  rw [sum_comm]
  simp_rw [expect_sum_comm]

theorem diagMoment_nonneg (ψ : (X → Y) → R → ℂ) : 0 ≤ diagMoment ψ :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _) (by norm_num)

def Circuit.diagMoment {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) : ℝ :=
  Collision.diagMoment (fun H (p : History B t × Q) => P.run init H p.1 p.2)

def Circuit.diagonal {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) : ℝ :=
  √(P.diagMoment init)

theorem Circuit.diagMoment_nonneg {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    0 ≤ P.diagMoment init := Collision.diagMoment_nonneg _

theorem Circuit.diagonal_nonneg {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    0 ≤ P.diagonal init := Real.sqrt_nonneg _

theorem Circuit.diagonal_sq {t : ℕ} (P : Circuit X Y Q B t) (init : B → Q → ℂ) :
    P.diagonal init ^ 2 = P.diagMoment init := Real.sq_sqrt (P.diagMoment_nonneg _)


omit [Fintype X] [Fintype Q] in
/-- Center all amplitudes simultaneously at one address. -/
def centerVec (f : (X → Y) → Q → ℂ) (i : X) (H : X → Y) : Q → ℂ :=
  f H - 𝔼 a, f (update H i a)

omit [Fintype X] [Fintype Q] in
theorem centerVec_apply (f : (X → Y) → Q → ℂ) (i : X) (H : X → Y) (q : Q) :
    centerVec f i H q = Degree.center i (fun G => f G q) H := by
  simp [centerVec, Degree.center, Degree.average]

omit [Fintype X] [Fintype Q] in
/-- Vector version of the centered diagonal coefficient. -/
def diagVec (f : (X → Y) → Q → ℂ) (p : AddressPair X) (H : X → Y) (z : Y) : Q → ℂ :=
  centerVec (centerVec f p.right) p.left (update (update H p.left z) p.right z)

omit [Fintype X] [Fintype Q] in
theorem diagVec_apply (f : (X → Y) → Q → ℂ) (p : AddressPair X) (H : X → Y) (z : Y) (q : Q) :
    diagVec f p H z q = diagDiff (fun G => f G q) p H z := by
  simp only [diagVec, centerVec_apply, diagDiff]

omit [Fintype X] [Fintype Q] [Fintype R] in
theorem centerVec_map (L : (Q → ℂ) →ₗ[ℂ] (R → ℂ)) (f : (X → Y) → Q → ℂ) (i : X) :
    centerVec (fun G => L (f G)) i = fun H => L (centerVec f i H) := by
  funext H
  unfold centerVec
  rw [map_sub]
  exact congrArg (L (f H) - ·)
    (map_expect (L.restrictScalars ℚ≥0) (fun a => f (update H i a)) univ).symm

omit [Fintype X] [Fintype Q] [Fintype R] in
theorem diagVec_map (L : (Q → ℂ) →ₗ[ℂ] (R → ℂ)) (f : (X → Y) → Q → ℂ) (p : AddressPair X)
    (H : X → Y) (z : Y) :
    diagVec (fun G => L (f G)) p H z = L (diagVec f p H z) := by
  simp only [diagVec, centerVec_map]

/-- A fixed final instrument cannot increase centered progress. -/
theorem diagMoment_instrument (K : Instrument Q R B) (ψ : (X → Y) → I → Q → ℂ) :
    diagMoment (fun H (p : R × (I × B)) => K.map p.2.2 (ψ H p.2.1) p.1) ≤
    diagMoment (fun H (p : I × Q) => ψ H p.1 p.2) := by
  rw [diagMoment_eq, diagMoment_eq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine sum_le_sum fun p _ => expect_le_expect fun H _ => expect_le_expect fun z _ => ?_
  let v (i : I) := diagVec (fun G => ψ G i) p H z
  have he (r : R) (i : I) (b : B) :
      diagDiff (fun G => K.map b (ψ G i) r) p H z = K.map b (v i) r := by
    rw [← diagVec_apply (fun G => K.map b (ψ G i)), diagVec_map]
  simp only [Fintype.sum_prod_type, he]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  simpa only [v, mass, diagVec_apply] using K.trace_le (v i)

end
end Collision
