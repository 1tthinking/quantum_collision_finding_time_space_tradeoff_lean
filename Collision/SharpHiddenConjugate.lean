module

public import Collision.SharpHiddenWarp
import Mathlib.Tactic

/-! # Conjugating a physical query by one-cell refreshes -/

@[expose] public section
namespace Collision.HiddenLift
open Function Finset Circuit
open scoped BigOperators
noncomputable section

variable {I X Y Q : Type} [Fintype I] [Fintype X] [DecidableEq X]
  [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype Q]
  {ρ m : ℝ} {w : I → Y → ℝ}

private theorem rowMass (v : Y → ℝ) (hv : 0 < 𝔼 y, v y) (z : ℂ) (x : Y) :
    (∑ a, entry v z x a) = 1 := by
  let μ := 𝔼 y, v y
  have hn : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hμ : (μ:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h : ∑ a, (v a:ℂ) = (μ:ℂ)*Fintype.card Y := by
    have h' : ∑ a, v a = μ * Fintype.card Y := by
      rw [show μ = 𝔼 y, v y from rfl, Fintype.expect_eq_sum_div_card]
      exact (div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)).symm
    exact_mod_cast h'
  simp only [entry, sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, h,
    sum_ite_eq, mem_univ, ite_true, mul_one]
  change Complex.exp ((μ:ℂ) * z) + (1 - Complex.exp ((μ:ℂ) * z)) *
    (μ * (Fintype.card Y : ℂ)) / (μ * (Fintype.card Y : ℂ)) = 1
  field_simp
  ring

theorem refreshConst (v : Y → ℝ) (hv : 0 < 𝔼 y, v y) (z c : ℂ) (G : X → Y) :
    refresh v z (fun _ => c) G = c := by
  unfold refresh
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i a => entry v z (G i) a)]
  simp [rowMass v hv]

private theorem entryInv (v : Y → ℝ) (hv : 0 < 𝔼 y, v y) (z : ℂ) (x y : Y) :
    ∑ a, entry v (-z) x a * entry v z a y = if x=y then 1 else 0 := by
  conv_lhs => arg 2; ext a; rhs; unfold entry
  simp only [mul_add, sum_add_distrib]
  rw [← Finset.sum_mul, rowMass _ hv]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, entry, mul_neg,
    Complex.exp_neg]
  have h := Complex.exp_ne_zero ((((𝔼 y, v y):ℝ):ℂ)*z)
  have h' : ((((𝔼 y, v y):ℝ):ℂ)) ≠ 0 := by exact_mod_cast hv.ne'
  have hn : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs <;> field_simp <;> ring

private theorem refreshUndo (v : Y → ℝ) (hv : 0 < 𝔼 y, v y) (z : ℂ)
    (f : (X → Y) → ℂ) (G : X → Y) (x : X) :
    (∑ y, entry v (-z) (G x) y * refresh v z f (update G x y)) =
      ∑ H, (if G x = H x then 1 else 0) *
        (∏ j ∈ univ.erase x, entry v z (G j) (H j)) * f H := by
  simp only [refresh, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  have hp (y : Y) :
      (∏ j, entry v z (update G x y j) (H j)) =
      entry v z y (H x) * (∏ j ∈ univ.erase x, entry v z (G j) (H j)) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ x), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp only [hp, ← mul_assoc, ← Finset.sum_mul, entryInv v hv]

omit [Fintype Q] in
/-- The outer forward and inner reverse refreshes only act at the current
query address. All remaining cells see exactly the original product kernel. -/
private theorem refreshQuery (v : Y → ℝ) (hv : 0 < 𝔼 y, v y) (z : ℂ)
    (f : (X → Y) → Q → ℂ) (G : X → Y) (O : Query X Y Q) (q : Q) (x : X)
    (hq : O.address q = some x) :
    (∑ a, entry v z (G x) a * ∑ y, entry v (-z) a y *
       refresh v z (fun H => f H ((O.shift a).symm q)) (update G x y)) =
    refresh v z (fun H => f H ((O.perm H).symm q)) G := by
  have hsingle (a : Y) :
      (∑ y, entry v (-z) a y *
        refresh v z (fun H => f H ((O.shift a).symm q)) (update G x y)) =
      ∑ H, (if a = H x then 1 else 0) *
        (∏ j ∈ univ.erase x, entry v z (G j) (H j)) * f H ((O.shift a).symm q) := by
    have hh := refreshUndo v hv z (fun H => f H ((O.shift a).symm q)) (update G x a) x
    have he (H : X → Y) :
        (∏ j ∈ univ.erase x, entry v z (update G x a j) (H j)) =
        ∏ j ∈ univ.erase x, entry v z (G j) (H j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
    simpa only [update_self, update_idem, he] using hh
  simp only [hsingle, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun H _ => ?_
  rw [← Finset.mul_prod_erase _ (fun j => entry v z (G j) (H j)) (mem_univ x)]
  simp [ite_mul, mul_ite, Query.perm, hq, mul_assoc]

namespace CellLift

/-- A separate one-cell change of basis on each active address sector. -/
def across (C : CellLift w ρ m) (O : Query X Y Q) (z : ℂ)
    (f : (X → Y) → Q → Feature I) (G : X → Y) (q : Q) : Feature I :=
  match O.address q with
  | none => f G q
  | some x => C.warp z (fun y => f (update G x y) q) (G x)

def gate (C : CellLift w ρ m) (O : Query X Y Q) (z : ℂ)
    (f : (X → Y) → Q → Feature I) :=
  C.across O z (fun G q => C.across O (-z) f G ((O.perm G).symm q))

omit [Fintype Q] in
theorem gate_read (C : CellLift w ρ m) (hv : ∀ i, 0 < 𝔼 y, w i y)
    (O : Query X Y Q) (z : ℂ) (f : (X → Y) → Q → Feature I)
    (g : (X → Y) → Q → ℂ)
    (hf : ∀ i G q, inner ℂ (C.k i) (f G q) = refresh (w i) z (fun H => g H q) G)
    (i : I) (G : X → Y) (q : Q) :
    inner ℂ (C.k i) (C.gate O z f G q) =
    refresh (w i) z (fun H => g H ((O.perm H).symm q)) G := by
  cases he : O.address q with
  | none => simp [gate, across, Query.perm, he, hf]
  | some x =>
    have hi (a : Y) : O.address ((O.shift a).symm q) = some x := by
      have ha := O.address_shift a ((O.shift a).symm q)
      rw [Equiv.apply_symm_apply] at ha
      exact ha.symm.trans he
    rw [← refreshQuery _ (hv i) z g G O q x he]
    simp [gate, across, Query.perm, he, hi, C.read, hf, update_idem]

omit [DecidableEq Y] in
private theorem resampleIdentity (g : (X → Y) → ℝ) (x : X) :
    (𝔼 H, 𝔼 y, g (update H x y)) = 𝔼 H, g H := by
  rw [swap_resampling x]
  simp [update_idem]

private theorem across_bound (C : CellLift w ρ m) (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1) (O : Query X Y Q) (z : ℂ)
    (f : (X → Y) → Q → Feature I) :
    (𝔼 H, ∑ q, ‖C.across O z f H q‖^2) ≤
      Real.exp (m*z.re + ‖z‖/ρ) * (𝔼 H, ∑ q, ‖f H q‖^2) := by
  rw [expect_sum_comm, expect_sum_comm, Finset.mul_sum]
  refine sum_le_sum fun q _ => ?_
  cases he : O.address q with
  | none =>
    have h₁ : -(m*z.re) ≤ ‖z‖/ρ := by
      calc _ ≤ |m*z.re| := neg_le_abs _
           _ ≤ ‖z‖ := by
             rw [abs_mul, abs_of_pos hm]
             exact (mul_le_of_le_one_left (abs_nonneg _) hml).trans (Complex.abs_re_le_norm _)
           _ ≤ ‖z‖/ρ := le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right (norm_nonneg _) hrl.le)
    simp only [across, he]
    exact le_mul_of_one_le_left (expect_nonneg fun _ _ => sq_nonneg _)
      (Real.one_le_exp (by linarith))
  | some x =>
    rw [← resampleIdentity (fun H => ‖C.across O z f H q‖ ^ 2) x,
        ← resampleIdentity (fun H => ‖f H q‖ ^ 2) x, mul_expect]
    refine expect_le_expect fun H _ => ?_
    simp only [across, he, update_self, update_idem,
      Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (C.bound z fun y => f (update H x y) q) (by positivity)

theorem gate_bound (C : CellLift w ρ m) (hm : 0 < m) (hml : m ≤ 1)
    (hr : 0 < ρ) (hrl : ρ < 1) (O : Query X Y Q) (z : ℂ)
    (f : (X → Y) → Q → Feature I) :
    (𝔼 H, ∑ q, ‖C.gate O z f H q‖^2) ≤
      Real.exp (2*‖z‖/ρ) * (𝔼 H, ∑ q, ‖f H q‖^2) := by
  let g := C.across O (-z) f
  have hperm (H : X → Y) : (∑ q, ‖g H ((O.perm H).symm q)‖^2) =
      ∑ q, ‖g H q‖^2 := (O.perm H).symm.sum_comp (fun q => ‖g H q‖^2)
  apply (C.across_bound hm hml hr hrl O z (fun H q => g H ((O.perm H).symm q))).trans
  simp_rw [hperm]
  apply (mul_le_mul_of_nonneg_left (C.across_bound hm hml hr hrl O (-z) f)
    (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc, ← Real.exp_add, norm_neg, Complex.neg_re]
  congr 2
  ring

end CellLift
end
end Collision.HiddenLift
