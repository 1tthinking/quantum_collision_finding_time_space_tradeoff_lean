module

public import Collision.CubeRootIndex
public import Collision.CubeRootPinching
public import Collision.CubeRootSampling
import Mathlib.Tactic

/-! # Entropy of the hidden sector index

A row whose address is hidden retains its full sector label. All other
rows join the pooled sector. Each original label is retained with the
same probability, even when the state puts most of its mass at a single
address. This proves (small-index) in `Kewen/right.tex`.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Sampling
open scoped ComplexOrder BigOperators
noncomputable section

variable {X J R : Type}

/-- The pooled sector is represented by none. -/
def hiddenSector (a : R → Option (X × J)) (D : X → Bool) (u : R) : Option (X × J) :=
  (a u).filter (fun p => D p.1)

theorem hiddenSector_refines (a : R → Option (X × J)) {D F : X → Bool}
    (h : D ≤ F) {u v : R} (he : hiddenSector a F u = hiddenSector a F v) :
    hiddenSector a D u = hiddenSector a D v := by
  have hh (i : R) : hiddenSector a D i = (hiddenSector a F i).filter (fun p => D p.1) := by
    cases ha : a i with
    | none => simp [hiddenSector, ha]
    | some p =>
      have hp := h p.1
      cases hd : D p.1 <;> cases hf : F p.1 <;>
        simp [hd, hf, hiddenSector, ha, Option.filter] at hp ⊢
      exact False.elim ((show ¬ (true ≤ false) by decide) hp)
  rw [hh u, hh v, he]

variable [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R]

/-- The marginal probability of one mask bit. -/
theorem Sampling.weight_bit (t : ℝ) (x : X) :
    (∑ F : X → Bool, if F x then weight t F else 0) = t := by
  let w (y : X) (b : Bool) := if b then t else if y = x then 0 else 1 - t
  have hw (y : X) : (∑ b, w y b) = if y = x then t else 1 := by
    by_cases h : y = x <;> simp [w,h]
  calc
    _ = ∑ F : X → Bool, ∏ y, w y (F y) := by
      refine sum_congr rfl fun F _ => ?_
      cases hf : F x with
      | false =>
        rw [prod_eq_zero (i := x) (mem_univ _) (by simp [w,hf])]
        simp
      | true =>
        rw [ite_eq_left rfl]
        refine prod_congr rfl fun y _ => ?_
        by_cases hy : y = x <;> simp [hy,w,hf]
    _ = _ := by rw [← Fintype.prod_sum w]; simp_rw [hw]; simp

omit [Fintype X] [Fintype J] [DecidableEq R] in
theorem hiddenSector_prob (a : R → Option (X × J)) (F : X → Bool)
    (P : Matrix R R ℂ) (j : X × J) :
    blockProb (hiddenSector a F) P (some j) =
      if F j.1 then blockProb a P (some j) else 0 := by
  unfold blockProb
  have he (f : R → ℝ) : (if F j.1 then ∑ i, f i else 0) =
      ∑ i, if F j.1 then f i else 0 := by split <;> simp_all
  rw [he]
  refine sum_congr rfl fun i _ => ?_
  cases hi : a i with
  | none => simp [hiddenSector,hi]
  | some p =>
    by_cases h : p = j
    · subst p; cases hf : F j.1 <;> simp [hiddenSector,Option.filter,hi,hf]
    · cases hf : F p.1 <;> simp [hiddenSector,Option.filter,hi,hf,h]

theorem hiddenSector_mass (a : R → Option (X × J)) {P : Matrix R R ℂ}
    (hp : P.PosSemidef) (ht : P.trace = 1) {t : ℝ} (ht0 : 0 ≤ t) :
    (∑ F : X → Bool, weight t F * ∑ j, blockProb (hiddenSector a F) P (some j)) ≤ t := by
  have h : (∑ j, blockProb a P (some j)) ≤ 1 := by
    have hs := blockProb_sum a P
    rw [Fintype.sum_option, ht, Complex.one_re] at hs
    linarith only [hs, blockProb_nonneg a hp none]
  simp only [mul_sum, hiddenSector_prob]
  rw [sum_comm]
  apply le_trans _ (mul_le_of_le_one_right ht0 h)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  apply Eq.le
  calc
    _ = ∑ F : X → Bool, (if F j.1 then weight t F else 0) * blockProb a P (some j) :=
      sum_congr rfl fun F _ => by cases hf : F j.1 <;> simp
    _ = _ := by rw [← sum_mul, weight_bit]

theorem sector_entropy (a : R → Option (X × J)) {P : Matrix R R ℂ}
    (hp : P.PosSemidef) (ht : P.trace = 1) {N : ℕ} (hN : 1 ≤ N)
    (hJ : Fintype.card (X × J) ≤ 4*N^3) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)
    (hrN : 1/(N:ℝ) ≤ 4*r) :
    Sampling.mean (fun F => ∑ j, Real.negMulLog (blockProb (hiddenSector a F) P j)) (4*r) ≤
      (24 * Real.log (2 * N)) * r := by
  have h4 : 0 < 4*r := by positivity
  have h4' : 4*r ≤ 1 := by linarith
  refine (small_index_log (weight (4*r)) (fun F => blockProb (hiddenSector a F) P)
    (weight_nonneg h4.le h4') (weight_sum _) (fun F => blockProb_nonneg _ hp)
    (fun F => by rw [blockProb_sum, ht, Complex.one_re]) h4 h4'
    (hiddenSector_mass a hp ht h4.le) hN hrN hJ).trans_eq ?_
  ring

end
end Collision.CubeRoot
