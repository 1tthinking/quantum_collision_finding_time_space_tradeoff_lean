module

public import Collision.CubeRootKernelAverage
import Mathlib.Tactic

/-! # Cost of uniform recovery on a logarithmic interval

For the kernel `K`, any one vector whose scalar products with all
features on a logarithmic grid are at least one half has squared norm
at least a constant times the number of grid points. Thus a uniform
recovery estimate on an expanding interval of log ratios necessarily
loses a factor proportional to the length of that interval in squared
norm. This concerns the common recovery method, and gives no
counterexample to a space bound for collision finding.
-/

@[expose] public section
namespace Collision.CubeRoot.Kernel
open Real Finset
noncomputable section

private theorem exp_sum (n : ℕ) :
    (∑ i ∈ range n, exp ((i:ℝ) - n)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (i : ℕ) : exp ((i:ℝ) - (n+1:ℕ)) = exp ((i:ℝ) - n) / exp 1 := by
      rw [← exp_sub]
      push_cast
      ring_nf
    simp_rw [h]
    rw [← sum_div, sum_range_succ, sub_self, exp_zero, div_le_iff₀ (exp_pos _), one_mul]
    linarith only [ih, add_one_le_exp 1]

private theorem grid_decay {i n : ℕ} (h : i < n) :
    K (exp (2*(n:ℝ))) (exp (2*(i:ℝ))) ≤ 8 * exp ((i:ℝ)-n) := by
  have hn : (i:ℝ) + 1 ≤ n := by exact_mod_cast h
  have hh : |2*(n:ℝ) - 2*i| = 2*((n:ℝ)-i) := by
    rw [abs_of_nonneg (by linarith)]
    ring
  have ht := K_exp_tail (x := 2*n) (t := 2*i) (by rw [hh]; linarith)
  rw [hh] at ht
  apply ht.trans
  calc
    _ ≤ 4 * (2 * exp ((n:ℝ)-i)) * exp (-(2*((n:ℝ)-i))) := by
      gcongr
      linarith only [add_one_le_exp ((n:ℝ)-i)]
    _ = _ := by
      rw [mul_assoc, mul_assoc, ← exp_add, show (n:ℝ)-i + -(2*((n:ℝ)-i)) = i-n by ring]
      ring

private theorem grid_row (n : ℕ) :
    (∑ i ∈ range n, K (exp (2*(n:ℝ))) (exp (2*(i:ℝ)))) ≤ 8 := by
  apply (sum_le_sum fun i hi => grid_decay (mem_range.mp hi)).trans
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by norm_num) (exp_sum n)

private theorem grid_sum (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, K (exp (2*(i:ℝ))) (exp (2*(j:ℝ)))) ≤ 17 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib, K_self]
    have h : (∑ i ∈ range n, K (exp (2*(i:ℝ))) (exp (2*(n:ℝ)))) ≤ 8 := by
      apply le_trans _ (grid_row n)
      exact le_of_eq (sum_congr rfl fun _ _ => K_symm (exp_pos _) (exp_pos _))
    push_cast
    linarith only [ih,h,grid_row n]

/-- The sum of the entries of this Gram matrix is linear in grid size. -/
theorem log_spaced_gram (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, K (exp (2*(i.val:ℝ))) (exp (2*(j.val:ℝ)))) ≤
      17 * n := by
  simpa only [← Fin.sum_univ_eq_sum_range] using grid_sum n

variable {β : Type} [Fintype β] {n : ℕ}

/-- Any common functional with a constant positive response throughout
the grid has squared norm growing at least linearly with the grid size.
The result is independent of the realization and feature dimension. -/
theorem recovery_obstruction (g : Fin n → β → ℝ) (w : β → ℝ)
    (hg : ∀ i j, pair (g i) (g j) = K (exp (2*(i.val:ℝ))) (exp (2*(j.val:ℝ))))
    (hw : ∀ i, 1/2 ≤ pair w (g i)) :
    (n:ℝ) ≤ 68 * pair w w := by
  let v := ∑ i, g i
  have hu : pair v v ≤ 17 * n := by
    have he := pair_combination g (fun _ => 1)
    simp only [one_smul, mul_one, hg] at he
    exact he.trans_le (log_spaced_gram n)
  have hl : (n:ℝ)/2 ≤ pair w v := by
    have he : pair w v = ∑ i, pair w (g i) := by
      simp only [pair, v, Finset.sum_apply, Finset.mul_sum]
      rw [sum_comm]
    rw [he]
    simpa [div_eq_mul_inv] using sum_le_sum (s := univ) fun i _ => hw i
  have hc : pair w v ^ 2 ≤ pair w w * pair v v := by
    simpa only [pair, sq] using sum_mul_sq_le_sq_mul_sq univ w v
  have hb := (pow_le_pow_left₀ (by positivity) hl 2).trans
    (hc.trans (mul_le_mul_of_nonneg_left hu (pair_self_nonneg w)))
  rcases Nat.eq_zero_or_pos n with hz|hn
  · rw [hz, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (pair_self_nonneg w)
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    linarith only [hb]

/-- These grids have finite realizations with the mixed moments used
for the common inverse. No fixed squared norm suffices to approximate
the constant one within one half on every such grid. -/
theorem no_uniform_recovery (C : ℝ) :
    ∃ (m : ℕ) (g f : Fin m → (Bool × Fin m) → ℝ),
      Mixed (fun i => exp (2 * (i.val:ℝ))) g f ∧
      (∀ i j, pair (g i) (g j) = K (exp (2*(i.val:ℝ))) (exp (2*(j.val:ℝ)))) ∧
      ∀ w, (∀ i, |pair w (g i) - 1| ≤ 1/2) → C < pair w w := by
  obtain ⟨m, hm⟩ := exists_nat_gt (68 * C)
  obtain ⟨g, f, hmix, hg, _⟩ := mixed_exists
    (fun i : Fin m => exp (2 * (i.val:ℝ))) (fun _ => exp_pos _)
  refine ⟨m, g, f, hmix, hg, fun w hw => ?_⟩
  have h := recovery_obstruction g w hg (fun i => by linarith only [(abs_le.mp (hw i)).1])
  linarith only [hm, h]

end
end Collision.CubeRoot.Kernel
