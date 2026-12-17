module

public import Collision.CubeRootProgress
public import Collision.CubeRootFamily
import Mathlib.Tactic

/-! # The log-free target and a reduction to progress on disjoint intervals

The goal is stated separately from all sufficient conditions. In particular,
the space and query functions in ExactSpace are independent and its
constant is independent of the instance size. The final theorem in this
module is a reduction. The interval sparsity assertion remains open.
-/

@[expose] public section
namespace Collision.CubeRoot
open Asymptotics Filter Real
noncomputable section

/-- The requested assertion, stated as a proposition. Space is measured
in bits and qubits. Both the time and success constants are fixed before
the instance size, while the algorithm may vary arbitrarily with size. -/
def ExactSpace : Prop :=
  ∀ p C : ℝ, 0 < p → 0 < C →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N S T : ℕ, N₀ ≤ N →
      ∀ A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        p ≤ collisionSuccess A → (T:ℝ) ≤ C * (N:ℝ) ^ (1/3:ℝ) →
        c * (N:ℝ) ^ (1/3:ℝ) ≤ (S:ℝ)

/-- A directly usable family form of the target, once established. -/
theorem ExactSpace.family (h : ExactSpace) {T S : ℕ → ℕ}
    (alg : ∀ n, Algorithm (Fin n) (Fin n) (AddressPair (Fin n)) (T n) (S n))
    {p : ℝ} (hp : 0 < p) (success : ∀ᶠ n in atTop, p ≤ collisionSuccess (alg n))
    (time : (fun n => (T n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ))) :
    (fun n : ℕ => (n:ℝ) ^ (1/3:ℝ)) =O[atTop] (fun n => (S n:ℝ)) := by
  obtain ⟨C,hC,ht⟩ := isBigO_iff'.mp time
  obtain ⟨c,hc,N₀,hl⟩ := h p C hp hC
  refine isBigO_iff.mpr ⟨c⁻¹, ?_⟩
  filter_upwards [success,ht,eventually_ge_atTop N₀] with n hs htn hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at htn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    le_inv_mul_iff₀ hc]
  exact hl n _ _ hn (alg n) hs htn

/-- It suffices to rule out frequent net progress at a *single* block
length, which can depend on the circuit. No quantitative decay rate as
the ratio of space to time goes to zero is required. -/
def FewProgress : Prop :=
  ∀ δ C : ℝ, 0 < δ → 0 < C →
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N S T : ℕ, N₀ ≤ N → 1 ≤ T →
      (T:ℝ) ≤ C * (N:ℝ) ^ (1/3:ℝ) → (S:ℝ) < η*T →
      ∀ A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        ∃ b : ℕ, 1 ≤ b ∧ (b:ℝ) ≤ δ^2 * T ∧
          ∀ n, CountProgress A b δ A.circuit n → (n:ℝ) < δ * T

private theorem positive_time {N S T : ℕ} [NeZero N]
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (h : 2 < (N:ℝ) * collisionSuccess A) : 1 ≤ T := by
  by_contra! hz
  have he : T = 0 := by omega
  subst T
  have hr : √((N:ℝ) * collisionSuccess A) ≤ √2 + A.circuit.diagonal A.init := by
    simpa only [collisionSuccess, Fintype.card_fin] using A.extract_diagonal id
  have h0 (D : Execution A 0) : D.diagonal A.init = 0 := by
    cases D
    exact Circuit.diagonal_start _
  rw [h0, add_zero] at hr
  exact h.not_ge (by simpa using (Real.sqrt_le_iff.mp hr).2)

/-- Reduction of the exact bound to a packing estimate for disjoint
intervals. This does not use the numerical estimate from the manuscript. -/
theorem exact_of_few_progress (h : FewProgress) : ExactSpace := by
  intro p C hp hC
  let δ := √(p / (64 * C^3))
  have hd : 0 < δ := by unfold δ; positivity
  have hscale : 64 * δ^2 * C^3 ≤ p := by
    unfold δ
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  obtain ⟨η,hη,N₀,hsparse⟩ := h δ C hd hC
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (2 / p)
  refine ⟨η * (p/2) ^ (1/3:ℝ), by positivity, max N₀ n₀, ?_⟩
  intro N S T hn A hs htime
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have hnp : 2 < (N:ℝ) * p := (div_lt_iff₀ hp).mp
    (hn₀.trans_le (Nat.cast_le.mpr hn₂))
  have hnpos : 0 < (N:ℝ) := by by_contra! h'; nlinarith
  let : NeZero N := ⟨(Nat.cast_pos (α := ℝ) |>.mp hnpos).ne'⟩
  have ht := positive_time A
    (hnp.trans_le (mul_le_mul_of_nonneg_left hs hnpos.le))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (collision_query_cube_root ht A hp hs) hη.le).trans
  by_contra! hsmall
  obtain ⟨b,hb,hsize,hsparse'⟩ := hsparse N S T hn₁ ht htime hsmall A
  obtain ⟨n,hcount,hlarge⟩ := many_progress_intervals A hd hscale ht htime hs hb hsize
  exact hlarge.not_gt (hsparse' n hcount)

end
end Collision.CubeRoot
