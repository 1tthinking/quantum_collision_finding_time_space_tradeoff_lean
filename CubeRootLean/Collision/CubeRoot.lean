module

public import Collision.CubeRootComparison
public import Collision.CubeRootFits
public import Collision.CubeRootScales
public import Collision.CubeRootFamily
import Mathlib.Tactic

/-! # Workspace at the cube-root query bound

This module proves the implication from the two compatible changes on
each full interval to the optimal-time space bound in `Kewen/right.tex`.
The construction of the changes is an explicit hypothesis. The finite
deduction from the numerical tradeoff alone is
`Collision.collision_optimal_space_of_paper_tradeoff`. The corresponding
asymptotic deductions are in `Collision.CubeRootFamily`.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real
noncomputable section

variable {N S T t b : ℕ} [NeZero N] {ε H : ℝ}

section Block
variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Q] [Fintype B]
  (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)

/-- Compatibility between the matrices of the two changes and the
trajectory on physical columns. The factor b removes the time average
on the tagged query. Endpoint terms have no time average. -/
structure Compatible (C : Comparison X Y Q B t b (ε^3)) (M : ChangeFamily ε T H) : Prop where
  inputs : 4 * C.inputCost L D init ≤ H * b * M.input
  ends : 2 * (C.cost (C.last D) + C.cost C.initial) ≤ H * M.endpoints
  atRecord : C.cost C.own ≤ H * b * M.own
  away : C.cost C.other ≤ H * b * M.other

/-- The estimate (target) after dividing the response energy by b². -/
theorem interval_of_changes (he : 0 < ε) (he1 : ε ≤ 1) (hH : 1 ≤ H)
    (hb : (T:ℝ) ≤ (b:ℝ)^2)
    (C : Comparison X Y Q B t b (ε^3)) (M : Changes ε T H)
    (link : Compatible L D init C M.toChangeFamily) :
    L.responseEnergy D init ≤ (b:ℝ)^2 * (128 * H^3 * ε * T) := by
  have hH0 := zero_le_one.trans hH
  obtain ⟨hi, hw, hc, hd⟩ := M.bounds he (Nat.cast_nonneg _) hH
  refine balance_errors he he1 (Nat.cast_nonneg _) hH hb ?_ ?_ ?_ ?_
    (C.response_cost L D init)
  · apply (C.replacement_cost L D init).trans
    have h := mul_le_mul_of_nonneg_left
      (link.inputs.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ H * b)))
      (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    linarith only [h]
  · exact (C.endpoint_cost D).trans
      (link.ends.trans (mul_le_mul_of_nonneg_left hw hH0))
  · have h := mul_le_mul_of_nonneg_left
      (link.atRecord.trans (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ H * b)))
      (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left
      (link.away.trans (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ H * b)))
      (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    linarith only [h]
end Block

/-- The remaining existence assertion for a given algorithm. Its witnesses
are the old-record and partner changes satisfying (earlyeq) and (lateeq),
together with the associated trajectory comparisons. Only the case
ε < 1/2 and actual full blocks of this circuit occur. -/
def HasChanges (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (H : ℝ) : Prop :=
  let b := ⌈√(T:ℝ)⌉₊
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ε^9 * T = (S:ℝ) + b →
    ∀ {t : ℕ} (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
      (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b),
      t + b ≤ T → IsPrefix A.circuit (L.append D) →
      ∃ (C : Comparison (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t b (ε^3))
        (M : Changes ε T H), Compatible L D A.init C M.toChangeFamily

omit [NeZero N] in
theorem response_of_changes (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hH : 1 ≤ H) (change : HasChanges A H) :
    SmallResponse A (128 * H^3) := by
  intro ε he he1 heq t L D ht hpre
  obtain ⟨C,M,link⟩ := change ε he he1 heq L D ht hpre
  exact interval_of_changes L D A.init he (by linarith) hH
    (Real.sqrt_le_iff.mp (Nat.le_ceil (√(T:ℝ)))).2 C M link

/-- The tradeoff before imposing a query upper bound. -/
theorem tradeoff_of_changes (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (change : HasChanges A H) :
    ((N:ℝ) * collisionSuccess A)^9 ≤
      (2048 * H^3)^9 * (T:ℝ)^26 * ((S:ℝ) + ⌈√(T:ℝ)⌉₊) := by
  have hh : 1 ≤ H^3 := one_le_pow₀ hH
  simpa only [← mul_assoc, show (16:ℝ)*128 = 2048 by norm_num] using
    tradeoff_of_response A hT (by linarith : 1 ≤ 128*H^3) (response_of_changes A hH change)

/-- The two lower bounds at constant success and optimal query time.
The exponent d controls the loss in the two change-of-state estimates.
No relation between S and T is assumed. -/
theorem optimal_space_of_changes {p A C : ℝ} (hp : 0 < p) (ha : 0 < A)
    (hc : 1 ≤ C) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N S T : ℕ) [NeZero N], 2 ≤ N → 1 ≤ T →
      (T:ℝ) ≤ A * (N:ℝ) ^ (1/3:ℝ) →
      ∀ alg : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        p ≤ collisionSuccess alg →
        HasChanges alg (C * (1 + log (2 * (N:ℝ)))^d) →
        (N:ℝ) ^ (1/3:ℝ) ≤ K * (1 + log (2 * (N:ℝ)))^(27*d) * S ∧
        (p/2) ^ (1/3:ℝ) * (N:ℝ) ^ (1/3:ℝ) ≤ T := by
  have hc' : 0 < C := zero_lt_one.trans_le hc
  obtain ⟨K,hK,h⟩ := optimal_space_of_tradeoff hp ha
    (by positivity : 0 < 2048*C^3) (3*d)
  refine ⟨K,hK,?_⟩
  intro n s t _ hn ht htime alg hs change
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 1 ≤ 1 + log (2 * (n:ℝ)) :=
    le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  refine ⟨?_, collision_query_cube_root ht alg hp hs⟩
  rw [show 27*d = 9*(3*d) by ring]
  apply h n s t hn ht htime alg hs
  have hH := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (n := d) hl)
  rw [Nat.mul_comm 3 d, pow_mul, mul_assoc 2048, ← mul_pow]
  exact tradeoff_of_changes alg ht hH change

/-- An alternative input to the reduction. The partner estimates are now
pointwise in the table and replacement label, in terms of the information
of the actual circuit. No bound on the mean information is assumed. -/
def HasFits (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (K H : ℝ) : Prop :=
  let b := ⌈√(T:ℝ)⌉₊
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ε^9 * T = (S:ℝ) + b →
    ∀ {t : ℕ} (L : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t)
      (D : Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) b),
      t + b ≤ T → IsPrefix A.circuit (L.append D) →
      ∃ P : IntervalBasis D, ∀ μ : MaskLaw (Fin N) (Fin 1) (Fin 1) (ε^3),
        ∃ (C : Comparison (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t b (ε^3))
          (M : ChangeFamily ε T H), Compatible L D A.init C M ∧ Nonempty (Fits L D A.init P μ M K)

theorem changes_of_fits {K : ℝ} (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    (ht : 1 ≤ T) (htn : T ≤ N) (hk : 0 ≤ K) (hh : 64*K*(1+log (2*N)) ≤ H)
    (fits : HasFits A K H) : HasChanges A H := by
  intro ε he he' eq t L D hend pre
  have hb : 1 ≤ ⌈√(T:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨P,hP⟩ := fits ε he he' eq L D hend pre
  obtain ⟨μ,hi,hl⟩ := circuit_budget L D A.init P A.space A.init_mass hb hend htn he he' eq
  obtain ⟨C,M,link,⟨f⟩⟩ := hP μ
  exact ⟨C,f.changes ht hk he hh hi hl,link⟩

/-- Deduction using the actual query interval information budgets.
One additional logarithm covers both mean information estimates. -/
theorem optimal_space_of_fits {p A C : ℝ} (hp : 0 < p) (ha : 0 < A)
    (hc : 1 ≤ C) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N S T : ℕ) [NeZero N], 2 ≤ N → 1 ≤ T → T ≤ N →
      (T:ℝ) ≤ A * (N:ℝ) ^ (1/3:ℝ) →
      ∀ alg : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S,
        p ≤ collisionSuccess alg →
        HasFits alg (C * (1 + log (2 * (N:ℝ)))^d)
          (64*C * (1 + log (2 * (N:ℝ)))^(d+1)) →
        (N:ℝ) ^ (1/3:ℝ) ≤ K * (1 + log (2 * (N:ℝ)))^(27*(d+1)) * S ∧
        (p/2) ^ (1/3:ℝ) * (N:ℝ) ^ (1/3:ℝ) ≤ T := by
  obtain ⟨K,hK,h⟩ := optimal_space_of_changes hp ha (by linarith : 1 ≤ 64*C) (d+1)
  refine ⟨K,hK,?_⟩
  intro n s t _ hn ht htn time alg hs fits
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_nonneg (show 1 ≤ 2 * (n:ℝ) by linarith)
  have hc' := zero_le_one.trans hc
  exact h n s t hn ht time alg hs (changes_of_fits alg ht htn
    (by positivity : 0 ≤ C * (1 + log (2 * (n:ℝ)))^d)
    (by rw [pow_succ]; exact le_of_eq (by ring)) fits)

end
end Collision.CubeRoot
