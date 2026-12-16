module

public import Collision.Cubic
public import Collision.MultiChange
public import Collision.LocalConstant
public import Collision.BlockBound
public import Collision.SuccessBound
public import Mathlib.Data.Nat.Log

/-! From growth of the two-address moment to the probability of a reported pair. -/

@[expose] public section
namespace Collision
open scoped BigOperators

/-- The space parameter `s` from Theorem 3.1. -/
def enlargedSpace (N S : ℕ) : ℝ := 1 + S + Nat.clog 2 (2 * N)

/-- The pair case of the analytic block recurrence (5.10), in the regime where
it is used. `g t` is the mixed-difference norm of the actual circuit at cut `t`.
Padding the final block by skipped slots leaves its endpoint at `min T (t+b)`. -/
def PairBlockGrowth (K : ℝ) : Prop :=
  ∀ {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype R]
    {T S : ℕ} (A : Algorithm X Y R T S),
    let τ : ℝ := T + 1
    let s := enlargedSpace (Fintype.card X) S
    let g := A.circuit.progress A.init
    T < Fintype.card X → s ^ 2 < τ →
    ∀ b : ℕ, 0 < b → b ≤ T → b * s ≤ τ → ∀ t < T,
    g (min T (t + b)) ≤ g t + K * b * √(b * s + τ * √(s / b))

/-- The cubic half of the pair moment bound. -/
def CubicMoment (K : ℝ) : Prop :=
  ∀ {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype R]
    {T S : ℕ} (A : Algorithm X Y R T S), A.circuit.moment A.init ≤ K * ((T : ℝ) + 1)^3

private theorem cubicMoment_of_le {K : ℝ} (hK : 64 ≤ K) : CubicMoment K := by
  intro X Y R _ _ _ _ _ T S A
  calc
    _ ≤ 64 * (T : ℝ)^3 * ∑ b, mass (A.init b) := A.circuit.moment_cubic A.init
    _ ≤ 64 * (T : ℝ)^3 * 1 := by gcongr; exact A.init_mass
    _ ≤ K * ((T : ℝ)+1)^3 := by rw [mul_one]; gcongr; linarith

/-- The unconditional query-only half of (1.1) for any family of reported pairs.
It applies to both collisions and claws, with the explicit constant `268`. -/
theorem query_only {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype R] {T S : ℕ} (A : Algorithm X Y R T S) (pair : R → AddressPair X) :
    success pair A.reportProb ≤ min 1 (268 / Fintype.card Y * ((T : ℝ)+1)^3) := by
  apply le_min (success_le_one _ _ A.reportProb_nonneg A.sum_reportProb_le_one)
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hM]
  have he := A.extract pair
  rw [Circuit.progress_last, Real.sq_sqrt (A.circuit.moment_nonneg _)] at he
  have hτ : 1 ≤ ((T : ℝ)+1)^3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) T])
  nlinarith only [he, cubicMoment_of_le (by norm_num : (64:ℝ) ≤ 64) A, hτ]

private theorem one_le_enlarged (N S : ℕ) : 1 ≤ enlargedSpace N S := by
  unfold enlargedSpace; linarith [Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (2*N))]

private theorem charged_space {X Y R : Type} [Fintype X] [Fintype R] {T S : ℕ}
    (A : Algorithm X Y R T S) (hT : 0 < T) : enlargedSpace (Fintype.card X) S ≤ 2 * (S + 1 : ℝ) := by
  have h := A.card_le_two_pow hT
  have hlog : Nat.clog 2 (2 * Fintype.card X) ≤ S + 1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
  unfold enlargedSpace
  have hc : (Nat.clog 2 (2 * Fintype.card X) : ℝ) ≤ S + 1 := by exact_mod_cast hlog
  linarith

/-- Without a query, an oracle-independent randomized guess succeeds with probability
at most `1/M`, including when the readout can declare failure. -/
theorem zero_query {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype R] {S : ℕ} (A : Algorithm X Y R 0 S) (pair : R → AddressPair X) :
    success pair A.reportProb ≤ 1 / Fintype.card Y := by
  let H₀ : X → Y := fun _ => Classical.arbitrary Y
  have h : A.reportProb = fun _ => A.reportProb H₀ := by funext H r; exact A.reportProb_zero H H₀ r
  rw [h, success_independent]
  exact div_le_div_of_nonneg_right (A.sum_reportProb_le_one H₀) (Nat.cast_nonneg _)

private theorem bound_of_growth {K : ℝ} (hK : 1 ≤ K) (cubic : CubicMoment K) (blocks : PairBlockGrowth K)
    {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype R]
    {T S : ℕ} (A : Algorithm X Y R T S) (pair : R → AddressPair X) :
    success pair A.reportProb ≤ successBound (128*K^2 + 12) (Fintype.card Y) T S := by
  let τ : ℝ := T + 1
  let s := enlargedSpace (Fintype.card X) S
  let B := min (τ ^ 3) (τ ^ (8/3 : ℝ) * (S + 1 : ℝ) ^ (2/3 : ℝ))
  have hτ : 1 ≤ τ := by dsimp [τ]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hS : 1 ≤ (S + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have hspos : 0 ≤ s := zero_le_one.trans (one_le_enlarged ..)
  have hB : 1 ≤ B := le_min (one_le_pow₀ hτ) (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hτ (by norm_num)) (Real.one_le_rpow hS (by norm_num)))
  have hM : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  apply le_min (success_le_one _ _ A.reportProb_nonneg A.sum_reportProb_le_one)
  change _ ≤ (128 * K ^ 2 + 12) / (Fintype.card Y : ℝ) * B
  rw [div_mul_eq_mul_div, le_div_iff₀ hM, mul_comm _ (Fintype.card Y : ℝ)]
  by_cases hz : T = 0
  · subst T
    have h := (le_div_iff₀ hM).mp (zero_query A pair)
    nlinarith [mul_nonneg (sq_nonneg K) (zero_le_one.trans hB)]
  have hcap : A.circuit.moment A.init ≤ 16 * K^2 * min (τ^3) (τ^(8/3 : ℝ)*s^(2/3 : ℝ)) := by
    by_cases hN : T < Fintype.card X
    · have h := squaredMomentBound (A.circuit.progress A.init) T s K (one_le_enlarged ..) hK
          (A.circuit.progress_zero A.init) (by rw [Circuit.progress_last]; positivity)
          (by rw [Circuit.progress_last, Real.sq_sqrt (A.circuit.moment_nonneg _)]; exact cubic A)
          (blocks A hN)
      rwa [Circuit.progress_last, Real.sq_sqrt (A.circuit.moment_nonneg _)] at h
    · apply (momentBound_of_domainCap _ T _ s (one_le_enlarged ..) (by omega)
          (A.circuit.moment_domainCap A.init A.init_mass)).trans
      apply mul_le_mul_of_nonneg_right _ (le_min (by positivity) (by positivity))
      nlinarith [sq_nonneg (K-1)]
  have hs : s ≤ 2 * (S + 1 : ℝ) := charged_space A (Nat.pos_of_ne_zero hz)
  have hpow : s ^ (2/3 : ℝ) ≤ 2 * (S + 1 : ℝ) ^ (2/3 : ℝ) := by
    calc
      _ ≤ (2 * (S + 1 : ℝ)) ^ (2/3 : ℝ) := Real.rpow_le_rpow (zero_le_one.trans (one_le_enlarged ..)) hs (by norm_num)
      _ = (2:ℝ)^(2/3:ℝ) * _ := Real.mul_rpow (by norm_num) (zero_le_one.trans hS)
      _ ≤ _ := by gcongr; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2/3:ℝ) ≤ 1)
  have hscale : min (τ^3) (τ^(8/3:ℝ)*s^(2/3:ℝ)) ≤ 2*B := by
    dsimp [B]; rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply min_le_min
    · linarith [show 0 ≤ τ^3 by positivity]
    · calc _ ≤ τ^(8/3:ℝ)*(2*(S+1:ℝ)^(2/3:ℝ)) := by gcongr
           _ = _ := by ring
  have hm := hcap.trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  have he := A.extract pair
  rw [Circuit.progress_last, Real.sq_sqrt (A.circuit.moment_nonneg _)] at he
  nlinarith only [hm, he, hB]

def PairSuccessBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] [Fintype R] {T S : ℕ}
    (A : Algorithm X Y R T S) (pair : R → AddressPair X),
    success pair A.reportProb ≤ successBound C (Fintype.card Y) T S

/-- Optimize the block recurrence, using the cubic estimate for the other branch. -/
private theorem bound_of_block_growth (K : ℝ) (blocks : PairBlockGrowth K) : PairSuccessBound := by
  let K' := max 64 K
  have hg : PairBlockGrowth K' := by
    dsimp only [PairBlockGrowth]
    intro X Y R _ _ _ _ _ T S A hN hs b hb hbT hbs t ht
    apply (blocks A hN hs b hb hbT hbs t ht).trans
    gcongr
    exact le_max_right _ _
  have hk : 64 ≤ K' := le_max_left _ _
  exact ⟨128*K'^2+12, by positivity, fun A pair =>
    bound_of_growth (by linarith : 1 ≤ K') (cubicMoment_of_le hk) hg A pair⟩

/-- The single-address cross-cut estimate. `crossChange` is the sum of
both mixed terms in the exact two-cell product rule for a concrete query block.
This is the pair case of Proposition 5.1 with the normalization from (4.2). -/
def CrossCutEstimate (K : ℝ) : Prop :=
  ∀ {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype R]
    {T S : ℕ} (A : Algorithm X Y R T S),
    let τ : ℝ := T + 1
    let s := enlargedSpace (Fintype.card X) S
    T < Fintype.card X → s^2 < τ →
    ∀ b : ℕ, 0 < b → b ≤ T → b*s ≤ τ → ∀ t < T,
      A.circuit.crossChange A.init t b ≤ K*b*√(b*s + τ*√(s/b))

/-- Combine the two-address block estimate with Proposition 5.1. -/
theorem bound_of_cross_cut (K : ℝ) (cross : CrossCutEstimate K) : PairSuccessBound := by
  apply bound_of_block_growth (36+K)
  dsimp only [PairBlockGrowth]
  intro X Y R _ _ _ _ _ T S A hN hs b hb hbT hbs t ht
  let N := Fintype.card X
  let m := 1+S+Nat.clog 2 (2*N)
  let s := enlargedSpace N S
  have hm : 0 < m := by dsimp [m]; omega
  have sq := A.circuit.localChange_sq_le A.init A.init_mass ht.le b hm
  simp only [Fintype.card_fin] at sq
  have hl := local_constant N A.dim S b A.space hb _ sq
  have hsm : (m:ℝ) = s := by simp [m, s, enlargedSpace]
  rw [hsm] at hl
  have he : 36*b*√(b*s) ≤ 36*b*√(b*s + ((T:ℝ)+1)*√(s/b)) := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have hg := A.circuit.block_grows A.init ht.le b
  have hc := cross A hN hs b hb hbT hbs t ht
  change _ ≤ _ + (36+K)*b*√(b*s + ((T:ℝ)+1)*√(s/b))
  change _ ≤ K*b*√(b*s + ((T:ℝ)+1)*√(s/b)) at hc
  linarith only [hg, hc, hl.trans he]

/-- When `(S+1)² ≥ T+1`, the minimum in (1.1) is its cubic branch.
In this regime the entire collision/claw probability bound is unconditional. -/
theorem sufficient_space {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] [Fintype R] {T S : ℕ} (A : Algorithm X Y R T S) (pair : R → AddressPair X)
    (hspace : (T:ℝ)+1 ≤ ((S:ℝ)+1)^2) :
    success pair A.reportProb ≤ successBound 268 (Fintype.card Y) T S := by
  let τ : ℝ := T+1
  let s : ℝ := S+1
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsqrt : τ^(1/3:ℝ) ≤ s^(2/3:ℝ) := by
    calc _ ≤ (s^2)^(1/3:ℝ) := Real.rpow_le_rpow hτ.le hspace (by norm_num)
         _ = _ := by rw [← Real.rpow_natCast_mul hs]; norm_num
  have hcub : τ^3 ≤ τ^(8/3:ℝ)*s^(2/3:ℝ) := by
    calc τ^3 = τ^(8/3:ℝ)*τ^(1/3:ℝ) := by rw [← Real.rpow_add hτ]; norm_num
         _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  change _ ≤ min 1 (268 / Fintype.card Y * min (τ^3) (τ^(8/3:ℝ)*s^(2/3:ℝ)))
  rw [min_eq_left hcub]
  exact query_only A pair

end Collision
