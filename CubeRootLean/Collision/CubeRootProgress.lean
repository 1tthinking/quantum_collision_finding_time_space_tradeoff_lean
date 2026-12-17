module

public import Collision.CubeRootIntervals
import Mathlib.Tactic

/-! # Necessary progress on many disjoint intervals

Cut an execution into full intervals of any chosen length, working
backwards from the end. Mark only the intervals on which the diagonal
amplitude actually increases by more than a prescribed amount. The
counter counts the number of query slots in marked intervals.
-/

@[expose] public section
namespace Collision.CubeRoot
open Real Finset
noncomputable section

variable {N S T b t : ℕ} [NeZero N]
    (A : Algorithm (Fin N) (Fin N) (AddressPair (Fin N)) T S)
    {δ : ℝ}

abbrev Execution (t : ℕ) :=
  Circuit (Fin N) (Fin N) (Fin A.dim) (Fin A.branches) t

/-- A partition into a short initial piece and disjoint full intervals.
Each counted interval has both net diagonal progress and a large response. -/
inductive CountProgress (b : ℕ) (δ : ℝ) :
    {t : ℕ} → Execution A t → ℕ → Prop
  | initial {r} (P : Execution A r) (hr : r < b) : CountProgress b δ P 0
  | small {r n} {P : Execution A r} (D : Execution A b)
      (prev : CountProgress b δ P n)
      (gain : (P.append D).diagonal A.init ≤ P.diagonal A.init + 2 * b * δ * √(T:ℝ)) :
      CountProgress b δ (P.append D) n
  | large {r n} {P : Execution A r} (D : Execution A b)
      (prev : CountProgress b δ P n)
      (gain : P.diagonal A.init + 2 * b * δ * √(T:ℝ) < (P.append D).diagonal A.init)
      (energy : (b:ℝ)^2 * δ^2 * T < P.responseEnergy D A.init) :
      CountProgress b δ (P.append D) (n+b)

omit [NeZero N] in
theorem CountProgress.slots {P : Execution A t} {n : ℕ} (h : CountProgress A b δ P n) :
    b ∣ n ∧ n ≤ t := by
  induction h with
  | initial => exact ⟨dvd_zero _, Nat.zero_le _⟩
  | small _ _ _ ih => exact ⟨ih.1, by omega⟩
  | large _ _ _ _ ih => exact ⟨dvd_add ih.1 (dvd_refl _), by omega⟩

theorem progress_partition (hd : 0 < δ) (hb : 1 ≤ b) (hsize : (b:ℝ) ≤ δ^2*T)
    (P : Execution A t) (ht : t ≤ T) :
    ∃ n, CountProgress A b δ P n ∧
      P.diagonal A.init ≤ 2 * t * δ * √(T:ℝ) + 4 * n * √(T:ℝ) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < b
    · refine ⟨0, .initial P h, (P.diagonal_sum A.init A.init_mass).trans ?_⟩
      have hs : (∑ r ∈ range t, √(r:ℝ)) ≤ ∑ _r ∈ range t, √(δ^2*T) :=
        sum_le_sum fun r hr => sqrt_le_sqrt
          ((Nat.cast_le.mpr ((mem_range.mp hr).trans h).le).trans hsize)
      rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hd.le, sum_const, card_range,
        nsmul_eq_mul] at hs
      push_cast
      linarith
    obtain ⟨l,L,D,he⟩ := P.split_exists (t-b) (by omega)
    generalize hq : t - b = q at L D he
    cases he
    have hl : l = b := by omega
    subst l
    obtain ⟨n,hprev,hest⟩ := ih q (by omega) L (by omega)
    by_cases hg : (L.append D).diagonal A.init ≤ L.diagonal A.init + 2*b*δ*√(T:ℝ)
    · refine ⟨n, .small D hprev hg, ?_⟩
      push_cast
      linarith
    have hstep := L.diagonal_append_response D A.init
    have henergy : (b:ℝ)^2 * δ^2 * T < L.responseEnergy D A.init := by
      by_contra! hn
      have hs := Real.sqrt_le_sqrt hn
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_sq hd.le] at hs
      apply hg
      linarith
    refine ⟨n+b,.large D hprev (lt_of_not_ge hg) henergy,?_⟩
    have hu : L.responseEnergy D A.init ≤ (2 * b * √(T:ℝ))^2 := by
      apply (L.responseEnergy_le D A.init A.init_mass).trans
      have hh : (q:ℝ) + b ≤ T := by exact_mod_cast ht
      apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(b:ℝ)^2 by positivity)).trans_eq
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hs := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_sq (by positivity)] at hs
    push_cast
    linarith only [hstep,hest,hs,mul_nonneg (Nat.cast_nonneg b) (mul_nonneg hd.le (sqrt_nonneg (T:ℝ)))]

/-- A successful circuit with a cubic query budget must exhibit many
high-progress intervals at *every* admissible block length. There is
no restriction on the space, on the query encodings or on the measurements. -/
theorem many_progress_intervals {p C : ℝ} (hd : 0 < δ) (hscale : 64 * δ^2 * C^3 ≤ p)
    (ht : 1 ≤ T) (htime : (T:ℝ) ≤ C * (N:ℝ) ^ (1/3:ℝ))
    (hs : p ≤ collisionSuccess A) (hb : 1 ≤ b) (hsize : (b:ℝ) ≤ δ^2*T) :
    ∃ n, CountProgress A b δ A.circuit n ∧ δ * T ≤ (n:ℝ) := by
  obtain ⟨n,hcount,hdiag⟩ := progress_partition A hd hb hsize A.circuit le_rfl
  refine ⟨n,hcount,?_⟩
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hcube : (T:ℝ)^3 ≤ C^3 * N := by
    apply (pow_le_pow_left₀ (by positivity) htime 3).trans_eq
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hmass : (8*δ*T*√(T:ℝ))^2 ≤ (N:ℝ) * collisionSuccess A := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = 64*δ^2*(T:ℝ)^3 := by ring
      _ ≤ 64*δ^2*(C^3*N) := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (N:ℝ)*(64*δ^2*C^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hscale.trans hs) (by positivity)
  have hread : √((N:ℝ) * collisionSuccess A) ≤ √2 + A.circuit.diagonal A.init := by
    simpa only [collisionSuccess, Fintype.card_fin] using A.extract_diagonal id
  have hl := Real.sqrt_le_sqrt hmass
  rw [Real.sqrt_sq (by positivity)] at hl
  have he : 1 ≤ δ * √(T:ℝ) := by
    have hh := Real.sqrt_le_sqrt (hb'.trans hsize)
    rwa [Real.sqrt_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le] at hh
  have hbig : 1 ≤ δ*T*√(T:ℝ) := by
    rw [mul_right_comm]
    exact one_le_mul_of_one_le_of_one_le he ht'
  have htpos : 0 < (T:ℝ) := zero_lt_one.trans_le ht'
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr htpos)
  linarith only [hread,hl,hdiag,hbig,show √(2:ℝ) ≤ 2 by norm_num]

end
end Collision.CubeRoot
