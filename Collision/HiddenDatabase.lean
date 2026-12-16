module

public import Collision.QueryBound
import Mathlib.Tactic

/-! Local progress for the hidden-database potential in Lemma 5.5, specialized
to pairs. The uniform compressed cell acts on its nonblank components by adding
a common vector. Cauchy–Schwarz controls the resulting diagonal expectation by
the root mean square of the potential increments. -/

@[expose] public section

namespace Collision.HiddenDatabase

open Collision.QueryBound Collision.Extraction
open scoped BigOperators

variable {Y E : Type*} [Fintype Y] [Nonempty Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constant value on a blank cell has been subtracted. -/
noncomputable def potential (h : Y → ℝ) (f : Cell Y E) : ℝ := ∑ y, h y * ‖f (some y)‖ ^ 2

private theorem dotBound {ι : Type*} [Fintype ι] (a b : ι → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∑ i, a i ^ 2 ≤ A ^ 2) (hb : ∑ i, b i ^ 2 ≤ B ^ 2) :
    ∑ i, a i * b i ≤ A * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b).trans
    (mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

/-- One application of the actual compression involution increases the potential
by at most `8√u ‖f‖²` when the mean square label increment is at most `u`. -/
theorem compressDrift (h : Y → ℝ) {u : ℝ} (hu : 0 ≤ u) (hn : ∀ y, 0 ≤ h y)
    (hh : ∑ y, h y ^ 2 ≤ Fintype.card Y * u) (f : Cell Y E) :
    potential h (comp f) ≤ potential h f + 8 * Real.sqrt u * ‖f‖ ^ 2 := by
  let r := Real.sqrt (Fintype.card Y : ℝ)
  let z := Real.sqrt u
  let g := fun y => f (some y)
  let v := r⁻¹ • f none - mean g
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Fintype.card Y := Real.sq_sqrt (Nat.cast_nonneg _)
  have hz2 : z ^ 2 = u := Real.sq_sqrt hu
  have hf : ‖f none‖ ^ 2 + ∑ y, ‖g y‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  have hgs : 0 ≤ ∑ y, ‖g y‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hglob : ∑ y, ‖g y‖ ^ 2 ≤ ‖f‖ ^ 2 := by linarith [sq_nonneg ‖f none‖]
  have hblank : ‖f none‖ ≤ ‖f‖ := le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have hmean : r * ‖mean g‖ ≤ ‖f‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, hr2]
    exact (mean_energy_le g).trans hglob
  have hv : r * ‖v‖ ≤ 2 * ‖f‖ := by
    calc r * ‖v‖ ≤ r * (‖r⁻¹ • f none‖ + ‖mean g‖) := by gcongr; exact norm_sub_le ..
         _ = ‖f none‖ + r * ‖mean g‖ := by
           rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_add, ← mul_assoc,
             mul_inv_cancel₀ hr.ne', one_mul]
         _ ≤ 2 * ‖f‖ := by linarith
  have hh' : ∑ y, h y ^ 2 ≤ (r * z) ^ 2 := by simpa only [mul_pow, hr2, hz2] using hh
  have hcross := dotBound h (fun y => ‖g y‖) (mul_nonneg hr.le hz) (norm_nonneg f) hh' hglob
  have hsum : ∑ y, h y ≤ (r * z) * r := by
    simpa using dotBound h (fun _ => 1) (mul_nonneg hr.le hz) hr.le hh' (by simp [hr2])
  have hpoint (y : Y) : h y * ‖comp f (some y)‖ ^ 2 ≤
      h y * ‖g y‖ ^ 2 + 2 * ‖v‖ * (h y * ‖g y‖) + ‖v‖ ^ 2 * h y := by
    have heq : comp f (some y) = g y + v := by
      change (g y - mean g) + r⁻¹ • f none = g y + (r⁻¹ • f none - mean g)
      abel
    rw [heq]
    calc h y * ‖g y + v‖ ^ 2 ≤ h y * (‖g y‖ + ‖v‖) ^ 2 :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (g y) v) 2) (hn y)
         _ = _ := by ring
  have hraw := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpoint y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hraw
  apply hraw.trans
  change potential h f + 2 * ‖v‖ * _ + ‖v‖ ^ 2 * _ ≤ potential h f + 8 * z * ‖f‖ ^ 2
  calc _ ≤ potential h f + 2 * ‖v‖ * (r * z * ‖f‖) + ‖v‖ ^ 2 * (r * z * r) := by gcongr
       _ = potential h f + 2 * z * (r * ‖v‖) * ‖f‖ + z * (r * ‖v‖) ^ 2 := by ring
       _ ≤ potential h f + 2 * z * (2 * ‖f‖) * ‖f‖ + z * (2 * ‖f‖) ^ 2 := by gcongr
       _ = _ := by ring

/-- The ordinary controlled oracle leaves a diagonal potential invariant. The
two surrounding compressions therefore cost at most `16√u` per unit branch mass. -/
theorem queryDrift (h : Y → ℝ) {u : ℝ} (hu : 0 ≤ u) (hn : ∀ y, 0 ≤ h y)
    (hh : ∑ y, h y ^ 2 ≤ Fintype.card Y * u) (V : Option Y → E → E)
    (hV : ∀ y w, ‖V y w‖ = ‖w‖) (f : Cell Y E) :
    potential h (query V f) ≤ potential h f + 16 * Real.sqrt u * ‖f‖ ^ 2 := by
  let g := controlled V (comp f)
  have hg : ‖g‖ = ‖f‖ := by
    calc ‖g‖ = ‖comp f‖ := by simp only [g, PiLp.norm_eq_of_L2, controlled, hV]
         _ = ‖f‖ := norm_comp _
  have hp : potential h g = potential h (comp f) := by simp only [potential, g, controlled, PiLp.toLp_apply, hV]
  have h₁ := compressDrift h hu hn hh f
  have h₂ := compressDrift h hu hn hh g
  rw [hg, hp] at h₂
  change potential h (comp g) ≤ _
  linarith

variable {Ω X I : Type*} [Fintype Ω] [Fintype X] [Fintype I]

/-- Sampling a hidden address set charges a fraction `δ` of the query mass.
Only the one-address marginals of the mask enter this identity. -/
theorem maskedMass (p : Ω → ℝ) (hidden : Ω → X → Bool) (δ : ℝ)
    (marginal : ∀ x, (∑ ω, if hidden ω x then p ω else 0) = δ) (m : X → ℝ) :
    (∑ ω, p ω * ∑ x, if hidden ω x then m x else 0) = δ * ∑ x, m x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← marginal x, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun ω _ => by cases hidden ω x <;> simp)

/-- One active query averaged over the masks. `I` includes the outside oracle,
reference and all other cells. `branchMass` is its marginal after tracing those
registers out. Bad outside-data events can be assigned zero increment. -/
theorem maskedQueryDrift (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hidden : Ω → X → Bool)
    (δ u : ℝ) (hu : 0 ≤ u) (marginal : ∀ x, (∑ ω, if hidden ω x then p ω else 0) = δ)
    (f : Ω → X → I → Cell Y E) (m : X → ℝ)
    (branchMass : ∀ ω x, (∑ i, ‖f ω x i‖ ^ 2) = m x)
    (V : Ω → X → I → Option Y → E → E) (hV : ∀ ω x i a w, ‖V ω x i a w‖ = ‖w‖)
    (h : Ω → X → I → Y → ℝ) (hn : ∀ ω x i y, 0 ≤ h ω x i y)
    (hh : ∀ ω x i, ∑ y, h ω x i y ^ 2 ≤ Fintype.card Y * u) :
    (∑ ω, p ω * ∑ x, if hidden ω x then ∑ i,
      (potential (h ω x i) (query (V ω x i) (f ω x i)) - potential (h ω x i) (f ω x i))
      else 0) ≤ 16 * Real.sqrt u * δ * ∑ x, m x := by
  let c := 16 * Real.sqrt u
  calc _ ≤ ∑ ω, p ω * ∑ x, if hidden ω x then c * m x else 0 := by
         apply Finset.sum_le_sum
         intro ω _
         apply mul_le_mul_of_nonneg_left _ (hp ω)
         apply Finset.sum_le_sum
         intro x _
         split
         · rw [← branchMass ω x, Finset.mul_sum]
           exact Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.mpr
             (queryDrift _ hu (hn ω x i) (hh ω x i) _ (hV ω x i) _)
         · exact le_rfl
       _ = δ * ∑ x, c * m x := maskedMass _ _ _ marginal _
       _ = _ := by rw [← Finset.mul_sum]; dsimp [c]; ring

/-- Summing the masked one-query drift gives the `δt√u` term in (5.9).
The initial database has zero potential. -/
theorem prefixDrift (φ : ℕ → ℝ) (t : ℕ) {δ u : ℝ} (hzero : φ 0 = 0)
    (step : ∀ q < t, φ (q+1) - φ q ≤ 16 * Real.sqrt u * δ) :
    φ t ≤ 16 * δ * t * Real.sqrt u := by
  induction t with
  | zero => simp [hzero]
  | succ t ih =>
    have hprev := ih (fun q hq => step q (by omega))
    have hnext := step t (by omega)
    push_cast
    linarith

end Collision.HiddenDatabase
