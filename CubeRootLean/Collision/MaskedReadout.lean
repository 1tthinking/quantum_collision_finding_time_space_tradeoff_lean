module

public import Collision.HiddenReadout
public import Collision.HiddenBound
public import Collision.Influence

/-! Applying the hidden-database bound to a resampled incoming prefix. -/

@[expose] public section
namespace Collision.HiddenDatabase
open Finset Function PartialCompression Circuit
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder Classical
noncomputable section
variable {X Y B Ω W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype B] [Fintype Ω] [NormedAddCommGroup W] [InnerProductSpace ℂ W] {d : ℕ} [Nonempty (Fin d)]

omit [Nonempty (Fin d)] in
private theorem centered_resampling (f : (X → Y) → Register (Fin d)) (j : X) :
    (𝔼 H, 𝔼 z, ‖f (update H j z) - f H‖^2) = 2 * (𝔼 H, ‖centered j f H‖^2) := by
  rw [Degree.resample_energy]
  congr 1
  apply expect_congr rfl
  intro H _
  congr 2
  change f H - (𝔼 z, f (update H j z)) = f H - Extraction.mean (fun z => f (update H j z))
  congr 1
  simp only [Finset.expect, card_univ, Extraction.mean, ← NNRat.cast_smul_eq_nnqsmul ℝ, NNRat.cast_inv, NNRat.cast_natCast]

omit [Nonempty (Fin d)] in
private theorem centered_mass {t : ℕ} (P : Circuit X Y (Fin d) B t) (init : B → Fin d → ℂ) :
    (∑ j, ∑ h, 𝔼 H, ‖centered j (state P init h) H‖^2) ≤ 2*t*∑ b, mass (init b) := by
  have eq : Circuit.influence (fun H => P.run init H) =
      2*(∑ j, ∑ h, 𝔼 H, ‖centered j (state P init h) H‖^2) := by
    simp only [Circuit.influence, Finset.mul_sum, expect_sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro h _
    rw [← centered_resampling (state P init h) j]
    simp only [PiLp.norm_sq_eq_of_L2, state, mass, PiLp.sub_apply, Pi.sub_apply]
  linarith only [eq, P.influence_le init]

omit [Nonempty (Fin d)] in
private theorem mean_test (A : Y → Register (Fin d) →L[ℂ] W) (F : Y → Matrix (Fin d) (Fin d) ℂ)
    (q : ∀ y v, ‖A y v‖^2 = (inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (F y) v) v).re)
    (u : ℝ) (avg : ∑ y, F y ≤ (Fintype.card Y*u : ℝ) • 1) (v : Register (Fin d)) :
    (𝔼 y, ‖A y v‖^2) ≤ u*‖v‖^2 := by
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have hh := (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.le_iff.mp avg)).re_inner_nonneg_left v
  change 0 ≤ (inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) ((Fintype.card Y*u : ℝ) • 1 - ∑ y, F y) v) v).re at hh
  rw [map_sub, ← algebraMap_smul ℂ, map_smul, map_one, map_sum] at hh
  simp only [sub_apply, smul_apply, one_apply_eq_self, sum_apply, inner_sub_left, inner_smul_left,
    sum_inner, Complex.re_sum, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hh
  change 0 ≤ (Fintype.card Y*u) * RCLike.re (inner ℂ v v) - _ at hh
  rw [inner_self_eq_norm_sq] at hh
  simp_rw [q]; linarith

/-- The readout bound for the two terms of a resampled prefix difference.
A single outside-data effect family is tested at each hidden address. -/
theorem maskedReadout {t : ℕ} (P : Circuit X Y (Fin d) B t) (init : B → Fin d → ℂ)
    (hi : ∑ b, mass (init b) ≤ 1)
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (U : Ω → Finset X) (δ : ℝ) (hδ : 0 ≤ δ)
    (marginal : ∀ j, (∑ ω, if j ∈ U ω then p ω else 0) = δ)
    (A : Ω → Database X Y → Y → Register (Fin d) →L[ℂ] W)
    (F : Ω → Database X Y → Y → Matrix (Fin d) (Fin d) ℂ)
    (aLocal : ∀ ω j, j ∈ U ω → ∀ D a, A ω (update D j a) = A ω D)
    (fLocal : ∀ ω j, j ∈ U ω → ∀ D a, F ω (update D j a) = F ω D)
    (q : ∀ ω D y v, ‖A ω D y v‖^2 = (inner ℂ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (F ω D y) v) v).re)
    (h₀ : ∀ ω D y, 0 ≤ F ω D y) (h₁ : ∀ ω D y, F ω D y ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (avg : ∀ ω D, ∑ y, F ω D y ≤ (Fintype.card Y*u : ℝ) • 1) :
    (∑ ω, p ω * ∑ j ∈ U ω, 𝔼 H, 𝔼 a, ∑ h, ‖A ω (labelEmbedding X Y H) (H j)
      (P.prefixDelta init H j a h)‖^2) ≤
      2 * (Real.log d + (t:ℝ)*(16*Real.sqrt ((Real.exp 1-1)*u)*δ) + 2*t*δ*u) := by
  let n : ℝ := Fintype.card (X → Y)
  let v := state P init
  let E (j : X) := ∑ h, 𝔼 H, ‖centered j (v h) H‖^2
  let R (ω : Ω) := ∑ h, ∑ D, ‖weight (U ω) (fun _ => F ω D) D‖ * ‖encode (U ω).toList (v h) D‖^2
  let a (ω : Ω) (j : X) (h : History B t) := 𝔼 H, ‖A ω (labelEmbedding X Y H) (H j) (centered j (v h) H)‖^2
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have coord (ω : Ω) (j : X) (hj : j ∈ U ω) (h : History B t) :
      (𝔼 H, 𝔼 z, ‖A ω (labelEmbedding X Y H) (H j) (P.prefixDelta init H j z h)‖^2) ≤
      2*(a ω j h + u * (𝔼 H, ‖centered j (v h) H‖^2)) :=
    split_hidden_test (A ω) j (aLocal ω j hj) u (fun D w => mean_test _ _ (q ω D) u (avg ω D) w) (v h)
  have one (ω : Ω) :
      (∑ j ∈ U ω, 𝔼 H, 𝔼 z, ∑ h, ‖A ω (labelEmbedding X Y H) (H j) (P.prefixDelta init H j z h)‖^2) ≤
      2*(R ω / n + u * ∑ j ∈ U ω, E j) := by
    simp only [expect_sum_comm]
    apply (sum_le_sum fun j hj => sum_le_sum fun h _ => coord ω j hj h).trans
    simp only [← mul_sum, sum_add_distrib]
    gcongr
    dsimp [a, R, n]
    rw [sum_comm]
    simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
    gcongr with h
    exact centered_tests_le _ (A ω) (F ω) (aLocal ω) (q ω) (v h)
  have rb := hiddenPrefixBound P init p hp hp1 U δ hδ marginal (fun ω D _ => F ω D)
    (fun ω D j hj z => congrArg (fun f => fun _ : X => f) (fLocal ω j hj D z))
    (fun ω D _ => h₀ ω D) (fun ω D _ => h₁ ω D) u hu (fun ω D _ => avg ω D)
  let c := Real.log d + (t:ℝ)*(16*Real.sqrt ((Real.exp 1-1)*u)*δ)
  have ld : 0 ≤ Real.log d := Real.log_nonneg (by
    have hd : 0 < d := by simpa using Fintype.card_pos (α := Fin d)
    exact_mod_cast Nat.succ_le_of_lt hd)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have read : (∑ ω, p ω * (R ω / n)) ≤ c := by
    simp only [← mul_div_assoc, ← sum_div]
    rw [div_le_iff₀ hn]
    calc _ ≤ (n * ∑ b, mass (init b)) * c := rb
         _ ≤ (n*1)*c := by gcongr
         _ = _ := by ring
  have mE : (∑ ω, p ω * ∑ j ∈ U ω, E j) = δ * ∑ j, E j := by
    have he := maskedMass p (fun ω j => decide (j ∈ U ω)) δ (by simpa using marginal) E
    simpa only [decide_eq_true_eq, sum_ite_mem, univ_inter] using he
  have et : (∑ j, E j) ≤ 2*t := (centered_mass P init).trans (by
    calc _ ≤ (2:ℝ)*t*1 := by gcongr
         _ = _ := mul_one _)
  apply (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (one ω) (hp ω)).trans
  have eq (ω : Ω) : p ω * (2*(R ω/n + u*∑ j ∈ U ω, E j)) =
      2*(p ω*(R ω/n)) + (2*u)*(p ω*∑ j ∈ U ω, E j) := by ring
  simp only [eq, sum_add_distrib, ← Finset.mul_sum, mE]
  have uE := mul_le_mul_of_nonneg_left et (mul_nonneg hu hδ)
  dsimp [c] at read
  linarith

end
end Collision.HiddenDatabase
