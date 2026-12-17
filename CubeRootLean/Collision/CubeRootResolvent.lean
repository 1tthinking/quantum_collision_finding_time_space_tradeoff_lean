module

public import Collision.CubeRootChanges
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! # A single inverse for all partner changes

Step 4 of the simultaneous transition argument in `Kewen/right.tex`.
All estimates use squared Euclidean mass or squared Hilbert-Schmidt norm.
The row dimensions of the stacked changes and of their approximation may
be different.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Matrix
open scoped Matrix
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

namespace Resolvent

theorem mass_nonneg (x : I → ℂ) : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _

private theorem mass_zero (x : I → ℂ) (hx : mass x ≤ 0) : x = 0 := by
  have he := le_antisymm hx (mass_nonneg x)
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he i (mem_univ i)))

private def ip (x y : I → ℂ) : ℝ := (star x ⬝ᵥ y).re

private theorem ip_self (x : I → ℂ) : ip x x = mass x := by
  simp only [ip, dotProduct, mass, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private theorem ip_symm (x y : I → ℂ) : ip x y = ip y x := by
  rw [ip, ip, Matrix.star_dotProduct x y, Complex.star_def, Complex.conj_re]

private theorem ip_adj (G : Matrix J I ℂ) (x : I → ℂ) (y : J → ℂ) :
    ip x (Gᴴ *ᵥ y) = ip (G *ᵥ x) y := by
  rw [ip, ip, dotProduct_mulVec, star_mulVec]

private theorem young {a : ℝ} (ha : 0 ≤ a) (x y : I → ℂ) :
    2 * a * ip x y ≤ mass x + a^2 * mass y := by
  simp only [ip, dotProduct, Complex.re_sum, mass, mul_sum, ← sum_add_distrib, Pi.star_apply]
  refine sum_le_sum fun i _ => ?_
  have h := Complex.re_le_norm (star (x i) * y i)
  rw [norm_mul, norm_star] at h
  nlinarith only [mul_le_mul_of_nonneg_left h ha, sq_nonneg (‖x i‖ - a * ‖y i‖)]

variable {G : Matrix J I ℂ} {H : Matrix I I ℂ} {T : ℝ}

private theorem real_part (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G)) (x : I → ℂ) :
    ip x (H *ᵥ x) = mass (G *ᵥ x) := by
  have e : ip x (H *ᵥ x) + ip x (Hᴴ *ᵥ x) = 2 * ip x (Gᴴ *ᵥ (G *ᵥ x)) := by
    simp only [ip, ← Complex.add_re, ← dotProduct_add, ← add_mulVec, hG, smul_mulVec,
      dotProduct_smul, Complex.smul_re, smul_eq_mul, mulVec_mulVec]
  rw [ip_adj H, ip_symm (H *ᵥ x), ip_adj G, ip_self] at e
  linarith

variable [DecidableEq I]

/-- The energy identity for the equation `(1 + H/T) z = x`. -/
private theorem energy (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G))
    (z : I → ℂ) :
    T * mass z + mass (G *ᵥ z) = T * ip z ((1 + T⁻¹ • H) *ᵥ z) := by
  have e : ip z ((1 + T⁻¹ • H) *ᵥ z) = ip z z + T⁻¹ * ip z (H *ᵥ z) := by
    simp only [ip, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, Complex.smul_re, smul_eq_mul]
  rw [e, ip_self, real_part hG, mul_add, mul_inv_cancel_left₀ ht.ne']

private theorem normal (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G))
    (z x : I → ℂ) (hx : (1 + T⁻¹ • H) *ᵥ z = x) :
    mass z ≤ mass x ∧ mass (G *ᵥ z) ≤ T * mass x := by
  have e := energy ht hG z
  rw [hx] at e
  have h := mul_le_mul_of_nonneg_left (young zero_le_one z x) ht.le
  constructor
  · apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [h, e, mass_nonneg (G *ᵥ z)]
  · linarith only [h, e, mul_nonneg ht.le (mass_nonneg z), mass_nonneg (G *ᵥ z)]

theorem unit (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G)) :
    IsUnit (1 + T⁻¹ • H) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have eq : (1 + T⁻¹ • H) *ᵥ (x - y) = 0 := by rw [mulVec_sub, h, sub_self]
  exact sub_eq_zero.mp (mass_zero _ ((normal ht hG _ _ eq).1.trans_eq (by simp [mass])))

private theorem special (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G))
    (z : I → ℂ) (x : J → ℂ) (hx : (1 + T⁻¹ • H) *ᵥ z = Gᴴ *ᵥ x) :
    mass z ≤ T * mass x ∧ mass (G *ᵥ z) ≤ T^2 * mass x := by
  have e := energy ht hG z
  rw [hx, ip_adj] at e
  have h := young ht.le (G *ᵥ z) x
  constructor
  · apply (mul_le_mul_iff_right₀ ht).mp
    linarith only [h, e, mass_nonneg (G *ᵥ z), mul_nonneg ht.le (mass_nonneg z)]
  · linarith only [h, e, mul_nonneg ht.le (mass_nonneg z)]

end Resolvent

variable [DecidableEq I] {G : Matrix J I ℂ} {H B : Matrix I I ℂ} {T : ℝ}

/-- Bounds valid on every input, including inputs outside the support of C. -/
structure ResolventBounds (H : Matrix I I ℂ) (G : Matrix J I ℂ) (T : ℝ)
    (B : Matrix I I ℂ) : Prop where
  left : B * (1 + T⁻¹ • H) = 1
  right : (1 + T⁻¹ • H) * B = 1
  contract : ∀ x, mass (B *ᵥ x) ≤ mass x
  contract_adj : ∀ x, mass (Bᴴ *ᵥ x) ≤ mass x
  gb : ∀ x, mass ((G * B) *ᵥ x) ≤ T * mass x
  gb_adj : ∀ x, mass ((G * Bᴴ) *ᵥ x) ≤ T * mass x
  bg_adj : ∀ x, mass ((B * Gᴴ) *ᵥ x) ≤ T * mass x
  sandwich : ∀ x, mass ((G * B * Gᴴ) *ᵥ x) ≤ T^2 * mass x

theorem resolvent_bounds (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G)) :
    ResolventBounds H G T (1 + T⁻¹ • H)⁻¹ := by
  let A := 1 + T⁻¹ • H
  let B := A⁻¹
  have hu : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp (Resolvent.unit ht hG)
  have hr : A * B = 1 := A.mul_nonsing_inv hu
  have hl : B * A = 1 := A.nonsing_inv_mul hu
  have hr' : (1 + T⁻¹ • Hᴴ) * Bᴴ = 1 := by
    simpa only [A, conjTranspose_mul, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, star_trivial] using congrArg Matrix.conjTranspose hl
  have hG' : Hᴴ + (Hᴴ)ᴴ = (2:ℝ) • (Gᴴ * G) := by
    rw [conjTranspose_conjTranspose, add_comm, hG]
  have n (x) := Resolvent.normal ht hG (B *ᵥ x) x
    (by rw [mulVec_mulVec]; change (A * B) *ᵥ x = _; rw [hr, one_mulVec])
  have n' (x) := Resolvent.normal ht hG' (Bᴴ *ᵥ x) x
    (by rw [mulVec_mulVec, hr', one_mulVec])
  have s (x) := Resolvent.special ht hG ((B * Gᴴ) *ᵥ x) x
    (by rw [mulVec_mulVec, ← Matrix.mul_assoc]; change (A * B * Gᴴ) *ᵥ x = _; rw [hr, Matrix.one_mul])
  simp only [mulVec_mulVec, ← Matrix.mul_assoc] at n n' s
  exact ⟨hl, hr, fun x => (n x).1, fun x => (n' x).1, fun x => (n x).2,
    fun x => (n' x).2, fun x => (s x).1, fun x => (s x).2⟩

namespace Resolvent
omit [DecidableEq I]

theorem hs_adj (A : Matrix I J ℂ) : hs Aᴴ = hs A := by
  simp only [hs, mass, conjTranspose_apply, norm_star]
  exact sum_comm

theorem hs_scale (t : ℝ) (A : Matrix I J ℂ) : hs (t • A) = t^2 * hs A := by
  simp only [hs, mass, Matrix.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, Finset.mul_sum]

theorem hs_sub_le (A B : Matrix I J ℂ) : hs (A - B) ≤ 2 * (hs A + hs B) := by
  have hn : hs (-B) = hs B := by simp only [hs, mass, Matrix.neg_apply, norm_neg]
  rw [sub_eq_add_neg]
  exact (hs_add_le _ _).trans_eq (by rw [hn])

theorem hs_left {A : Matrix I J ℂ} {u : ℝ} (h : ∀ x, mass (A *ᵥ x) ≤ u * mass x)
    (P : Matrix J K ℂ) : hs (A * P) ≤ u * hs P := by
  have he {R : Type} [Fintype R] (M : Matrix R K ℂ) :
      hs M = ∑ k, mass (fun i => M i k) := sum_comm
  rw [he, he P, Finset.mul_sum]
  exact sum_le_sum fun k _ => h (fun j => P j k)

theorem hs_right {A : Matrix I J ℂ} {u : ℝ} (h : ∀ x, mass (Aᴴ *ᵥ x) ≤ u * mass x)
    (P : Matrix K I ℂ) : hs (P * A) ≤ u * hs P := by
  simpa only [← conjTranspose_mul, hs_adj] using hs_left h Pᴴ

theorem hs_dom {L : Type} [Fintype L] {V : Matrix I J ℂ} {G : Matrix L J ℂ}
    {u : ℝ} (h : ∀ x, mass (V *ᵥ x) ≤ u * mass (G *ᵥ x)) (P : Matrix J K ℂ) :
    hs (V * P) ≤ u * hs (G * P) := by
  have he {R : Type} [Fintype R] (M : Matrix R K ℂ) :
      hs M = ∑ k, mass (fun i => M i k) := sum_comm
  rw [he, he (G * P), Finset.mul_sum]
  exact sum_le_sum fun k _ => h (fun j => P j k)

end Resolvent

namespace ResolventBounds
open Resolvent

/-- A block projector commuting with H also commutes with the common inverse. -/
theorem commutes (hB : ResolventBounds H G T B) {P : Matrix I I ℂ}
    (hP : H * P = P * H) : B * P = P * B := by
  let A := 1 + T⁻¹ • H
  have h : P * A = A * P := by
    simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, hP, add_comm]
  calc
    B * P = B * (P * (A * B)) := by rw [show A * B = 1 from hB.right, Matrix.mul_one]
    _ = B * (A * P * B) := by rw [← Matrix.mul_assoc P, h]
    _ = P * B := by rw [Matrix.mul_assoc A, ← Matrix.mul_assoc B,
      show B * A = 1 from hB.left, Matrix.one_mul]

theorem scaled_diff (hB : ResolventBounds H G T B) (ht : 0 < T) :
    T • (1 - B) = B * H := by
  have e := hB.left
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at e
  have hs : T⁻¹ • (B * H) = 1 - B := eq_sub_of_add_eq' e
  rw [← hs, smul_inv_smul₀ ht.ne']

variable {C : Matrix I I ℂ} {F E : Matrix J I ℂ}

/-- The change of input in (sim1), after taking the adjoint. -/
theorem input (hB : ResolventBounds H G T B) (ht : 0 < T)
    (hF : H = Gᴴ * F) (hC : Cᴴ = C) :
    T * hs (C * (1 - Bᴴ)) ≤ hs (F * C) := by
  have he : T • ((1 - B) * C) = B * Gᴴ * (F * C) := by
    rw [← Matrix.smul_mul, hB.scaled_diff ht, hF]
    simp only [Matrix.mul_assoc]
  have h := hs_left hB.bg_adj (F * C)
  rw [← he, hs_scale] at h
  rw [← hs_adj (C * _), conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_conjTranspose, hC]
  apply (mul_le_mul_iff_right₀ ht).mp
  exact (show T * (T * hs ((1 - B) * C)) = T^2 * hs ((1 - B) * C) by ring).le.trans h

/-- The second identity of (comm) moves the common inverse across C. -/
theorem move (hB : ResolventBounds H G T B) (ht : 0 < T)
    (hE : H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G) :
    T • (B * C - C * Bᴴ) = B * (Eᴴ * G - Gᴴ * E) * Bᴴ := by
  have h := hB.scaled_diff ht
  have h' : T • (1 - Bᴴ) = Hᴴ * Bᴴ := by
    simpa only [conjTranspose_smul, star_trivial, conjTranspose_sub, conjTranspose_one,
      conjTranspose_mul] using congrArg Matrix.conjTranspose h
  have rev : Eᴴ * G - Gᴴ * E = C * Hᴴ - H * C := by
    simpa only [neg_sub] using congrArg Neg.neg hE.symm
  rw [rev, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc B (C * Hᴴ), Matrix.mul_assoc C, ← h',
    ← Matrix.mul_assoc B H, ← h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.one_mul, smul_sub, Matrix.mul_assoc]
  abel

/-- After stacking and left multiplication by G, the squared error of
moving the inverse is at most four times the squared comparison error. -/
theorem move_error (hB : ResolventBounds H G T B) (ht : 0 < T)
    (hE : H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G) :
    hs (G * (B * C - C * Bᴴ)) ≤ 4 * hs E := by
  have he : T • (G * (B * C - C * Bᴴ)) =
      G * B * (Eᴴ * (G * Bᴴ)) - G * B * Gᴴ * (E * Bᴴ) := by
    rw [← Matrix.mul_smul, hB.move ht hE]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have h1 : hs (Eᴴ * (G * Bᴴ)) ≤ T * hs E := by
    rw [← hs_adj (Eᴴ * _), conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose]
    exact hs_left hB.bg_adj _
  have h2 : hs (E * Bᴴ) ≤ hs E := by
    rw [← hs_adj (E * _), conjTranspose_mul, conjTranspose_conjTranspose]
    have h : hs (B * Eᴴ) ≤ 1 * hs Eᴴ := hs_left (fun x => by
      rw [one_mul]; exact hB.contract x) _
    simpa only [one_mul, hs_adj] using h
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  rw [← hs_scale, he]
  apply (hs_sub_le _ _).trans
  have h₁ := (hs_left hB.gb _).trans (mul_le_mul_of_nonneg_left h1 ht.le)
  have h₂ := (hs_left hB.sandwich _).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg T))
  linarith only [h₁, h₂]

end ResolventBounds

variable {F E : Matrix J I ℂ} {C : Matrix I I ℂ} {a : ℝ}

/-- The final simultaneous transition estimate, given the two identities
of (comm) and the pointwise domination from (average). The rows of U
and V stack the partner outputs, while G, F and E may have more rows. -/
theorem simultaneous_inverse {U V : Matrix K I ℂ}
    (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G)) (hF : H = Gᴴ * F)
    (hE : H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G) (hC : Cᴴ = C)
    (ha : 0 ≤ a) (havg : ∀ x, mass (V *ᵥ x) ≤ a * mass (G *ᵥ x)) :
    let B := (1 + T⁻¹ • H)⁻¹
    ResolventBounds H G T B ∧
    T * hs (C * (1 - Bᴴ)) ≤ hs (F * C) ∧
    hs (G * (B * C - C * Bᴴ)) ≤ 4 * hs E ∧
    (∀ x, mass ((V * B) *ᵥ x) ≤ a * T * mass x) ∧
    hs (V * B * C - U * C * Bᴴ) ≤ 8 * a * hs E + 2 * hs (V * C - U * C) := by
  let B := (1 + T⁻¹ • H)⁻¹
  have hB : ResolventBounds H G T B := resolvent_bounds ht hG
  have herr := hB.move_error ht hE
  refine ⟨hB, hB.input ht hF hC, herr, ?_, ?_⟩
  · intro x
    rw [← mulVec_mulVec, mul_assoc a]
    exact (havg _).trans (mul_le_mul_of_nonneg_left
      (by rw [mulVec_mulVec]; exact hB.gb x) ha)
  · have he : V * B * C - U * C * Bᴴ =
        V * (B * C - C * Bᴴ) + (V * C - U * C) * Bᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have h1 := (Resolvent.hs_dom havg _).trans (mul_le_mul_of_nonneg_left herr ha)
    have h2 : hs ((V * C - U * C) * Bᴴ) ≤ 1 * hs (V * C - U * C) := by
      apply Resolvent.hs_right
      intro x
      rw [conjTranspose_conjTranspose, one_mul]
      exact hB.contract x
    rw [he]
    apply (hs_add_le _ _).trans
    linarith only [h1, h2]

namespace Resolvent

/-- Form the matrix whose row groups are the visible partners. -/
def stack (V : K → Matrix I I ℂ) : Matrix (K × I) I ℂ :=
  Matrix.of fun p i => V p.1 p.2 i

omit [DecidableEq I] in
theorem stack_mass (V : K → Matrix I I ℂ) (x : I → ℂ) :
    mass (stack V *ᵥ x) = ∑ k, mass (V k *ᵥ x) := by
  rw [mass, Fintype.sum_prod_type]
  rfl

omit [Fintype K] [DecidableEq I] in
theorem stack_mul (V : K → Matrix I I ℂ) (A : Matrix I I ℂ) :
    stack V * A = stack (fun k => V k * A) := rfl

omit [DecidableEq I] in
theorem stack_error (U V : K → Matrix I I ℂ) :
    hs (stack V - stack U) = ∑ k, hs (V k - U k) := by
  rw [hs, Fintype.sum_prod_type]
  rfl

end Resolvent

/-- Indexed version of (sim1) and (sim2). The same B is used at every k. -/
theorem simultaneous_partners {U V : K → Matrix I I ℂ}
    (ht : 0 < T) (hG : H + Hᴴ = (2:ℝ) • (Gᴴ * G)) (hF : H = Gᴴ * F)
    (hE : H * C - C * Hᴴ = Gᴴ * E - Eᴴ * G) (hC : Cᴴ = C)
    (ha : 0 ≤ a) (havg : ∀ x, ∑ k, mass (V k *ᵥ x) ≤ a * mass (G *ᵥ x)) :
    let B := (1 + T⁻¹ • H)⁻¹
    let Z := fun k => V k * B
    ResolventBounds H G T B ∧
    T * hs (C * (1 - Bᴴ)) ≤ hs (F * C) ∧
    LeftCap Z (a * T) ∧
    (∑ k, hs (Z k * C - U k * C * Bᴴ)) ≤
      8 * a * hs E + 2 * ∑ k, hs (V k * C - U k * C) := by
  obtain ⟨hB, hin, _, hcap, herr⟩ := simultaneous_inverse
    (U := Resolvent.stack U) (V := Resolvent.stack V) ht hG hF hE hC ha
    (fun x => by rw [Resolvent.stack_mass]; exact havg x)
  refine ⟨hB, hin, ?_, ?_⟩
  · intro x
    simpa only [Resolvent.stack_mul, Resolvent.stack_mass] using hcap x
  · simpa only [Resolvent.stack_mul, Resolvent.stack_error] using herr

end
end Collision.CubeRoot
