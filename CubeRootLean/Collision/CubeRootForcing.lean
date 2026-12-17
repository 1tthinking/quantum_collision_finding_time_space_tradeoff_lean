module

public import Collision.CubeRootResponse
public import Collision.CubeRootMask

/-! # Propagating discrepancies through a query interval

This file proves the endpoint and discrepancy identities of `Kewen/right.tex`
for fixed addresses, table, label and prefix history. The remaining vector
indices record the Kraus outcomes inside the interval and the final register.
Every query discrepancy is entered before the corresponding instrument, so
its coordinates still have their own address sectors at the time of entry.
-/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B I : Type} [Fintype Q] [Fintype B] {t b : ℕ}

/-- Disjoint union of the sector coordinates before each instrument. -/
def ErrorIndex (B Q : Type) : ℕ → Type
  | 0 => Empty
  | n+1 => ErrorIndex B Q n ⊕ (Outcomes B n × Q)

instance (B Q : Type) [Fintype B] [Fintype Q] (n : ℕ) : Fintype (ErrorIndex B Q n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (ErrorIndex B Q n ⊕ (Outcomes B n × Q)))

/-- Add each discrepancy just after the query. All later steps use G. -/
def propagateRaw (G : X → Y) : {n : ℕ} → Circuit X Y Q B n →
    (ErrorIndex B Q n → ℂ) → Outcomes B n × Q → ℂ
  | _, .start, _, _ => 0
  | _, .step D O K, e, ((u,k),q) =>
    K.map k (shiftAt O G (fun j => D.propagateRaw G (fun l => e (.inl l)) (u,j)) +
      fun j => e (.inr (u,j))) q

/-- Real linearity permits averaging over masks before taking squared norms. -/
def propagate (D : Circuit X Y Q B b) (G : X → Y) :
    (ErrorIndex B Q b → ℂ) →ₗ[ℝ] (Outcomes B b × Q → ℂ) where
  toFun := D.propagateRaw G
  map_add' e f := by
    induction D with
    | start => simp [propagateRaw, funext_iff]
    | @step n D O K ih =>
      funext ⟨⟨u,k⟩,q⟩
      have he := ih (fun l => e (.inl l)) (fun l => f (.inl l))
      simp only [propagateRaw, Pi.add_apply]
      change K.map k (shiftAt O G (fun j => D.propagateRaw G
        ((fun l => e (.inl l)) + (fun l => f (.inl l))) (u,j)) + _) q = _
      rw [he]
      rw [← Pi.add_apply, ← map_add]
      refine congrFun (congrArg (K.map k) ?_) q
      funext j
      simp only [Pi.add_apply, shiftAt]
      exact add_add_add_comm _ _ _ _
  map_smul' r e := by
    induction D with
    | start => simp [propagateRaw, funext_iff]
    | @step n D O K ih =>
      funext ⟨⟨u,k⟩,q⟩
      have he := ih (fun l => e (.inl l))
      simp only [propagateRaw, Pi.smul_apply, RingHom.id_apply]
      change K.map k (shiftAt O G (fun j => D.propagateRaw G
        (r • (fun l => e (.inl l))) (u,j)) + _) q = _
      rw [he]
      have hs (v : Q → ℂ) : r • K.map k v q = K.map k (r • v) q :=
        congrFun (LinearMap.map_smul_of_tower (K.map k) r v).symm q
      rw [hs]
      refine congrFun (congrArg (K.map k) ?_) q
      funext j
      simp only [Pi.add_apply, shiftAt, Pi.smul_apply, smul_add, RingHom.id_apply]
      rfl

set_option maxHeartbeats 800000 in
theorem propagate_le (D : Circuit X Y Q B b) (G : X → Y) (e : ErrorIndex B Q b → ℂ) :
    mass (D.propagate G e) ≤ (b:ℝ) * mass e := by
  change mass (D.propagateRaw G e) ≤ _
  induction D with
  | start => simp [propagateRaw, mass]
  | @step n D O K ih =>
    let a : ErrorIndex B Q n → ℂ := fun l => e (.inl l)
    let c : Outcomes B n × Q → ℂ := fun l => e (.inr l)
    let f (u : Outcomes B n) := shiftAt O G (fun j => D.propagateRaw G a (u,j))
    let d (u : Outcomes B n) := fun j => c (u,j)
    have he : mass e = mass a + mass c := by
      exact Fintype.sum_sum_type (fun l : ErrorIndex B Q n ⊕ (Outcomes B n × Q) => ‖e l‖ ^ 2)
    have hf : (∑ u, mass (f u)) ≤ n * mass a := by
      simp only [f, shift_mass]
      simpa only [mass, Fintype.sum_prod_type] using ih a
    have hd : (∑ u, mass (d u)) = mass c :=
      (Fintype.sum_prod_type (fun l => ‖c l‖ ^ 2)).symm
    have hK : mass ((D.step O K).propagateRaw G e) ≤ ∑ u, mass (f u + d u) := by
      change (∑ v : (Outcomes B n × B) × Q,
        ‖K.map v.1.2 (f v.1.1 + d v.1.1) v.2‖ ^ 2) ≤ _
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact sum_le_sum fun u _ => K.trace_le (f u + d u)
    apply hK.trans
    rw [he, Nat.cast_add, Nat.cast_one]
    by_cases hn : n = 0
    · subst n
      cases D
      have hz (u : Outcomes B 0) : f u = 0 := rfl
      simp only [hz, zero_add, hd, Nat.cast_zero, one_mul]
      exact le_add_of_nonneg_left (by unfold mass; positivity)
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h := sum_le_sum (s := univ) fun u _ => add_mass (f u) (d u) n hn'.le
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hd] at h
    apply le_of_mul_le_mul_left _ hn'
    linarith only [h, mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (n:ℝ)+1)]

/-- Normalization of the discrepancy propagator to a contraction. -/
def errorMap (D : Circuit X Y Q B b) (G : X → Y) :
    (ErrorIndex B Q b → ℂ) →ₗ[ℝ] (Outcomes B b × Q → ℂ) :=
  (√(b:ℝ))⁻¹ • D.propagate G

private theorem mass_real_smul [Fintype I] (r : ℝ) (v : I → ℂ) :
    mass (r • v) = r^2 * mass v := by
  simp only [mass, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]

theorem errorMap_le (D : Circuit X Y Q B b) (G : X → Y) (e : ErrorIndex B Q b → ℂ) :
    mass (D.errorMap G e) ≤ mass e := by
  rw [errorMap, LinearMap.smul_apply, mass_real_smul, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg b)]
  by_cases hb : b = 0
  · subst b
    rw [Nat.cast_zero, inv_zero, zero_mul]
    unfold mass; positivity
  rw [inv_mul_le_iff₀ (by positivity : 0 < (b:ℝ))]
  exact D.propagate_le G e

theorem errorMap_scaled (D : Circuit X Y Q B b) (G : X → Y) (e : ErrorIndex B Q b → ℂ) :
    D.errorMap G ((-√(b:ℝ)) • e) = - D.propagate G e := by
  by_cases hb : b = 0
  · subst b
    cases D
    simp only [Nat.cast_zero, Real.sqrt_zero, neg_zero, zero_smul, map_zero]
    funext u
    exact (neg_zero : -(0:ℂ) = 0).symm
  rw [map_smul, errorMap, LinearMap.smul_apply, smul_smul, neg_mul,
    mul_inv_cancel₀ (by positivity : √(b:ℝ) ≠ 0), neg_one_smul]

variable [DecidableEq X]

/-- Evolve a difference of two runs. The input to the changed sector is x,
the difference starts at w₀, and the discrepancy is added before the
instrument in every slot. -/
def corrected (x : ResponseInput X Y Q B I) (p : AddressPair X) (H : X → Y)
    (z : Y) (h : I) (w₀ : Q → ℂ) : {n : ℕ} → Circuit X Y Q B n →
    (ErrorIndex B Q n → ℂ) → Outcomes B n × Q → ℂ
  | _, .start, _, (_,q) => w₀ q
  | _, .step D O K, e, ((u,k),q) =>
    let G := update H p.left z
    K.map k (shiftAt O (update G p.right z)
      (fun j => D.corrected x p H z h w₀ (fun l => e (.inl l)) (u,j)) +
      changed O G p.right z (x _ D H z p.left (h,u)) + fun j => e (.inr (u,j))) q

/-- Telescoping the approximate endpoint equation. -/
theorem corrected_eq (D : Circuit X Y Q B b) (x : ResponseInput X Y Q B I)
    (p : AddressPair X) (H : X → Y) (z : Y) (h : I) (w₀ : Q → ℂ) (e : ErrorIndex B Q b → ℂ) :
    let G := update (update H p.left z) p.right z
    D.corrected x p H z h w₀ e =
      (fun u : Outcomes B b × Q => D.forced x p H z (h,u.1) u.2) +
      (fun u => D.runSegment w₀ G u.1 u.2) + D.propagate G e := by
  dsimp only [propagate, LinearMap.coe_mk, AddHom.coe_mk]
  induction D with
  | start => funext u; simp [corrected, runSegment, propagateRaw, forced]
  | @step n D O K ih =>
    funext ⟨⟨u,k⟩,q⟩
    simp only [corrected, forced, runSegment, propagateRaw, diagWork, diagAdvance, ih,
      Pi.add_apply]
    rw [← Pi.add_apply, ← map_add, ← Pi.add_apply, ← map_add]
    refine congrFun (congrArg (K.map k) ?_) q
    funext j
    simp only [Pi.add_apply, shiftAt]
    abel

variable [Fintype Y]

/-- Equation (decompose), separating errors at the old record from errors
at all other addresses. The final contraction is independent of the mask. -/
theorem response_decompose (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (x : ResponseInput X Y Q B (History B t))
    (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t)
    (w₀ : Q → ℂ) (c e : ErrorIndex B Q b → ℂ) :
    let G := update (update H p.left z) p.right z
    (fun u : Outcomes B b × Q => L.response D init p H z (h,u.1) u.2) =
      (fun u => D.forced (fun n P => L.recordInput init n P - x n P) p H z (h,u.1) u.2) +
      (D.corrected x p H z h w₀ (c+e) - fun u => D.runSegment w₀ G u.1 u.2) +
      (-D.propagate G c) + D.errorMap G ((-√(b:ℝ)) • e) := by
  dsimp only
  rw [errorMap_scaled, corrected_eq, map_add, forced_sub]
  funext u
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, response]
  abel

/-- Bound the true response after averaging a mask-dependent comparison.
For each coordinate of e, a nonzero value requires the corresponding
address to be in the mask. No such saving is needed for c. -/
theorem response_mask {Ω : Type} [Fintype Ω] (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (p : AddressPair X) (H : X → Y) (z : Y) (h : History B t)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (r : ℝ)
    (x : Ω → ResponseInput X Y Q B (History B t)) (w₀ : Ω → Q → ℂ)
    (c e : Ω → ErrorIndex B Q b → ℂ)
    (hs : ∀ j, (∑ ω, if e ω j = 0 then 0 else w ω) ≤ 2*r) :
    mass (fun u : Outcomes B b × Q => L.response D init p H z (h,u.1) u.2) ≤
      4 * ((∑ ω, w ω * mass (fun u : Outcomes B b × Q =>
        D.forced (fun n P => L.recordInput init n P - x ω n P) p H z (h,u.1) u.2)) +
        (∑ ω, w ω * mass (D.corrected (x ω) p H z h (w₀ ω) (c ω + e ω) -
          fun u => D.runSegment (w₀ ω) (update (update H p.left z) p.right z) u.1 u.2)) +
        (b:ℝ) * (∑ ω, w ω * mass (c ω)) + 2*r * ((b:ℝ) * ∑ ω, w ω * mass (e ω))) := by
  let G := update (update H p.left z) p.right z
  let E := fun ω => (-√(b:ℝ)) • e ω
  have hs' (j) : (∑ ω, if E ω j = 0 then 0 else w ω) ≤ 2*r := by
    refine le_trans (sum_le_sum fun ω _ => ?_) (hs j)
    by_cases h : e ω j = 0
    · simp [E, h]
    · rw [ite_eq_right h]
      split <;> [exact hw ω; exact le_rfl]
  have he : (∑ ω, w ω * mass (E ω)) = (b:ℝ) * ∑ ω, w ω * mass (e ω) := by
    simp only [E, mass_real_smul, neg_sq, Real.sq_sqrt (Nat.cast_nonneg _), mul_sum]
    exact sum_congr rfl fun ω _ => mul_left_comm ..
  have hc : (∑ ω, w ω * mass (-D.propagate G (c ω))) ≤ (b:ℝ) * ∑ ω, w ω * mass (c ω) := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [mul_left_comm (b:ℝ), show mass (-D.propagate G (c ω)) =
      mass (D.propagate G (c ω)) by simp [mass]]
    exact mul_le_mul_of_nonneg_left (D.propagate_le G (c ω)) (hw ω)
  have hm := CubeRoot.mask_average w hw h1 r
    (fun u : Outcomes B b × Q => L.response D init p H z (h,u.1) u.2)
    (fun ω u => D.forced (fun n P => L.recordInput init n P - x ω n P) p H z (h,u.1) u.2)
    (fun ω => D.corrected (x ω) p H z h (w₀ ω) (c ω + e ω) -
      fun u => D.runSegment (w₀ ω) G u.1 u.2)
    (fun ω => -D.propagate G (c ω)) E (D.errorMap G) (D.errorMap_le G)
    (fun ω _ => L.response_decompose D init (x ω) p H z h (w₀ ω) (c ω) (e ω)) hs'
  rw [he] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hc) le_rfl) (by norm_num))

end
end Collision.Circuit
