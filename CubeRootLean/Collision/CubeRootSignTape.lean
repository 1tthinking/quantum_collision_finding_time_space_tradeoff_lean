module

public import Collision.CubeRootWeights
import Mathlib.Tactic

/-! # Sign tags in a query basis

Apply a fixed change of basis within the address sectors of each prequery
vector. Then sum the label rows with the same sign, leaving skips separate.
On a physical trajectory only one label contributes at any given coordinate,
so this linear map preserves the trajectory's weighted mass. No assertion
of isometry on general superpositions of trajectories is needed.
-/

@[expose] public section
namespace Collision.Circuit
open Finset
noncomputable section

variable {X Y Q B J : Type} {n b : ℕ} [Fintype Q] [Fintype B]

/-- The oracle access at the indicated query slot. -/
def queryAt : {n : ℕ} → Circuit X Y Q B n → Fin n → Query X Y Q
  | _, .start, t => Fin.elim0 t
  | _, .step D O _, t =>
    Fin.lastCases (motive := fun _ => Query X Y Q) O D.queryAt t

@[simp] theorem queryAt_castSucc (D : Circuit X Y Q B n) (O : Query X Y Q)
    (K : Instrument Q Q B) (t : Fin n) :
    (D.step O K).queryAt t.castSucc = D.queryAt t := by simp [queryAt]

@[simp] theorem queryAt_last (D : Circuit X Y Q B n) (O : Query X Y Q)
    (K : Instrument Q Q B) :
    (D.step O K).queryAt (Fin.last n) = O := by simp [queryAt]

/-- The address of a basis coordinate at the indicated query slot. -/
def addressAt (D : Circuit X Y Q B n) (t : Fin n) : Q → Option X :=
  (D.queryAt t).address

@[simp] theorem addressAt_castSucc (D : Circuit X Y Q B n) (O : Query X Y Q)
    (K : Instrument Q Q B) (t : Fin n) :
    (D.step O K).addressAt t.castSucc = D.addressAt t := by simp [addressAt]

@[simp] theorem addressAt_last (D : Circuit X Y Q B n) (O : Query X Y Q)
    (K : Instrument Q Q B) :
    (D.step O K).addressAt (Fin.last n) = O.address := by simp [addressAt]

variable [Fintype Y]

/-- Change basis separately for each label, then merge labels by the
sign of the resulting coordinate. -/
def mergeSigns (basis : (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (sign : Q → Y → Bool) :
    (Q × Option Y → ℂ) →ₗ[ℂ] (Q × Option Bool → ℂ) where
  toFun w p := ∑ y : Option Y, if y.map (sign p.1) = p.2 then
    basis (fun j => w (j,y)) p.1 else 0
  map_add' v w := by
    funext p
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    split
    · exact congrFun (map_add basis (fun j => v (j,y)) (fun j => w (j,y))) p.1
    · simp
  map_smul' c v := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    apply sum_congr rfl
    intro y _
    split
    · exact congrFun (map_smul basis c (fun j => v (j,y))) p.1
    · simp

/-- Convert every prequery row, keeping the input at the start of the tape. -/
def signTape (Y Q B : Type) [Fintype Y] : (n : ℕ) →
    (Fin n → (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) → (Fin n → Q → Y → Bool) →
    (TapeRow Y Q B n → ℂ) →ₗ[ℂ] (TapeRow Bool Q B n → ℂ)
  | 0, _, _ => LinearMap.id
  | n+1, basis, sign =>
    let prev := signTape Y Q B n (fun t => basis t.castSucc) (fun t => sign t.castSucc)
    let slot := mergeSigns (basis (Fin.last n)) (sign (Fin.last n))
    { toFun := fun w => Sum.elim (prev (fun i => w (.inl i)))
        (fun p => slot (fun j => w (.inr (p.1,j))) p.2)
      map_add' := by
        intro v w
        funext i
        rcases i with i | ⟨u,p⟩
        · exact congrFun (map_add prev (fun j => v (.inl j)) (fun j => w (.inl j))) i
        · exact congrFun (map_add slot (fun j => v (.inr (u,j))) (fun j => w (.inr (u,j)))) p
      map_smul' := by
        intro c v
        funext i
        rcases i with i | ⟨u,p⟩
        · exact congrFun (map_smul prev c (fun j => v (.inl j))) i
        · exact congrFun (map_smul slot c (fun j => v (.inr (u,j)))) p }

/-- The fixed row map includes the trajectory weights and keeps the final
state unchanged apart from its endpoint weight. -/
def signRows (Y Q B : Type) [Fintype Y] (b : ℕ)
    (basis : Fin b → (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (sign : Fin b → Q → Y → Bool) :
    (TrajectoryRow Y Q B b → ℂ) →ₗ[ℂ] (TrajectoryRow Bool Q B b → ℂ) :=
  let raw : (TrajectoryRow Y Q B b → ℂ) →ₗ[ℂ] (TrajectoryRow Bool Q B b → ℂ) :=
    { toFun := fun w => Sum.elim (signTape Y Q B b basis sign (fun i => w (.inl i)))
        (fun p => w (.inr p))
      map_add' := by
        intro v w
        funext r
        rcases r with i | p
        · exact congrFun (map_add (signTape Y Q B b basis sign)
            (fun j => v (.inl j)) (fun j => w (.inl j))) i
        · rfl
      map_smul' := by
        intro c v
        funext r
        rcases r with i | p
        · exact congrFun (map_smul (signTape Y Q B b basis sign) c (fun j => v (.inl j))) i
        · rfl }
  (trajectoryWeights Bool Q B b).comp raw

variable [DecidableEq Y]

theorem signTape_last (D : Circuit X Y Q B n) (O : Query X Y Q) (K : Instrument Q Q B)
    (basis : Fin (n+1) → (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (sign : Fin (n+1) → Q → Y → Bool)
    (v : Q → ℂ) (H : X → Y)
    (ok : ∀ (w : Q → ℂ) q (y : Option Y), basis (Fin.last n)
      (fun j => if (O.address j).map H = y then w j else 0) q =
      if (O.address q).map H = y then basis (Fin.last n) w q else 0)
    (u : Outcomes B n) (q : Q) (s : Option Bool) :
    signTape Y Q B (n+1) basis sign ((D.step O K).tape v H) (.inr (u,q,s)) =
      if ((O.address q).map H).map (sign (Fin.last n) q) = s then
        basis (Fin.last n) (D.runSegment v H u) q else 0 := by
  change (∑ y : Option Y, if y.map (sign (Fin.last n) q) = s then
    basis (Fin.last n) (fun j => if (O.address j).map H = y then D.runSegment v H u j else 0) q
    else 0) = _
  rw [sum_eq_single ((O.address q).map H)]
  · rw [ok (D.runSegment v H u), ite_eq_left rfl]
  · intro y _ hy
    rw [ok (D.runSegment v H u)]
    simp [Ne.symm hy]
  · simp

private theorem tag_mass {A : Type} [Fintype A] [DecidableEq A] (c : ℝ) (f : Q → A)
    (v : Q → ℂ) :
    (∑ p : Q × A, ‖c • (if f p.1 = p.2 then v p.1 else 0)‖^2) = c^2 * mass v := by
  rw [Fintype.sum_prod_type, mass, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single (f q)]
  · simp [mul_pow]
  · intro y _ h
    simp [Ne.symm h]
  · simp

variable (D : Circuit X Y Q B n)
  (basis : Fin n → (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) (sign : Fin n → Q → Y → Bool)
  (iso : ∀ t v, mass (basis t v) = mass v)
  (basis_ok : ∀ t (H : X → Y) (v : Q → ℂ) q (y : Option Y),
    basis t (fun j => if (D.addressAt t j).map H = y then v j else 0) q =
      if (D.addressAt t q).map H = y then basis t v q else 0)

include iso basis_ok

private theorem signTape_mass (v : Q → ℂ) (H : X → Y) (b : ℕ) :
    (∑ i, ‖tapeScale b i • signTape Y Q B n basis sign (D.tape v H) i‖^2) =
    ∑ i, ‖tapeScale b i • D.tape v H i‖^2 := by
  induction D with
  | start => rfl
  | @step k D O K ih =>
    change (∑ i : TapeRow Bool Q B k ⊕ (Outcomes B k × Q × Option Bool),
      ‖tapeScale (n := k+1) b i • signTape Y Q B (k+1) basis sign
        ((D.step O K).tape v H) i‖^2) =
      ∑ i : TapeRow Y Q B k ⊕ (Outcomes B k × Q × Option Y),
        ‖tapeScale (n := k+1) b i • (D.step O K).tape v H i‖^2
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    apply congrArg₂ (· + ·)
    · exact ih (fun t => basis t.castSucc) (fun t => sign t.castSucc)
        (fun t => iso t.castSucc) (fun t => by simpa using basis_ok t.castSucc)
    · have ok := basis_ok (Fin.last k) H
      simp only [addressAt_last] at ok
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ => ?_
      simp only [tapeScale, D.signTape_last O K basis sign v H ok, tape]
      exact (tag_mass _ (fun q => ((O.address q).map H).map (sign (Fin.last k) q))
        (basis (Fin.last k) (D.runSegment v H u))).trans
          ((congrArg (_ * ·) (iso (Fin.last k) (D.runSegment v H u))).trans
            (tag_mass _ (fun q => (O.address q).map H) (D.runSegment v H u)).symm)

/-- After a sector-preserving isometry, each basis coordinate of a true
trajectory still has only one physical tag. Merging the tags loses no mass. -/
theorem signRows_mass (v : Q → ℂ) (H : X → Y) :
    mass (signRows Y Q B n basis sign (D.trajectory v H)) =
      mass (trajectoryWeights Y Q B n (D.trajectory v H)) := by
  rw [mass, mass, Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (D.signTape_mass basis sign iso basis_ok v H n) rfl

/-- Subnormalization of the work state with one sign bit per active query. -/
theorem signRows_trace [Fintype J] (v : J → Q → ℂ)
    (hv : ∑ j, mass (v j) ≤ 1) (H : X → Y) :
    let A := D.trajectoryMatrix v (fun _ => H) (signRows Y Q B n basis sign)
    (A * A.conjTranspose).trace.re ≤ 1 := by
  dsimp only
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [sum_comm]
  exact (sum_le_sum fun j _ => (D.signRows_mass basis sign iso basis_ok (v j) H).le.trans
    (D.weighted_mass (v j) H)).trans hv

end
end Collision.Circuit
