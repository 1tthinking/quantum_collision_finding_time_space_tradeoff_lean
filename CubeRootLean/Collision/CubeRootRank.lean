module

public import Collision.Segments
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Matrix.PosDef

/-! # Rank of a tagged trajectory

The rows contain the initial state, each prequery state tagged by the oracle
value in its address sector, and the final state. All discarded indices
created during the interval remain on the rows. A path chooses a basis input
and a sector and value (or skip) at each query. The skip letter also carries
the earlier rows forward. This yields the rank estimate in `Kewen/right.tex`
without any dependence on the number of discarded indices.
-/

@[expose] public section
namespace Collision.Circuit
open Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype Q] [Fintype B] {b : ℕ}

/-- Input rows followed by the prequery rows. Each tag is an oracle value
or the skip symbol. -/
def TapeRow (Y Q B : Type) : ℕ → Type
  | 0 => Q
  | n+1 => TapeRow Y Q B n ⊕ (Outcomes B n × Q × Option Y)

instance (Y Q B : Type) [Fintype Y] [Fintype Q] [Fintype B] (n : ℕ) :
    Fintype (TapeRow Y Q B n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Q)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (TapeRow Y Q B n ⊕ (Outcomes B n × Q × Option Y)))

abbrev TrajectoryRow (Y Q B : Type) (n : ℕ) :=
  TapeRow Y Q B n ⊕ (Outcomes B n × Q)

variable [DecidableEq Y]

def tape (v : Q → ℂ) (H : X → Y) :
    {n : ℕ} → Circuit X Y Q B n → TapeRow Y Q B n → ℂ
  | _, .start, q => v q
  | _, .step D _ _, .inl j => D.tape v H j
  | _, .step D O _, .inr (u,q,y) =>
    if (O.address q).map H = y then D.runSegment v H u q else 0

/-- The trajectory before the fixed time and endpoint weights are applied. -/
def trajectory (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) :
    TrajectoryRow Y Q B b → ℂ :=
  Sum.elim (D.tape v H) (fun u => D.runSegment v H u.1 u.2)

variable [DecidableEq X]

private def preimageQ (O : Query X Y Q) (s : Option (X × Y)) (q : Q) : Q :=
  match s with
  | none => q
  | some (_, y) => (O.shift y).symm q

private def sectorStep (n : ℕ) (O : Query X Y Q) (K : Instrument Q Q B)
    (s : Option (X × Y)) (w : TrajectoryRow Y Q B n → ℂ) :
    TrajectoryRow Y Q B (n+1) → ℂ
  | .inl (.inl j) => if s = none then w (.inl j) else 0
  | .inl (.inr (u,q,y)) =>
    if O.address q = s.map Prod.fst ∧ s.map Prod.snd = y then w (.inr (u,q)) else 0
  | .inr ((u,k),q) =>
    K.map k (fun j => if O.address j = s.map Prod.fst then
      w (.inr (u,preimageQ O s j)) else 0) q

private def sectorMap (n : ℕ) (O : Query X Y Q) (K : Instrument Q Q B)
    (s : Option (X × Y)) :
    (TrajectoryRow Y Q B n → ℂ) →ₗ[ℂ] (TrajectoryRow Y Q B (n+1) → ℂ) where
  toFun := sectorStep n O K s
  map_add' a b := by
    funext r
    rcases r with ((j | ⟨u,q,y⟩) | ⟨⟨u,k⟩,q⟩)
    · simp only [sectorStep, Pi.add_apply]; split <;> simp
    · simp only [sectorStep, Pi.add_apply]; split <;> simp
    · simp only [sectorStep, Pi.add_apply]
      rw [← Pi.add_apply, ← map_add]
      refine congrFun (congrArg (K.map k) ?_) q
      funext j
      simp only [Pi.add_apply]; split <;> simp
  map_smul' c v := by
    funext r
    rcases r with ((j | ⟨u,q,y⟩) | ⟨⟨u,k⟩,q⟩)
    · simp only [sectorStep, Pi.smul_apply, RingHom.id_apply]; split <;> simp
    · simp only [sectorStep, Pi.smul_apply, RingHom.id_apply]; split <;> simp
    · simp only [sectorStep, Pi.smul_apply, RingHom.id_apply]
      have he (f : Q → ℂ) : c • K.map k f q = K.map k (c • f) q :=
        congrFun (map_smul (K.map k) c f).symm q
      rw [he]
      refine congrFun (congrArg (K.map k) ?_) q
      funext j
      simp only [Pi.smul_apply]; split <;> simp

private def letter (H : X → Y) (x : Option X) : Option (X × Y) :=
  x.map fun i => (i, H i)

omit [DecidableEq X] [DecidableEq Y] in
private theorem letter_fst (H : X → Y) (x : Option X) :
    (letter H x).map Prod.fst = x := by cases x <;> rfl

omit [DecidableEq X] [DecidableEq Y] in
private theorem letter_snd (H : X → Y) (x : Option X) :
    (letter H x).map Prod.snd = x.map H := by cases x <;> rfl

variable [Fintype X]

private theorem trajectory_step (D : Circuit X Y Q B b) (O : Query X Y Q)
    (K : Instrument Q Q B) (v : Q → ℂ) (H : X → Y) :
    (D.step O K).trajectory v H =
      ∑ x : Option X, sectorMap b O K (letter H x) (D.trajectory v H) := by
  funext r
  simp only [Finset.sum_apply]
  rcases r with ((j | ⟨u,q,y⟩) | ⟨⟨u,k⟩,q⟩)
  · change D.tape v H j = _
    simp [sectorMap, sectorStep, trajectory, letter]
  · change (if (O.address q).map H = y then D.runSegment v H u q else 0) = _
    simp only [sectorMap, LinearMap.coe_mk, AddHom.coe_mk, sectorStep, trajectory,
      Sum.elim_inr, letter_fst, letter_snd]
    rw [sum_eq_single (O.address q)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  · let a (x : Option X) (j : Q) := if O.address j = x then
      D.runSegment v H u (preimageQ O (letter H x) j) else 0
    have ha : ∑ x, a x = fun j => D.runSegment v H u ((O.perm H).symm j) := by
      funext j
      simp only [Finset.sum_apply, a, sum_ite_eq, mem_univ, ite_true]
      cases hx : O.address j <;> simp [letter, preimageQ, Query.perm, hx]
    simp only [sectorMap, LinearMap.coe_mk, AddHom.coe_mk, sectorStep, letter_fst,
      trajectory, Sum.elim_inr, runSegment]
    change _ = ∑ x, K.map k (a x) q
    rw [← ha, map_sum]
    simp only [Finset.sum_apply]

private def Path (X Y Q : Type) : ℕ → Type
  | 0 => Q
  | n+1 => Path X Y Q n × Option (X × Y)

private def paths (D : Circuit X Y Q B b) :
    Path X Y Q b → TrajectoryRow Y Q B b → ℂ := by
  classical
  induction D with
  | start => exact fun (i : Q) => Sum.elim (Pi.single i (1:ℂ) : Q → ℂ) (fun u => (Pi.single i (1:ℂ) : Q → ℂ) u.2)
  | @step n _ O K ih => exact fun r => sectorMap n O K r.2 (ih r.1)

private theorem trajectory_mem (D : Circuit X Y Q B b) (v : Q → ℂ) (H : X → Y) :
    D.trajectory v H ∈ Submodule.span ℂ (Set.range D.paths) := by
  classical
  induction D with
  | start =>
    have h : (start (B := B)).trajectory v H =
        ∑ i : Q, v i • (start (X := X) (Y := Y) (Q := Q) (B := B)).paths i := by
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply]
      rcases r with q | ⟨u,q⟩
      · exact (show ∀ j : Q, v j = ∑ i : Q, v i • (Pi.single i (1:ℂ) : Q → ℂ) j by
          intro j; simp [Pi.single_apply]) q
      · exact (show ∀ j : Q, v j = ∑ i : Q, v i • (Pi.single i (1:ℂ) : Q → ℂ) j by
          intro j; simp [Pi.single_apply]) q
    rw [h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  | @step n D O K ih =>
    rw [trajectory_step]
    refine Submodule.sum_mem _ fun x _ => ?_
    apply Submodule.mem_comap.mp
    refine (Submodule.span_le.mpr ?_) ih
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(i,letter H x), rfl⟩

variable [Fintype Y] {J R : Type}

private instance (X Y Q : Type) [Fintype X] [Fintype Y] [Fintype Q] (n : ℕ) :
    Fintype (Path X Y Q n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Q)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Path X Y Q n × Option (X × Y)))

omit [DecidableEq X] [DecidableEq Y] in
private theorem card_path (X Y Q : Type) [Fintype X] [Fintype Y] [Fintype Q] (n : ℕ) :
    Fintype.card (Path X Y Q n) =
      Fintype.card Q * (Fintype.card X * Fintype.card Y + 1)^n := by
  induction n with
  | zero =>
    change Fintype.card Q = _
    simp
  | succ n ih =>
    change Fintype.card (Path X Y Q n × Option (X × Y)) = _
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, ih, pow_succ, mul_assoc]

/-- Any family of columns, with a different input and oracle in each column,
fits in one common subspace. Fixed row maps include the time weights and
projection to any collection of rows. -/
theorem trajectory_span (D : Circuit X Y Q B b) (v : J → Q → ℂ) (H : J → X → Y)
    (F : (TrajectoryRow Y Q B b → ℂ) →ₗ[ℂ] (R → ℂ)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j => F (D.trajectory (v j) (H j))))) ≤
      Fintype.card Q * (Fintype.card X * Fintype.card Y + 1)^b := by
  let P := Submodule.span ℂ (Set.range D.paths)
  refine le_trans ?_ ((Submodule.finrank_map_le F P).trans
    ((finrank_range_le_card (R := ℂ) D.paths).trans_eq (card_path X Y Q b)))
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact Submodule.mem_map.mpr ⟨_, D.trajectory_mem (v j) (H j), rfl⟩

omit [DecidableEq Y] in
/-- Specialization to the endpoint, including all new Kraus outcomes. -/
theorem segment_span (D : Circuit X Y Q B b) (v : J → Q → ℂ) (H : J → X → Y) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (fun j =>
      fun u : Outcomes B b × Q => D.runSegment (v j) (H j) u.1 u.2))) ≤
      Fintype.card Q * (Fintype.card X * Fintype.card Y + 1)^b := by
  classical
  let F : (TrajectoryRow Y Q B b → ℂ) →ₗ[ℂ] (Outcomes B b × Q → ℂ) :=
    { toFun := fun w u => w (.inr u)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact D.trajectory_span v H F

/-- The columns can include the purifying spectator and the hidden table.
Their weights may be included directly in v. -/
def trajectoryMatrix (D : Circuit X Y Q B b) (v : J → Q → ℂ) (H : J → X → Y)
    (F : (TrajectoryRow Y Q B b → ℂ) →ₗ[ℂ] (R → ℂ)) : Matrix R J ℂ :=
  Matrix.of fun i j => F (D.trajectory (v j) (H j)) i

theorem trajectory_rank [Fintype J] (D : Circuit X Y Q B b) (v : J → Q → ℂ)
    (H : J → X → Y) (F : (TrajectoryRow Y Q B b → ℂ) →ₗ[ℂ] (R → ℂ)) :
    (D.trajectoryMatrix v H F).rank ≤
      Fintype.card Q * (Fintype.card X * Fintype.card Y + 1)^b := by
  rw [Matrix.rank_eq_finrank_span_cols]
  exact D.trajectory_span v H F

/-- Rank of the work state on a square oracle. The accessible dimension
is charged once at the cut, irrespective of the number of branches. -/
theorem work_rank [Fintype J] [Fintype R] {N d m S : ℕ}
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin m) b) (hd : d ≤ 2^S)
    (v : J → Fin d → ℂ) (H : J → Fin N → Fin N)
    (F : (TrajectoryRow (Fin N) (Fin d) (Fin m) b → ℂ) →ₗ[ℂ] (R → ℂ)) :
    let A := D.trajectoryMatrix v H F
    (A * A.conjTranspose).rank ≤ 2^S * (N^2 + 1)^b := by
  refine (Matrix.rank_mul_le_left ..).trans ((D.trajectory_rank v H F).trans ?_)
  simp only [Fintype.card_fin, sq]
  exact Nat.mul_le_mul_right _ hd

section Entropy
open scoped ComplexOrder
open Real

private theorem spectral_entropy [Fintype R] (p : R → ℝ) (hp : ∀ i, 0 ≤ p i)
    (M : ℕ) (hM : 0 < M) (hr : Fintype.card {i // p i ≠ 0} ≤ M) :
    (∑ i, -(p i) * log (p i)) + (∑ i, p i) ≤ (∑ i, p i) * log M + 1 := by
  have step (i : R) : -(p i) * log (p i) + p i ≤
      p i * log M + (if p i ≠ 0 then (M:ℝ)⁻¹ else 0) := by
    by_cases hi : p i = 0
    · simp [hi]
    have hpos := (hp i).lt_of_ne (Ne.symm hi)
    rw [ite_eq_left hi]
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by positivity : 0 < ((M:ℝ) * p i)⁻¹)) hpos.le
    rw [Real.log_inv, Real.log_mul (by positivity) hi, mul_sub,
      show p i * ((M:ℝ) * p i)⁻¹ = (M:ℝ)⁻¹ by field_simp] at h
    linarith only [h]
  rw [← sum_add_distrib]
  apply (sum_le_sum fun i _ => step i).trans
  rw [sum_add_distrib, ← sum_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [Fintype.card_subtype] at hr
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact_mod_cast hr

/-- Von Neumann entropy in nats, evaluated on the positive matrix A A*. -/
def workEntropy [Fintype R] [DecidableEq R] [Fintype J] (A : Matrix R J ℂ) : ℝ :=
  let p := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian.eigenvalues
  ∑ i, -(p i) * log (p i)

/-- The trace correction accommodates algorithms that leave failure
unreported. For a unit vector both copies of the trace cancel. -/
theorem work_entropy_trace [Fintype J] [Fintype R] [DecidableEq R] {N d m S : ℕ}
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin m) b) (hd : d ≤ 2^S)
    (v : J → Fin d → ℂ) (H : J → Fin N → Fin N)
    (F : (TrajectoryRow (Fin N) (Fin d) (Fin m) b → ℂ) →ₗ[ℂ] (R → ℂ)) :
    let A := D.trajectoryMatrix v H F
    let t := (A * A.conjTranspose).trace.re
    workEntropy A + t ≤ t * (S * log 2 + b * log ((N:ℝ)^2 + 1)) + 1 := by
  let A := D.trajectoryMatrix v H F
  have hA := Matrix.posSemidef_self_mul_conjTranspose A
  have hr := D.work_rank hd v H F
  change (A * A.conjTranspose).rank ≤ _ at hr
  rw [hA.isHermitian.rank_eq_card_non_zero_eigs] at hr
  have hh := spectral_entropy _ hA.eigenvalues_nonneg _ (by positivity) hr
  have ht : (A * A.conjTranspose).trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  dsimp only
  rw [ht]
  push_cast at hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  exact hh

/-- The entropy estimate (rank) for a normalized trajectory matrix. -/
theorem work_entropy [Fintype J] [Fintype R] [DecidableEq R] {N d m S : ℕ}
    (D : Circuit (Fin N) (Fin N) (Fin d) (Fin m) b) (hd : d ≤ 2^S)
    (v : J → Fin d → ℂ) (H : J → Fin N → Fin N)
    (F : (TrajectoryRow (Fin N) (Fin d) (Fin m) b → ℂ) →ₗ[ℂ] (R → ℂ))
    (h1 : let A := D.trajectoryMatrix v H F
          (A * A.conjTranspose).trace = 1) :
    workEntropy (D.trajectoryMatrix v H F) ≤ S * log 2 + b * log ((N:ℝ)^2 + 1) := by
  have h := D.work_entropy_trace hd v H F
  dsimp only at h h1
  simpa only [h1, Complex.one_re, one_mul, add_le_add_iff_right] using h

end Entropy
end
end Collision.Circuit
