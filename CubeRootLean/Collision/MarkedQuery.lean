module

public import Collision.Erasure

/-! A distinguished hybrid slot for a fixed proposal table. At that slot copy the
active address into a tag and insert half the difference of the two responses.
The remaining slots use the table reprogrammed at the tagged address. -/

@[expose] public section
namespace Collision.MarkedQuery
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Q] [Fintype B]

abbrev Tagged (X Q : Type) := Option X × Q

def coeff (r s : ℕ) (O : Query X Y Q) (H : X → Y) (Z : X → Y)
    (v : Tagged X Q → ℂ) (k : Tagged X Q) : ℂ :=
  let row (a : Option X) := fun q => v (a,q)
  if s < r then shiftAt O H (row k.1) k.2
  else if s = r then k.1.elim 0 (fun i => (2:ℂ)⁻¹ * changed O H i (Z i) (row none) k.2)
  else shiftAt O (k.1.elim H (fun i => update H i (Z i))) (row k.1) k.2

/-- The marked oracle transformation, linear on the register and the extra tag. -/
def route (r s : ℕ) (O : Query X Y Q) (H : X → Y) (Z : X → Y) :
    (Tagged X Q → ℂ) →ₗ[ℂ] (Tagged X Q → ℂ) where
  toFun := coeff r s O H Z
  map_add' v w := by
    funext ⟨a,q⟩
    cases a <;> simp [coeff, shiftAt, changed]
    all_goals split_ifs <;> simp_all
    ring
  map_smul' c v := by
    funext ⟨a,q⟩
    cases a <;> simp [coeff, shiftAt, changed]
    split_ifs <;> simp_all
    ring

private theorem sector_path (O : Query X Y Q) (H : X → Y) (Z : X → Y) (v : Q → ℂ) :
    (∑ i, mass (fun q => (2:ℂ)⁻¹ * changed O H i (Z i) v q)) ≤ mass v := by
  have he (i : X) : mass (fun q => (2:ℂ)⁻¹ * changed O H i (Z i) v q) =
      1/4 * mass (changed O H i (Z i) v) := by
    simp [mass, mul_pow, mul_sum, div_eq_mul_inv]
    norm_num
  simp only [he, ← mul_sum]
  have h := sum_le_sum (s := univ) fun i _ => mass_changed O H i (Z i) v
  rw [← mul_sum] at h
  linarith [O.sum_sector_le v]

theorem route_contract (r s : ℕ) (O : Query X Y Q) (H : X → Y) (Z : X → Y) (v : Tagged X Q → ℂ) :
    mass (route r s O H Z v) ≤ mass v := by
  let row (a : Option X) := fun q => v (a,q)
  change mass (coeff r s O H Z v) ≤ _
  unfold mass
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases he : s < r
  · simp only [coeff, he, ite_true]; exact le_of_eq (sum_congr rfl fun a _ => shift_mass O H (row a))
  by_cases hm : s = r
  · simp only [coeff, hm, ite_true]
    rw [Fintype.sum_option, Fintype.sum_option]
    simpa [row, mass] using (sector_path O H Z (row none)).trans
      (by exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun q _ => sq_nonneg ‖v (some i,q)‖))
  · simp only [coeff, he, hm, ite_false]
    exact le_of_eq (sum_congr rfl fun a _ => shift_mass O _ (row a))

def taggedMap (L : (Q → ℂ) →ₗ[ℂ] (Q → ℂ)) :
    (Tagged X Q → ℂ) →ₗ[ℂ] (Tagged X Q → ℂ) where
  toFun v k := L (fun q => v (k.1,q)) k.2
  map_add' v w := by
    funext ⟨a,q⟩
    exact congrFun (L.map_add (fun q => v (a,q)) (fun q => w (a,q))) q
  map_smul' c v := by
    funext ⟨a,q⟩
    exact congrFun (L.map_smul c (fun q => v (a,q))) q

omit [DecidableEq X] in
theorem tagged_contract (K : Instrument Q Q B) (v : Tagged X Q → ℂ) :
    (∑ b, mass (taggedMap (K.map b) v)) ≤ mass v := by
  simp only [mass, Fintype.sum_prod_type]
  rw [sum_comm]
  exact sum_le_sum fun a _ => K.trace_le (fun q => v (a,q))

/-- Fixed marked slot followed by the oracle-independent instrument. -/
def instrument (r s : ℕ) (O : Query X Y Q) (K : Instrument Q Q B) (H : X → Y) (Z : X → Y) :
    Instrument (Tagged X Q) (Tagged X Q) B where
  map b := (taggedMap (K.map b)).comp (route r s O H Z)
  trace_le v := (tagged_contract K _).trans (route_contract r s O H Z v)

def addressQuery (O : Query X Y Q) : Query X Unit (Tagged X Q) :=
  ⟨fun k => O.address k.2, fun _ => Equiv.refl _, fun _ _ => rfl⟩

omit [Fintype X] [DecidableEq X] [Fintype Q] in
@[simp] theorem addressQuery_back (O : Query X Y Q) (G : X → Unit) (q : Tagged X Q) :
    ((addressQuery O).perm G).symm q = q := by
  cases h : O.address q.2 <;> simp [Query.perm, addressQuery, h]

/-- The fixed-oracle marked calculation as an ordinary circuit. The query sector
records the original address so that `avoid j` erases the same histories. -/
def circuit (r : ℕ) (H : X → Y) (Z : X → Y) : {n : ℕ} → Circuit X Y Q B n → Circuit X Unit (Tagged X Q) B n
  | _, .start => .start
  | _, .step (t := s) P O K => .step (circuit r H Z P)
      (addressQuery O) (instrument r s O K H Z)

/-- All amplitude starts in the unmarked tag. -/
def input (init : B → Q → ℂ) (h : B) (k : Tagged X Q) : ℂ := k.1.elim (init h k.2) (fun _ => 0)

/-- Amplitude row for a specified tag in the marked calculation. -/
def row {n : ℕ} (r : ℕ) (H : X → Y) (Z : X → Y) (P : Circuit X Y Q B n)
    (init : B → Q → ℂ) (h : History B n) (a : Option X) (q : Q) : ℂ :=
  (circuit r H Z P).run (input init) (fun _ => ()) h (a,q)

omit [DecidableEq X] [Fintype B] in
theorem input_mass (init : B → Q → ℂ) (h : B) : mass (input (X := X) init h) = mass (init h) := by
  simp [mass, Fintype.sum_prod_type, Fintype.sum_option, input]

theorem row_step {s : ℕ} (r : ℕ) (H : X → Y) (Z : X → Y) (P : Circuit X Y Q B s)
    (O : Query X Y Q) (K : Instrument Q Q B) (init : B → Q → ℂ) (h : History B s) (b : B) (a : Option X) :
    row r H Z (P.step O K) init (h,b) a = K.map b (fun q =>
      coeff r s O H Z (fun k => row r H Z P init h k.1 k.2) (a,q)) := by
  funext q
  simp [row, circuit, Circuit.run, instrument, taggedMap, route]

private theorem before {s : ℕ} (r : ℕ) (H : X → Y) (Z : X → Y) (P : Circuit X Y Q B s)
    (hs : s ≤ r) (init : B → Q → ℂ) (h : History B s) :
    row r H Z P init h none = P.run init H h := by
  induction P with
  | start => rfl
  | @step s P O K ih =>
    obtain ⟨h,b⟩ := h
    rw [row_step]
    simp [coeff, show s < r by omega, ih (by omega : s ≤ r), Circuit.run, shiftAt]

/-- Telescoping the oracle replacement across all possible distinguished slots (4.8). -/
theorem telescope {s : ℕ} (H : X → Y) (Z : X → Y) (P : Circuit X Y Q B s)
    (init : B → Q → ℂ) (h : History B s) (i : X) :
    (∑ r ∈ range s, row r H Z P init h (some i)) =
      (2:ℂ)⁻¹ • (P.run init (update H i (Z i)) h - P.run init H h) := by
  induction P with
  | start => simp [Circuit.run]
  | @step s P O K ih =>
    obtain ⟨h,b⟩ := h
    let G := update H i (Z i)
    have hpost (r : ℕ) (hr : r ∈ range s) : row r H Z (P.step O K) init (h,b) (some i) =
        K.map b (shiftAt O G (row r H Z P init h (some i))) := by
      rw [row_step]
      have hrs := mem_range.mp hr
      simp only [coeff, G, ite_eq_right (by omega : ¬ s < r), ite_eq_right (by omega : s ≠ r), Option.elim_some]
    have hmark : row s H Z (P.step O K) init (h,b) (some i) =
        K.map b ((2:ℂ)⁻¹ • changed O H i (Z i) (P.run init H h)) := by
      rw [row_step]; simp only [coeff, lt_irrefl, ite_false, ite_true, Option.elim_some, before s H Z P le_rfl init h]; rfl
    have hsum : (∑ r ∈ range s, shiftAt O G (row r H Z P init h (some i))) =
        shiftAt O G ((2:ℂ)⁻¹ • (P.run init G h - P.run init H h)) := by
      rw [← ih h]; funext q; simp [shiftAt]
    rw [sum_range_succ, hmark, sum_congr rfl hpost, ← map_sum, hsum, ← map_add]
    change K.map b _ = (2:ℂ)⁻¹ • (K.map b (shiftAt O G (P.run init G h)) - K.map b (shiftAt O H (P.run init H h)))
    rw [← map_sub, ← map_smul]
    apply congrArg (K.map b)
    funext q; simp [shiftAt, changed, G]; ring

omit [Fintype X] [Fintype Q] in
private theorem erase_commute (r s : ℕ) (O : Query X Y Q) (H : X → Y) (Z : X → Y) (j : X)
    (v : Tagged X Q → ℂ) (k : Tagged X Q) :
    coeff r s O H Z (fun p => if O.address p.2 = some j then 0 else v p) k =
      if O.address k.2 = some j then 0 else coeff r s O H Z v k := by
  obtain ⟨a,q⟩ := k
  by_cases hj : O.address q = some j <;> cases a <;>
    simp [coeff, shiftAt, changed, O.address_perm_symm, hj]

/-- Erasing an address in the real block commutes with introducing the auxiliary tag. -/
theorem circuit_avoid {n : ℕ} (r : ℕ) (H : X → Y) (Z : X → Y) (P : Circuit X Y Q B n) (j : X) :
    circuit r H Z (P.avoid j) = (circuit r H Z P).avoid j := by
  induction P with
  | start => rfl
  | @step s P O K ih =>
    change Circuit.step (circuit r H Z (P.avoid j)) _ _ = Circuit.step ((circuit r H Z P).avoid j) _ _
    rw [ih]
    congr 1
    have eqMap : ∀ b v k, (instrument r s O (K.filtered _ (fun q => show ‖(if O.address q = some j then (0:ℂ) else 1)‖ ≤ 1 by split <;> simp)) H Z).map b v k =
        ((instrument r s O K H Z).filtered (fun k => if O.address k.2 = some j then 0 else 1)
          (by intro k; split <;> simp)).map b v k := by
      intro b v k
      apply congrArg (fun w => K.map b w k.2)
      funext q
      simpa [instrument, Instrument.filtered, taggedMap, diagonal, route, Function.comp_def, ite_mul] using
        (erase_commute r s O H Z j v (k.1,q)).symm
    have instrument_ext {I O A : Type} [Fintype I] [Fintype O] [Fintype A] (F G : Instrument I O A)
        (eq : F.map = G.map) : F = G := by cases F; cases G; congr
    apply instrument_ext
    funext b
    apply LinearMap.ext
    intro v
    exact funext (eqMap b v)

end
end Collision.MarkedQuery
