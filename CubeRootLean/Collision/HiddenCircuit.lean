module

public import Collision.HiddenPrefix

/-! Relating a physical controlled oracle on its accessible register to the
partially compressed query, with the Born mass of each address sector. -/

@[expose] public section
namespace Collision.HiddenDatabase

open Function Matrix Finset PartialCompression QueryBound
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Classical
noncomputable section

variable {X Y Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype Q]

abbrev Wave (Q : Type) := EuclideanSpace ℂ Q

/-- Restriction of a working-register wavefunction to one address sector. -/
def addressSector (O : Query X Y Q) (i : Option X) : Wave Q →ₗ[ℝ] Wave Q where
  toFun w := WithLp.toLp 2 fun q => if O.address q = i then w q else 0
  map_add' v w := by ext q; by_cases h : O.address q = i <;> simp [h]
  map_smul' c v := by ext q; by_cases h : O.address q = i <;> simp [h]

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Q] in
@[simp] theorem addressSector_apply (O : Query X Y Q) (i : Option X) (w : Wave Q) (q : Q) :
    addressSector O i w q = if O.address q = i then w q else 0 := rfl

omit [Fintype Y] [Nonempty Y] in
/-- The full norm is the sum over all address sectors, including skips. -/
theorem sectorDecomposition (O : Query X Y Q) (w : Wave Q) :
    ∑ i : Option X, ‖addressSector O i w‖ ^ 2 = ‖w‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, addressSector_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0), sum_ite_eq,
    mem_univ, ite_true]

/-- Apply a fixed permutation of the accessible basis. -/
def permute (e : Equiv.Perm Q) : Wave Q →ₗ[ℝ] Wave Q where
  toFun w := WithLp.toLp 2 fun q => w (e.symm q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_permute (e : Equiv.Perm Q) (w : Wave Q) : ‖permute e w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  exact e.symm.sum_comp (fun q => ‖w q‖ ^ 2)

def shiftLabel (O : Query X Y Q) (a : Option Y) : Wave Q →ₗ[ℝ] Wave Q :=
  permute (a.elim (Equiv.refl _) O.shift)

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Q] in
private theorem sector_query (O : Query X Y Q) (H : X → Y) (w : Wave Q) (x : X) :
    addressSector O (some x) (permute (O.perm H) w) = shiftLabel O (some (H x)) (addressSector O (some x) w) := by
  ext q
  have ha := (O.address_shift (H x) ((O.shift (H x)).symm q)).symm
  simp only [Equiv.apply_symm_apply] at ha
  change (if O.address q = some x then w ((O.perm H).symm q) else 0) =
    (if O.address ((O.shift (H x)).symm q) = some x then w ((O.shift (H x)).symm q) else 0)
  by_cases h : O.address q = some x
  · simp [h, ha, Query.perm]
  · simp [h, ha]

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Q] in
private theorem skip_query (O : Query X Y Q) (H : X → Y) (w : Wave Q) :
    addressSector O none (permute (O.perm H) w) = addressSector O none w := by
  ext q
  by_cases h : O.address q = none <;> simp [h, permute, Query.perm]

omit [Fintype X] [Nonempty Y] in
private theorem queryAt_eq (x : X) (L : Option Y → Wave Q →ₗ[ℝ] Wave Q) (v : Database X Y → Wave Q) :
    queryAt x (fun a => L a) v = cell x (controlledAt x L (cell x v)) := by
  funext D
  obtain ⟨⟨a,R⟩,rfl⟩ := (Equiv.funSplitAt x (Option Y)).symm.surjective D
  change queryAt x _ v (put x R a) = cell x _ (put x R a)
  simp only [queryAt, put_self, update_put, cell_put, controlledAt, query, controlled]

/-- The compressed circuit's active-address sector is obtained by changing
basis on the truth-table amplitudes. This holds at any input to the query. -/
theorem encoded_query (O : Query X Y Q) (U : Finset X) (x : X) (v : (X → Y) → Wave Q) :
    encode U.toList (fun H => addressSector O (some x) (permute (O.perm H) (v H))) =
      if x ∈ U then queryAt x (fun a => shiftLabel O a)
        (encode U.toList (fun H => addressSector O (some x) (v H)))
      else controlledAt x (shiftLabel O) (encode U.toList (fun H => addressSector O (some x) (v H))) := by
  simp only [sector_query, encode, ordinary_controlled]
  by_cases hx : x ∈ U
  · rw [ite_eq_left hx, queryAt_eq]
    exact on_controlled _ U.nodup_toList x (U.mem_toList.mpr hx) _ _
  · rw [ite_eq_right hx]
    exact off_controlled _ x (by simpa using hx) _ _

variable {d : ℕ} [Nonempty (Fin d)]

omit [Nonempty (Fin d)] [Nonempty Y] in
private theorem decomposeExpected (O : Query X Y Q) (U : Finset X)
    (W : Database X Y → Matrix (Fin d) (Fin d) ℂ) (v : (X → Y) → Wave Q) :
    (∑ i : Option X, expectedPotential W (encode U.toList (fun H => addressSector O i (v H)))) =
      expectedPotential W (encode U.toList v) := by
  simp only [expectedPotential, encode_map]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [← Finset.mul_sum, sectorDecomposition]

/-- The potential increase at one physical query, before its oracle-independent
instrument. The quantity on the right uses the ordinary oracle and is independent
of the mask except for the choice of addresses being summed. -/
theorem physicalQueryDrift (O : Query X Y Q) (U : Finset X)
    (F : Database X Y → X → Y → Matrix (Fin d) (Fin d) ℂ)
    (locality : ∀ D x, x ∈ U → ∀ a, F (update D x a) = F D)
    (h₀ : ∀ D x y, 0 ≤ F D x y) (h₁ : ∀ D x y, F D x y ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) (avg : ∀ D x, ∑ y, F D x y ≤ (Fintype.card Y * u : ℝ) • 1)
    (v : (X → Y) → Wave Q) :
    let W := fun D => weight U (F D) D
    expectedPotential W (encode U.toList (fun H => permute (O.perm H) (v H))) ≤
      expectedPotential W (encode U.toList v) + 16 * Real.sqrt ((Real.exp 1-1)*u) *
        ∑ x ∈ U, ∑ H, ‖addressSector O (some x) (v H)‖ ^ 2 := by
  intro W
  let c := 16 * Real.sqrt ((Real.exp 1 - 1)*u)
  let J := fun x : X => fun H => addressSector O (some x) (v H)
  have hw D := weight_nonneg U (F D) (h₀ D) D
  have one (x : X) : expectedPotential W
      (encode U.toList (fun H => addressSector O (some x) (permute (O.perm H) (v H)))) ≤
      expectedPotential W (encode U.toList (J x)) +
        (if x ∈ U then c * ∑ H, ‖J x H‖ ^ 2 else 0) := by
    rw [encoded_query]
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx, ite_eq_left hx]
      let Fx := fun (R : Outside X Y x) => F (put x R none) x
      have hadd (R : Outside X Y x) (y : Y) : W (put x R (some y)) = W (put x R none) + Fx R y := by
        have hi := locality (put x R none) x hx (some y)
        rw [update_put] at hi
        change weight U (F (put x R (some y))) _ = _
        rw [hi, weight_put _ hx]
      have h := databaseQueryDrift x W Fx hw hadd (fun R => h₀ _ x) (fun R => h₁ _ x)
        u hu (fun R => avg _ x) (fun a => shiftLabel O a) (fun a w => norm_permute _ w)
        (encode U.toList (J x))
      simpa only [encode, oracle_marginal] using h
    · rw [ite_eq_right hx, ite_eq_right hx, add_zero]
      apply le_of_eq
      unfold expectedPotential
      apply sum_congr rfl
      intro D _
      change matrixPotential (W D) * ‖permute _ _‖ ^ 2 = _
      rw [norm_permute]
  rw [← decomposeExpected O U W, ← decomposeExpected O U W v, Fintype.sum_option,
    Fintype.sum_option, add_assoc]
  simp only [skip_query]
  have h := sum_le_sum (s := univ) (fun x _ => one x)
  simpa only [sum_add_distrib, sum_ite_mem, univ_inter, ← Finset.mul_sum, add_assoc] using
    add_le_add_right h (expectedPotential W (encode U.toList (fun H => addressSector O none (v H))))

end
end Collision.HiddenDatabase
