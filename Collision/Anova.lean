module
public import Collision.Variance

/-! The first-order case of the indicator-degree influence inequality in Lemma 3.5.
Induct on a set of active addresses. Centering at one address lowers by one the
degree counted on the remaining active addresses. -/
@[expose] public section
namespace Collision.Degree
open Function Finset
open scoped BigOperators
noncomputable section

variable {X Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E] [SMulCommClass ℂ ℚ≥0 E]

def within (s : Finset X) (d : ℕ) : Submodule ℂ ((X → Y) → E) :=
  Submodule.span ℂ {f | ∃ t : Finset X, (t ∩ s).card ≤ d ∧ Depends t f}

omit [Fintype X] [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
private theorem average_depends (i : X) {t : Finset X} {f : (X → Y) → E}
    (hf : Depends t f) : Depends t (average i f) := by
  intro H G hg
  apply expect_congr rfl
  intro z _
  apply hf
  intro j hj
  by_cases hji : j = i
  · simp [hji]
  · simp [update_of_ne hji, hg j hj]

omit [Fintype X] [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
private theorem center_depends (i : X) {t : Finset X} {f : (X → Y) → E}
    (hf : Depends t f) : Depends t (center i f) := by
  intro H G he
  exact congrArg₂ (· - ·) (hf H G he) (average_depends i hf H G he)

omit [Fintype X] [IsScalarTower ℚ≥0 ℂ E] in
private theorem center_eq_zero {i : X} {t : Finset X} {f : (X → Y) → E}
    (hf : Depends t f) (hi : i ∉ t) : center i f = 0 := by
  ext H
  change f H - (𝔼 z, f (update H i z)) = 0
  have eq (z : Y) : f (update H i z) = f H :=
    hf _ _ fun j hj => update_of_ne (fun (e : j = i) => hi (e ▸ hj)) _ _
  simp [eq]

omit [Fintype X] [Fintype Y] [Nonempty Y] [Module ℚ≥0 E] [IsScalarTower ℚ≥0 ℂ E]
  [SMulCommClass ℂ ℚ≥0 E] in
private theorem within_mono {s t : Finset X} (hs : s ⊆ t) (d : ℕ) :
    within (Y := Y) (E := E) t d ≤ within s d := by
  apply Submodule.span_mono
  rintro f ⟨u,hu,hf⟩
  exact ⟨u, (card_le_card (inter_subset_inter_left hs)).trans hu, hf⟩

omit [Fintype X] [Nonempty Y] [IsScalarTower ℚ≥0 ℂ E] in
theorem average_within (s : Finset X) (i : X) (d : ℕ) {f : (X → Y) → E}
    (hf : f ∈ within (insert i s) d) : average i f ∈ within s d := by
  apply (show within s d ≤ (within s d).comap (average i) from ?_) (within_mono (subset_insert ..) d hf)
  apply Submodule.span_le.mpr
  rintro g ⟨t, ht, hdep⟩
  exact Submodule.subset_span ⟨t, ht, average_depends i hdep⟩

omit [Fintype X] [IsScalarTower ℚ≥0 ℂ E] in
theorem center_within {s : Finset X} {i : X} (hi : i ∉ s) (d : ℕ) {f : (X → Y) → E}
    (hf : f ∈ within (insert i s) (d+1)) : center i f ∈ within s d := by
  apply (show within (insert i s) (d+1) ≤ (within s d).comap (center i) from ?_) hf
  apply Submodule.span_le.mpr
  rintro g ⟨t,ht,hdep⟩
  change center i g ∈ within s d
  by_cases hit : i ∈ t
  · rw [inter_insert_of_mem hit, card_insert_of_notMem (by simp [hi])] at ht
    exact Submodule.subset_span ⟨t, by omega, center_depends i hdep⟩
  · rw [center_eq_zero hdep hit]
    exact Submodule.zero_mem _

omit [Fintype X] [IsScalarTower ℚ≥0 ℂ E] in
theorem center_zero_degree {s : Finset X} {i : X} (hi : i ∉ s) {f : (X → Y) → E}
    (hf : f ∈ within (insert i s) 0) : center i f = 0 := by
  apply (show within (insert i s) 0 ≤ (LinearMap.ker (center i)) from ?_) hf
  apply Submodule.span_le.mpr
  rintro g ⟨t,ht,hdep⟩
  apply center_eq_zero hdep
  intro hit
  rw [inter_insert_of_mem hit, card_insert_of_notMem (by simp [hi])] at ht
  omega

private theorem energy_bound (s : Finset X) (d : ℕ) {f : (X → Y) → E} (hf : f ∈ within s d) :
    (∑ i ∈ s, energy (center i f)) ≤ d * energy f := by
  induction s using Finset.induction_on generalizing d f with
  | empty => simp [energy]; positivity
  | @insert i s hi ih =>
    rw [sum_insert hi]
    cases d with
    | zero =>
      rw [center_zero_degree hi hf]
      simpa [energy] using ih 0 (within_mono (subset_insert ..) 0 hf)
    | succ d =>
      have hA := ih (d+1) (average_within s i (d+1) hf)
      have hR := ih d (center_within hi d hf)
      have hsplit : (∑ j ∈ s, energy (center j (center i f))) +
          (∑ j ∈ s, energy (center j (average i f))) = ∑ j ∈ s, energy (center j f) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [center_comm j i, center_average_comm i j]
        exact energy_split i (center j f)
      have h := energy_split i f
      push_cast at *
      nlinarith only [hA, hR, hsplit, h, congrArg ((d : ℝ) * ·) h]

/-- The sum of all single-address resampling energies is at most twice the
degree times the total energy. No norm bound on individual oracle values is needed. -/
theorem influence_of_degree {d : ℕ} {f : (X → Y) → E} (hf : f ∈ atMost X Y E d) :
    (∑ i, 𝔼 H, 𝔼 z, ‖f (update H i z) - f H‖ ^ 2) ≤ 2 * d * energy f := by
  have hw : f ∈ within univ d := by simpa only [within, inter_univ, atMost] using hf
  simp_rw [resample_energy, ← mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (energy_bound univ d hw) (by norm_num)

end
end Collision.Degree
