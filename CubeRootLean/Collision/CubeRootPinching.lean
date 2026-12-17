module

public import Collision.CubeRootEntropy
import Mathlib.Analysis.Convex.Jensen

/-! # Entropy cost of reading a sector

Averaging independent block signs realizes pinching as a mixture of
unitary conjugations. The upper bound uses a purification with a copy
of the block index. Reading its columns gives the joint distribution
of the original eigenvalue index and the copied block index.
-/

@[expose] public section
namespace Collision.CubeRoot
open Finset Real Matrix Function
open scoped ComplexOrder BigOperators
noncomputable section

variable {R J : Type} [DecidableEq J]

/-- Delete entries joining distinct sectors. -/
def pinch (g : R → J) (P : Matrix R R ℂ) : Matrix R R ℂ :=
  Matrix.of fun i k => if g i = g k then P i k else 0

variable [Fintype R]

def blockProb (g : R → J) (P : Matrix R R ℂ) (j : J) : ℝ :=
  ∑ i, if g i = j then (P i i).re else 0

theorem pinch_trace (g : R → J) (P : Matrix R R ℂ) :
    (pinch g P).trace = P.trace := by
  simp [Matrix.trace, Matrix.diag, pinch]

variable [DecidableEq R] [Fintype J] {P : Matrix R R ℂ}

private def signs (g : R → J) (ω : J → Bool) : Matrix R R ℂ :=
  Matrix.diagonal fun i => if ω (g i) then -1 else 1

omit [DecidableEq J] [Fintype J] [Fintype R] in
private theorem signs_star (g : R → J) (ω : J → Bool) :
    (signs g ω).conjTranspose = signs g ω := by
  ext i k
  by_cases h : i = k
  · subst k; simp [signs, Matrix.conjTranspose_apply, apply_ite star]
  · simp [signs, Matrix.conjTranspose_apply, h, Ne.symm h]

omit [DecidableEq J] [Fintype J] in
private theorem signs_sq (g : R → J) (ω : J → Bool) : signs g ω * signs g ω = 1 := by
  rw [signs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> simp

private def flip (j : J) : (J → Bool) ≃ (J → Bool) :=
  ⟨fun ω => update ω j (!ω j), fun ω => update ω j (!ω j),
    fun ω => by simp, fun ω => by simp⟩

private theorem pinch_average (g : R → J) (P : Matrix R R ℂ) :
    pinch g P = 𝔼 ω, signs g ω * P * signs g ω := by
  ext i k
  have he := map_expect ((Matrix.entryLinearMap ℂ ℂ i k).restrictScalars ℚ≥0)
    (fun ω => signs g ω * P * signs g ω) univ
  refine Eq.trans ?_ he.symm
  change (if g i = g k then P i k else 0) =
    𝔼 ω, (signs g ω * P * signs g ω) i k
  simp only [signs, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : g i = g k
  · rw [ite_eq_left h, h]
    refine (Fintype.expect_const (ι := J → Bool) (P i k)).symm.trans ?_
    exact expect_congr rfl fun ω _ => by split <;> simp
  rw [ite_eq_right h]
  let f (ω : J → Bool) := (if ω (g i) then (-1:ℂ) else 1) * P i k *
    (if ω (g k) then -1 else 1)
  have hf := Fintype.expect_equiv (flip (g i)) f (fun ω => -f ω) (by
    intro ω
    simp only [flip, Equiv.coe_fn_mk, f, update_self, update_of_ne (Ne.symm h)]
    cases ω (g i) <;> cases ω (g k) <;> simp)
  rw [expect_neg_distrib] at hf
  have hz : (2:ℂ) * (𝔼 ω, f ω) = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hf
  exact ((mul_eq_zero.mp hz).resolve_left (by norm_num)).symm

theorem pinch_pos (g : R → J) (hP : P.PosSemidef) : (pinch g P).PosSemidef := by
  rw [pinch_average]
  exact pos_expect _ fun ω => by
    simpa only [signs_star] using hP.mul_mul_conjTranspose_same (signs g ω)

theorem entropy_pinch_lower (g : R → J) (hP : P.PosSemidef) :
    0 ≤ entropy (pinch g P) - entropy P := by
  have hp (ω) : (signs g ω * P * signs g ω).PosSemidef := by
    simpa only [signs_star] using hP.mul_mul_conjTranspose_same (signs g ω)
  have he (ω) : entropy (signs g ω * P * signs g ω) = entropy P := by
    have hspec := ((hp ω).isHermitian.eigenvalues_eq_eigenvalues_iff hP.isHermitian).mpr
      (by rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, signs_sq, one_mul])
    rw [entropy_spectrum (hp ω).isHermitian, hspec, entropy_spectrum hP.isHermitian]
  rw [sub_nonneg, pinch_average]
  simpa only [he, Fintype.expect_const] using entropy_concave _ hp

private theorem entropy_roots (hP : P.IsHermitian) (n : ℕ) :
    ((Polynomial.X ^ n * P.charpoly).roots.map (fun z : ℂ => negMulLog z.re)).sum =
      entropy P := by
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    P.charpoly_monic.ne_zero), Polynomial.roots_X_pow, hP.roots_charpoly_eq_eigenvalues,
    Multiset.map_add, Multiset.sum_add, entropy_spectrum hP]
  have hzero : (Multiset.map (fun z : ℂ => negMulLog z.re) (n • {0})).sum = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih]; simp
  rw [hzero, zero_add]
  simp [Multiset.map_map]

/-- The two reductions of a pure state have equal entropy. Zero eigenvalues
fill out any difference in dimension. -/
theorem entropy_gram (A : Matrix R J ℂ) :
    entropy (A * A.conjTranspose) = entropy (A.conjTranspose * A) := by
  rw [← entropy_roots (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian (Fintype.card J),
    ← entropy_roots (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian (Fintype.card R),
    Matrix.charpoly_mul_comm']

private def factor (hP : P.PosSemidef) : Matrix R R ℂ :=
  Matrix.of fun i k => hP.isHermitian.eigenvectorUnitary i k *
    ((√(hP.isHermitian.eigenvalues k) : ℝ) : ℂ)

private theorem factor_gram (hP : P.PosSemidef) :
    factor hP * (factor hP).conjTranspose = P := by
  conv_rhs => rw [hP.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Matrix.conjTranspose_apply]
  simp only [factor, Matrix.of_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  let p := hP.isHermitian.eigenvalues k
  have he : (↑(√p) : ℂ) ^ 2 = ↑p := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (hP.eigenvalues_nonneg k)]
  rw [← mul_assoc, mul_assoc _ (↑(√p) : ℂ) (↑(√p) : ℂ), ← sq, he]

private theorem factor_sq (hP : P.PosSemidef) (i k : R) :
    ‖factor hP i k‖^2 =
      hP.isHermitian.eigenvalues k * ‖hP.isHermitian.eigenvectorUnitary i k‖^2 := by
  simp only [factor, Matrix.of_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (hP.eigenvalues_nonneg k)]
  exact mul_comm ..

/-- Copy the sector label to the columns of a purification. -/
private def copySector (g : R → J) (A : Matrix R R ℂ) : Matrix R (J × R) ℂ :=
  Matrix.of fun i w => if g i = w.1 then A i w.2 else 0

omit [DecidableEq R] in
private theorem copySector_gram (g : R → J) (A : Matrix R R ℂ) :
    copySector g A * (copySector g A).conjTranspose = pinch g (A * A.conjTranspose) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single (g i)]
  · by_cases h : g i = g j
    · simp [pinch, copySector, Matrix.mul_apply, h]
    · simp [pinch, copySector, h, Ne.symm h]
  · intro x _ hx
    simp [copySector, Ne.symm hx]
  · simp

omit [DecidableEq J] [Fintype R] [DecidableEq R] in
private theorem gram_diagonal (A : Matrix R J ℂ) (i : R) :
    ((A * A.conjTranspose) i i).re = ∑ k, ‖A i k‖^2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Law of the sector measurement on eigenvector k. -/
private def sectorProb (g : R → J) (hP : P.PosSemidef) (k : R) (j : J) : ℝ :=
  ∑ i, if g i = j then ‖hP.isHermitian.eigenvectorUnitary i k‖^2 else 0

private theorem sectorProb_sum (g : R → J) (hP : P.PosSemidef) (k : R) :
    ∑ j, sectorProb g hP k j = 1 := by
  rw [show (∑ j, sectorProb g hP k j) = _ from sum_comm]
  simpa using cols_sum hP.isHermitian.eigenvectorUnitary k

omit [Fintype J] in
private theorem blockProb_spectral (g : R → J) (hP : P.PosSemidef) (j : J) :
    blockProb g P j = ∑ k, hP.isHermitian.eigenvalues k * sectorProb g hP k j := by
  conv_lhs => rw [← factor_gram hP]
  simp only [blockProb, gram_diagonal, factor_sq, sectorProb, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (f := fun k i => if g i = j then hP.isHermitian.eigenvalues k *
    ‖hP.isHermitian.eigenvectorUnitary i k‖^2 else 0)]
  exact sum_congr rfl fun i _ => by by_cases h : g i = j <;> simp [h]

omit [Fintype J] in
private theorem copySector_diagonal (g : R → J) (hP : P.PosSemidef) (j : J) (k : R) :
    let Y := copySector g (factor hP)
    ((Y.conjTranspose * Y) (j,k) (j,k)).re =
      hP.isHermitian.eigenvalues k * sectorProb g hP k j := by
  let Y := copySector g (factor hP)
  have ht := gram_diagonal Y.conjTranspose (j,k)
  rw [Matrix.conjTranspose_conjTranspose] at ht
  refine ht.trans ?_
  simp only [Y, Matrix.conjTranspose_apply, norm_star, copySector, Matrix.of_apply,
    sectorProb, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i = j <;> simp [h, factor_sq]

omit [Fintype J] in
theorem blockProb_nonneg (g : R → J) (hP : P.PosSemidef) (j : J) :
    0 ≤ blockProb g P j := by
  rw [blockProb_spectral g hP]
  exact sum_nonneg fun k _ => mul_nonneg (hP.eigenvalues_nonneg k)
    (sum_nonneg fun i _ => by split <;> positivity)

omit [DecidableEq R] in
theorem blockProb_sum (g : R → J) (P : Matrix R R ℂ) :
    ∑ j, blockProb g P j = P.trace.re := by
  unfold blockProb
  rw [sum_comm]
  simp [Matrix.trace, Matrix.diag, Complex.re_sum]

omit [DecidableEq R] in
private theorem jensen_missing_mass (p v : R → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i ≤ 1) (hv : ∀ i, 0 ≤ v i) :
    (∑ i, p i * negMulLog (v i)) ≤ negMulLog (∑ i, p i * v i) := by
  let w : Option R → ℝ := fun j => Option.elim j (1 - ∑ i, p i) p
  let x : Option R → ℝ := fun j => Option.elim j 0 v
  have h1 : ∑ j, w j = 1 := by
    rw [Fintype.sum_option]
    exact sub_add_cancel 1 _
  have hw (j) (_ : j ∈ univ) : 0 ≤ w j := by
    cases j with
    | none => exact sub_nonneg.mpr ht
    | some i => exact hp i
  have hx (j) (_ : j ∈ univ) : x j ∈ Set.Ici 0 := by
    cases j with
    | none => exact le_rfl
    | some i => exact hv i
  simpa [Fintype.sum_option, w, x] using Real.concaveOn_negMulLog.le_map_sum hw h1 hx

/-- Pinching cost, allowing subnormalized states from unreported failures. -/
theorem entropy_pinch_upper_subnormalized (g : R → J) (hP : P.PosSemidef) (ht : P.trace.re ≤ 1) :
    entropy (pinch g P) - entropy P ≤ ∑ j, negMulLog (blockProb g P j) := by
  let Y := copySector g (factor hP)
  let p := hP.isHermitian.eigenvalues
  let q := sectorProb g hP
  have hY : Y * Y.conjTranspose = pinch g P := by rw [copySector_gram, factor_gram]
  have hp : ∑ k, p k ≤ 1 := by
    rw [hP.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum] at ht
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using ht
  have hj (j : J) : (∑ k, p k * negMulLog (q k j)) ≤ negMulLog (blockProb g P j) := by
    rw [blockProb_spectral g hP]
    exact jensen_missing_mass p (fun k => q k j) hP.eigenvalues_nonneg hp
      (fun k => sum_nonneg fun i _ => by split <;> positivity)
  rw [sub_le_iff_le_add, ← hY, entropy_gram, entropy_spectrum hP.isHermitian]
  apply (entropy_le_entries (Matrix.posSemidef_conjTranspose_mul_self Y)).trans
  rw [Fintype.sum_prod_type]
  simp only [Y, copySector_diagonal, negMulLog_mul, sum_add_distrib]
  rw [add_comm, sum_comm (f := fun j k => q k j * negMulLog (p k))]
  refine add_le_add (sum_le_sum fun j _ => hj j) ?_
  exact (sum_congr rfl fun k _ => by rw [← sum_mul, sectorProb_sum, one_mul]).le

/-- The cost of reading the block label is bounded by its classical entropy. -/
theorem entropy_pinch_upper (g : R → J) (hP : P.PosSemidef) (ht : P.trace.re = 1) :
    entropy (pinch g P) - entropy P ≤ ∑ j, negMulLog (blockProb g P j) :=
  entropy_pinch_upper_subnormalized g hP ht.le

/-- For a family of subnormalized messages, charge the sum of the
pinching costs to the sector law of the total message. Jensen's inequality
is applied jointly over the message index and its eigenvector index. -/
theorem entropy_pinch_upper_sum (g : R → J) {Z : Type} [Fintype Z]
    (M : Z → Matrix R R ℂ) (hm : ∀ z, (M z).PosSemidef) (ht : (∑ z, M z).trace.re ≤ 1) :
    (∑ z, (entropy (pinch g (M z)) - entropy (M z))) ≤
      ∑ j, negMulLog (blockProb g (∑ z, M z) j) := by
  let p (z : Z) := (hm z).isHermitian.eigenvalues
  let q (z : Z) := sectorProb g (hm z)
  have he (z : Z) : entropy (pinch g (M z)) - entropy (M z) ≤
      ∑ j, ∑ k, p z k * negMulLog (q z k j) := by
    let Y := copySector g (factor (hm z))
    have hY : Y * Y.conjTranspose = pinch g (M z) := by rw [copySector_gram, factor_gram]
    rw [sub_le_iff_le_add, ← hY, entropy_gram, entropy_spectrum (hm z).isHermitian]
    apply (entropy_le_entries (Matrix.posSemidef_conjTranspose_mul_self Y)).trans
    rw [Fintype.sum_prod_type]
    simp only [Y, copySector_diagonal, negMulLog_mul, sum_add_distrib]
    rw [add_comm, sum_comm (f := fun j k => q z k j * negMulLog (p z k))]
    refine add_le_add le_rfl ?_
    exact (sum_congr rfl fun k _ => by rw [← sum_mul, sectorProb_sum, one_mul]).le
  have hp : (∑ w : Z × R, p w.1 w.2) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    rw [Matrix.trace_sum, Complex.re_sum] at ht
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) ht
    rw [(hm z).isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, p]
  apply (sum_le_sum fun z _ => he z).trans
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have hb : blockProb g (∑ z, M z) j = ∑ z, blockProb g (M z) j := by
    unfold blockProb
    rw [sum_comm (s := (univ : Finset Z))]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : g i = j <;> simp [hi, Matrix.sum_apply, Complex.re_sum]
  have hj := jensen_missing_mass (fun w : Z × R => p w.1 w.2) (fun w => q w.1 w.2 j)
    (fun w => (hm w.1).eigenvalues_nonneg w.2) hp
    (fun w => sum_nonneg fun i _ => by split <;> positivity)
  simp only [Fintype.sum_prod_type] at hj
  simp_rw [hb, fun z => blockProb_spectral g (hm z) j]
  exact hj

end
end Collision.CubeRoot
