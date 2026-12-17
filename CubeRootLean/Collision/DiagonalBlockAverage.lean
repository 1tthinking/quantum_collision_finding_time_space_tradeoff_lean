module

public import Collision.DiagonalBlockError

/-! # Averaging the two old cells
Conditional expectation is contractive in the array norm. Only the two old
addresses are averaged, retaining the common replacement as a parameter. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B I : Type} [DecidableEq X] [Fintype Y] [Fintype Q] [Fintype B] {t b : ℕ}

def diagMean (p : AddressPair X) (v : (X → Y) → Q → ℂ) (H : X → Y) : Q → ℂ :=
  𝔼 a, 𝔼 c, v (update (update H p.left a) p.right c)

omit [Fintype Q] in
theorem diagMean_swap (p : AddressPair X) (v : (X → Y) → Q → ℂ) (H : X → Y) :
    diagMean p.swap v H = diagMean p v H := by
  simp only [diagMean, AddressPair.swap, update_comm p.distinct.symm]
  exact expect_comm ..

theorem diagMean_mixed [Nonempty Y] (p : AddressPair X) (v : (X → Y) → Q → ℂ)
    (H : X → Y) (z : Y) :
    diagMean p (fun G => mixedDiff v p G z) H = diagVec v p H z := by
  simp only [diagMean, mixedDiff, diagVec, centerVec, update_comm p.distinct.symm,
    update_idem, expect_add_distrib, expect_sub_distrib, Fintype.expect_const]
  abel

def diagAvg (u : DiagArray X Y I Q) : DiagArray X Y I Q :=
  fun p H z h => diagMean p (fun G => u p G z h) H

def diagTwin (u : DiagArray X Y I Q) : DiagArray X Y I Q :=
  fun p H z h => u p H z h + u p.swap H z h

def diagXTerm (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    DiagArray X Y (History B t × Outcomes B b) Q :=
  fun p H z u => (D.avoid p.left).diagDelta
    (centerVec (fun G => L.run init G u.1) p.left (update H p.left z)) H p.right z u.2

def diagATerm (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    DiagArray X Y (History B t × Outcomes B b) Q :=
  fun p H z u => D.diagAfter (L.run init (update H p.left z) u.1) (update H p.left z) p z u.2

def diagRTerm (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    DiagArray X Y (History B t × Outcomes B b) Q :=
  fun p H z u => D.diagReturn (L.run init H u.1) H p z u.2

variable [Fintype X] [Fintype I] [Nonempty Y]

omit [Fintype I] in
theorem diagMean_le (p : AddressPair X) (v : (X → Y) → Q → ℂ) :
    (𝔼 H, mass (diagMean p v H)) ≤ 𝔼 H, mass (v H) := by
  have h (H : X → Y) : mass (diagMean p v H) ≤
      𝔼 a, 𝔼 c, mass (v (update (update H p.left a) p.right c)) :=
    (mass_expect_le _).trans (expect_le_expect fun _ _ => mass_expect_le _)
  apply (expect_le_expect (s := (univ : Finset (X → Y))) fun H _ => h H).trans
  rw [resample p.left (fun G => 𝔼 c, mass (v (update G p.right c))),
    resample p.right (fun G => mass (v G))]

theorem diagAvg_le (u : DiagArray X Y I Q) : diagArrayNorm (diagAvg u) ≤ diagArrayNorm u := by
  unfold diagArrayNorm
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (by norm_num))
  refine sum_le_sum fun p _ => ?_
  rw [expect_comm, expect_comm (f := fun H z => ∑ h, mass (u p H z h))]
  refine expect_le_expect fun z _ => ?_
  rw [expect_sum_comm, expect_sum_comm]
  exact sum_le_sum fun h _ => diagMean_le p (fun G => u p G z h)

omit [Nonempty Y] in
theorem diagArrayNorm_sub (u v : DiagArray X Y I Q) :
    diagArrayNorm (u - v) ≤ diagArrayNorm u + diagArrayNorm v := by
  rw [sub_eq_add_neg]
  apply (diagArrayNorm_add _ _).trans
  simp only [diagArrayNorm, mass, Pi.neg_apply, norm_neg, le_refl]

omit [Nonempty Y] in
theorem diagTwin_le (u : DiagArray X Y I Q) {c : ℝ}
    (h : (∑ p, 𝔼 H, 𝔼 z, ∑ e, mass (u p H z e)) ≤ c) :
    diagArrayNorm (diagTwin u) ≤ √(2 * c) := by
  let v : DiagArray X Y I Q := fun p => u p.swap
  let e : AddressPair X ≃ AddressPair X := ⟨AddressPair.swap, AddressPair.swap, fun _ => rfl, fun _ => rfl⟩
  have he : diagArrayNorm v = diagArrayNorm u := by
    unfold diagArrayNorm
    exact congrArg (fun x : ℝ => √(x / 2)) (e.sum_comp (fun p => 𝔼 H, 𝔼 z, ∑ h, mass (u p H z h)))
  apply (diagArrayNorm_add u v).trans
  rw [he, ← two_mul, ← show √(4:ℝ) = 2 by norm_num, diagArrayNorm,
    ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show √(4:ℝ) = 2 by norm_num]
  exact Real.sqrt_le_sqrt (by linarith only [h])

theorem diagATerm_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ) :
    diagArrayNorm (diagTwin (L.diagATerm D init)) ≤ √(2 * L.diagA D init) := by
  apply diagTwin_le
  refine sum_le_sum fun p _ => ?_
  let f (G : X → Y) := ∑ h, ∑ e, mass (D.diagAfter (L.run init G h) G p (G p.left) e)
  simpa only [diagATerm, f, Fintype.sum_prod_type, update_self] using (resample p.left f).le

variable [DecidableEq B]

theorem diagRTerm_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (hinit : ∑ k, mass (init k) ≤ 1) :
    diagArrayNorm (diagTwin (L.diagRTerm D init)) ≤ √(8 * (b:ℝ)^3) := by
  rw [show 8 * (b:ℝ)^3 = 2 * (4*b^3) by ring]
  apply diagTwin_le
  rw [← expect_sum_comm]
  apply expect_le univ_nonempty
  intro H _
  rw [← expect_sum_comm]
  apply expect_le univ_nonempty
  intro z _
  simp only [diagRTerm, Fintype.sum_prod_type]
  rw [sum_comm]
  apply (sum_le_sum fun h _ => D.diagReturn_le κ (L.run init H h) H z).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((L.run_mass_le init H).trans hinit)
    (by positivity : (0:ℝ) ≤ 4*b^3)).trans_eq (mul_one _)

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem avoid_segment (D : Circuit X Y Q B b) (κ : B) (j : X) (v : Q → ℂ) (H : X → Y)
    (z : Y) (e : Outcomes B b) :
    (D.avoid j).runSegment v (update H j z) e = (D.avoid j).runSegment v H e := by
  let k := (splitInitial B b).symm (κ,e)
  have he := congrFun (D.avoid_ignores j (Pi.single κ v) H z) k
  simpa [run_is_segment, k] using he

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem avoid_delta (D : Circuit X Y Q B b) (κ : B) (p : AddressPair X) (v : Q → ℂ)
    (H : X → Y) (a z : Y) (e : Outcomes B b) :
    (D.avoid p.left).diagDelta v (update H p.left a) p.right z e =
      (D.avoid p.left).diagDelta v H p.right z e := by
  unfold diagDelta
  rw [update_comm p.distinct, avoid_segment D κ, avoid_segment D κ]

theorem diagXTerm_le (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) :
    diagArrayNorm (diagTwin (L.diagXTerm D init)) ≤ √(2 * L.diagX D κ init) := by
  apply diagTwin_le
  refine sum_le_sum fun p _ => ?_
  let f (G : X → Y) := ∑ h, ∑ e, mass ((D.avoid p.left).diagDelta
    (centerVec (fun H => L.run init H h) p.left G) G p.right (G p.left) e)
  have he := resample p.left f
  simp only [f, update_self, avoid_delta D κ p] at he
  simp only [Fintype.sum_prod_type, diagXTerm, delta_norm_segment]
  exact he.le

end
end Collision.Circuit
