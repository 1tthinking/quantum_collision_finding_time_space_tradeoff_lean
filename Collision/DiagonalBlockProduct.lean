module

public import Collision.DiagonalBlockAverage

/-! # Product identity with the centered prefix
Subtracting a centered input at the old value produces a term of zero
conditional mean, since the filtered segment never uses that address. -/

@[expose] public section
namespace Collision.Circuit
open Function Finset
open scoped BigOperators
noncomputable section
variable {X Y Q B : Type} [DecidableEq X] [Fintype Q] [Fintype B] {t b : ℕ}

omit [DecidableEq X] in
def diagSegMap (D : Circuit X Y Q B b) (H : X → Y) (e : Outcomes B b) :
    (Q → ℂ) →ₗ[ℂ] (Q → ℂ) where
  toFun v := D.runSegment v H e
  map_add' v w := by
    induction D with
    | start => rfl
    | step D O K ih =>
      rcases e with ⟨e,k⟩
      simp only [runSegment, ih, Pi.add_apply]
      exact map_add (K.map k) (shiftAt O H (D.runSegment v H e)) (shiftAt O H (D.runSegment w H e))
  map_smul' c v := by
    induction D with
    | start => rfl
    | step D O K ih =>
      rcases e with ⟨e,k⟩
      simp only [runSegment, ih, Pi.smul_apply, RingHom.id_apply]
      exact map_smul (K.map k) c (shiftAt O H (D.runSegment v H e))

def diagDeltaMap (D : Circuit X Y Q B b) (H : X → Y) (i : X) (z : Y)
    (e : Outcomes B b) : (Q → ℂ) →ₗ[ℂ] (Q → ℂ) :=
  D.diagSegMap (update H i z) e - D.diagSegMap H e

theorem diagDeltaMap_apply (D : Circuit X Y Q B b) (H : X → Y) (i : X) (z : Y)
    (e : Outcomes B b) (v : Q → ℂ) :
    D.diagDeltaMap H i z e v = D.diagDelta v H i z e := rfl

def diagFlux (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  let G := update H p.left z
  D.diagDelta (L.run init G u.1) G p.right z u.2 -
  D.diagDelta (L.run init H u.1) H p.right z u.2

def diagPreTerm (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  let G := update H p.left z
  D.diagBefore (L.run init G u.1) G p z u.2

def diagThrough (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  D.runSegment (mixedDiff (fun G => L.run init G u.1) p H z)
    (update (update H p.left z) p.right z) u.2

theorem diagFlux_product (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) :
    mixedDiff (fun G => D.runSegment (L.run init G u.1) G u.2) p H z =
      L.diagThrough D init p H z u + diagTwin (L.diagFlux D init) p H z u -
      L.diagLocal D init p H z u := by
  have hs (v : Q → ℂ) (G : X → Y) :
      D.runSegment v G u.2 = D.diagSegMap G u.2 v := rfl
  simp only [diagTwin, diagThrough, diagFlux, diagLocal, diagDelta, mixedDiff, AddressPair.swap,
    update_comm p.distinct.symm z z H, hs, map_sub, map_add]
  abel

variable [Fintype Y]

def diagZeroTerm (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  (D.avoid p.left).diagDelta (centerVec (fun G => L.run init G u.1) p.left H) H p.right z u.2

def diagIncoming (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  D.runSegment (diagVec (fun G => L.run init G u.1) p H z)
    (update (update H p.left z) p.right z) u.2

def diagFinal (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (init : B → Q → ℂ)
    (p : AddressPair X) (H : X → Y) (z : Y) (u : History B t × Outcomes B b) : Q → ℂ :=
  diagVec (fun G => D.runSegment (L.run init G u.1) G u.2) p H z

variable [DecidableEq B]

private theorem diagFlux_split (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (p : AddressPair X) (H : X → Y) (z : Y)
    (u : History B t × Outcomes B b) :
    L.diagFlux D init p H z u =
      L.diagXTerm D init p H z u + L.diagATerm D init p H z u - L.diagRTerm D init p H z u +
      L.diagPreTerm D init p H z u - L.diagZeroTerm D init p H z u := by
  let f := fun G => L.run init G u.1
  have hu : centerVec f p.left (update H p.left z) - centerVec f p.left H =
      f (update H p.left z) - f H := by simp [centerVec]
  have he := congrArg ((D.avoid p.left).diagDeltaMap H p.right z u.2) hu
  simp only [map_sub, diagDeltaMap_apply, f] at he
  simp only [diagFlux, diagXTerm, diagATerm, diagRTerm, diagPreTerm, diagZeroTerm, diagAfter,
    diagBefore, diagReturn, avoid_delta D κ p]
  rw [sub_eq_iff_eq_add.mp he]
  abel

variable [Nonempty Y]

omit [Fintype Q] in
theorem centerVec_zero (f : (X → Y) → Q → ℂ) (H : X → Y) (j : X) :
    (𝔼 a, centerVec f j (update H j a)) = 0 := by
  simp [centerVec, expect_sub_distrib]

theorem diagZeroTerm_avg (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (p : AddressPair X) (H : X → Y) (z : Y)
    (u : History B t × Outcomes B b) :
    diagMean p (fun G => L.diagZeroTerm D init p G z u) H = 0 := by
  unfold diagMean
  rw [expect_comm]
  have h (c : Y) : (𝔼 a, L.diagZeroTerm D init p (update (update H p.left a) p.right c) z u) = 0 := by
    let G := update H p.right c
    let M := (D.avoid p.left).diagDeltaMap G p.right z u.2
    let f := fun a => centerVec (fun T => L.run init T u.1) p.left (update G p.left a)
    have hM : (𝔼 a, M (f a)) = 0 := by
      have he := map_expect (M.restrictScalars ℚ≥0) f univ
      change M (𝔼 a, f a) = 𝔼 a, M (f a) at he
      rw [← he, show (𝔼 a, f a) = 0 from centerVec_zero _ _ _, map_zero]
    simp only [diagZeroTerm, update_comm p.distinct, avoid_delta D κ p]
    exact hM
  simp [h]

omit [DecidableEq B] in
theorem diagThrough_avg (L : Circuit X Y Q B t) (D : Circuit X Y Q B b)
    (init : B → Q → ℂ) (p : AddressPair X) (H : X → Y) (z : Y)
    (u : History B t × Outcomes B b) :
    diagMean p (fun G => L.diagThrough D init p G z u) H = L.diagIncoming D init p H z u := by
  let f := fun G => L.run init G u.1
  let T := update (update H p.left z) p.right z
  let M := D.diagSegMap T u.2
  have he (g : Y → Q → ℂ) : (𝔼 a, M (g a)) = M (𝔼 a, g a) :=
    (map_expect (M.restrictScalars ℚ≥0) g univ).symm
  have hu (a c : Y) :
      update (update (update (update H p.left a) p.right c) p.left z) p.right z = T := by
    rw [update_comm p.distinct.symm, update_idem, update_idem]
  simp only [diagMean, diagThrough, hu]
  change (𝔼 a, 𝔼 c, M (mixedDiff f p (update (update H p.left a) p.right c) z)) = _
  simp_rw [he]
  exact congrArg M (diagMean_mixed p f H z)



private theorem diagZeroTerm_twin (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) (p : AddressPair X) (H : X → Y) (z : Y)
    (u : History B t × Outcomes B b) :
    diagMean p (fun G => diagTwin (L.diagZeroTerm D init) p G z u) H = 0 := by
  have h := L.diagZeroTerm_avg D κ init p.swap H z u
  rw [diagMean_swap] at h
  have h' := L.diagZeroTerm_avg D κ init p H z u
  simp only [diagMean, diagTwin, expect_add_distrib] at h h' ⊢
  rw [h', h, zero_add]

/-- Block product rule after averaging both old oracle entries. -/
theorem diagFinal_eq (L : Circuit X Y Q B t) (D : Circuit X Y Q B b) (κ : B)
    (init : B → Q → ℂ) :
    L.diagFinal D init =
      L.diagIncoming D init + diagAvg (diagTwin (L.diagXTerm D init)) +
      diagAvg (diagTwin (L.diagATerm D init)) - diagAvg (diagTwin (L.diagRTerm D init)) +
      diagAvg (L.diagBeforePair D init) - diagAvg (L.diagLocal D init) := by
  funext p H z u
  have hZ := L.diagZeroTerm_twin D κ init p H z u
  have hT := L.diagThrough_avg D init p H z u
  have hpre : L.diagBeforePair D init = diagTwin (L.diagPreTerm D init) := rfl
  simp only [diagFinal, ← diagMean_mixed, diagFlux_product, Pi.add_apply, Pi.sub_apply,
    hpre, diagAvg, diagTwin, L.diagFlux_split D κ]
  simp only [diagMean, diagTwin, expect_add_distrib, expect_sub_distrib] at hZ hT ⊢
  rw [hT]
  rw [eq_neg_of_add_eq_zero_left hZ]
  abel

end
end Collision.Circuit
