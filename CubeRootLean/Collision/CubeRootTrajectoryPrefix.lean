module

public import Collision.CubeRootTagMixture
public import Collision.CubeRootPrefixReveal
import Mathlib.Tactic

/-! # Recorded columns of an interval trajectory

A fixed partial recording outcome acts by the same coefficients on
the table amplitudes for every register, including every stopped
prefix. This turns the tagged mixture into a pointwise identity for
the whole database distribution.
-/

@[expose] public section
namespace Collision.CubeRoot.Records
open Finset Real PartialCompression HiddenDatabase Circuit
open scoped BigOperators Classical
noncomputable section

variable {X Y Q B : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Q] [Fintype B]
    {t b : ℕ}

/-- The table coefficients of one database row. -/
def recordCoeffs (xs : List X) (z : Database X Y) : (X → Y) → ℂ :=
  (encode xs (fun H => WithLp.toLp 2 (fun G => if G = H then (1:ℂ) else 0) :
    (X → Y) → Wave (X → Y)) z).ofLp

private def sumCoeff (v : (X → Y) → Q → ℂ) : Wave (X → Y) →ₗ[ℝ] Wave Q where
  toFun w := WithLp.toLp 2 (∑ G, w G • v G)
  map_add' u w := by simp [add_smul, sum_add_distrib]
  map_smul' r w := by
    simp only [PiLp.smul_apply, RingHom.id_apply, ← WithLp.toLp_smul, smul_sum]
    exact congrArg (WithLp.toLp 2) (sum_congr rfl fun G _ => smul_assoc r (w G) (v G))

theorem encode_combo (xs : List X) (z : Database X Y) (v : (X → Y) → Q → ℂ) :
    (encode xs (fun G => WithLp.toLp 2 (v G) : (X → Y) → Wave Q) z).ofLp =
      ∑ G, recordCoeffs xs z G • v G := by
  let e (H : X → Y) : Wave (X → Y) :=
    WithLp.toLp 2 (fun G => if G = H then (1:ℂ) else 0)
  have he : (fun G => WithLp.toLp 2 (v G) : (X → Y) → Wave Q) =
      fun G => sumCoeff v (e G) := by
    funext G
    simp [e, sumCoeff, ite_smul]
  rw [he, encode_map]
  rfl

theorem massAt_combo (L : Circuit X Y Q B t) (init : B → Q → ℂ) (U : Finset X)
    (z : Database X Y) :
    massAt L init U z = (1 / (Fintype.card (X → Y) : ℝ)) *
      L.combinationMass init (recordCoeffs U.toList z) id := by
  rw [massAt, one_div, div_eq_inv_mul, combinationMass]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [PiLp.norm_sq_eq_of_L2, mass, ← encode_combo]
  rfl

variable {N d k : ℕ}
  (L : Circuit (Fin N) (Fin N) (Fin d) (Fin k) t)
  (D : Circuit (Fin N) (Fin N) (Fin d) (Fin k) b)
  (init : Fin k → Fin d → ℂ) (P : IntervalBasis D)

/-- The unflagged weighted trajectory. All masked cells are in the
recording basis and the visible cells keep their physical table values. -/
def trajectoryPrefix (F : Fin N → Bool) :
    Matrix (WorkRow d k b) (FixedColumn (Fin N) (Fin N) (Fin k) t) ℂ :=
  Matrix.of fun r j => √(1 / (Fintype.card (Table N) : ℝ)) •
    encode (mask (F,F)).toList
      (fun G => WithLp.toLp 2 (fun a => trajectoryColumns L D init P G a j.2) :
        Table N → Wave (WorkRow d k b)) j.1 r

theorem trajectoryPrefix_apply (F : Fin N → Bool) (z : Database (Fin N) (Fin N))
    (h : History (Fin k) t) (r : WorkRow d k b) :
    trajectoryPrefix L D init P F r (z,h) =
      √(1 / (Fintype.card (Table N) : ℝ)) •
        (∑ G, recordCoeffs (mask (F,F)).toList z G •
          fun a => trajectoryColumns L D init P G a h) r := by
  rw [← encode_combo]
  rfl

/-- The pointwise mass of each record outcome is a mixture of the
corresponding masses for genuine circuits of at most t+b queries. -/
theorem trajectoryPrefix_mass (k₀ : Fin k) (F : Fin N → Bool) (z : Database (Fin N) (Fin N)) :
    (∑ h, ∑ r, ‖trajectoryPrefix L D init P F r (z,h)‖^2) =
      L.stopMean D k₀ (fun _ L' => massAt L' init (mask (F,F)) z) := by
  simp only [trajectoryPrefix_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    sq_sqrt (by positivity : 0 ≤ 1 / (Fintype.card (Table N) : ℝ)), ← Finset.mul_sum]
  change (1 / (Fintype.card (Table N) : ℝ)) *
    (∑ h, mass (∑ G, recordCoeffs (mask (F,F)).toList z G •
      fun r => trajectoryColumns L D init P G r h)) = _
  have hm := trajectoryColumns_mixture L D init P (recordCoeffs (mask (F,F)).toList z) id k₀
  simp only [id_eq] at hm
  rw [hm, stopMean_mul]
  simp only [massAt_combo]

end
end Collision.CubeRoot.Records
