module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Balancing the errors in the two changes of state

The common factor H may be any upper bound on the absolute constants and
powers of the logarithm in the two estimates. The parameters below are
r = ε³, m = rT and K = ε⁻². The four costs are unnormalized by b².
-/

@[expose] public section
namespace Collision.CubeRoot

/-- Sum the error table in the proof of (target), including retention of the
pair with probability at least r/2, and the extra 2r for sparse discrepancies. -/
theorem balance_errors {ε T b H J a w c e : ℝ}
    (he : 0 < ε) (he1 : ε ≤ 1) (hT : 0 ≤ T) (hH : 1 ≤ H) (hb : T ≤ b^2)
    (ha : a ≤ H*b^2 * (2 * (H*ε*(ε^3*T) + H*ε⁻¹^2*(ε^3*T) * (H*ε^6))))
    (hw : w ≤ H * (H*ε⁻¹^2*(ε^3*T) * (H*ε^6*T)))
    (hc : c ≤ H*b^2 * (H*ε⁻¹^2 * (H*ε^6*T)))
    (hd : e ≤ H*b^2 * (2 * (H*ε⁻¹^2*(ε^3*T)*H + H*T*(H*ε^3/ε))))
    (hJ : ε^3/2 * J ≤ 4 * (a + w + c + 2*ε^3 * e)) :
    J ≤ b^2 * (128 * H^3 * ε * T) := by
  have hH0 : 0 ≤ H := by linarith
  have hhh : H^2 ≤ H^3 := pow_le_pow_right₀ hH (by decide)
  have h7 : ε^7 ≤ ε^4 := pow_le_pow_of_le_one he.le he1 (by decide)
  have h5 : ε^5 ≤ ε^4 := pow_le_pow_of_le_one he.le he1 (by decide)
  let U := b^2 * H^3 * ε^4 * T
  have hU : 0 ≤ U := by unfold U; positivity
  have ha' : a ≤ 4*U := by
    apply ha.trans
    calc
      _ = 2 * (b^2 * H^2 * ε^4 * T + b^2 * H^3 * ε^7 * T) := by field_simp
      _ ≤ 2 * (U + U) := by unfold U; gcongr
      _ = _ := by ring
  have hw' : w ≤ U := by
    apply hw.trans
    calc
      _ = T * H^3 * ε^7 * T := by field_simp
      _ ≤ U := by unfold U; gcongr
  have hc' : c ≤ U := hc.trans_eq (by unfold U; field_simp)
  have hd' : 2*ε^3 * e ≤ 8*U := by
    apply (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*ε^3)).trans
    calc
      _ = 4 * (U + b^2 * H^3 * ε^5 * T) := by unfold U; field_simp; ring
      _ ≤ 4 * (U + U) := by unfold U; gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ε^3/2)).mp
  rw [show ε^3/2 * (b^2 * (128 * H^3 * ε * T)) = 64 * U by unfold U; ring]
  linarith only [hU,ha',hw',hc',hd',hJ]

end Collision.CubeRoot
