import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Analysis.SpecialFunctions.Log.Basic
@provides: movement, density_tangent, affine_lower
@combines-with: Slope, ThirdMarkRecovery
-/

noncomputable section
namespace ThirdCell
open Real

/-- Two increments in the logarithmic integration endpoint. -/
theorem movement {k z s u : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hu : 0 ≤ u) (hz : u < z) :
    s/(k+1) + u/z ≤ log (((k+s)/(z-u))/(k/z)) := by
  have hp := hu.trans_lt hz
  have hks : 0 < k+s := by linarith
  have hzu : 0 < z-u := by linarith
  have a := Real.log_le_sub_one_of_pos (div_pos hk hks)
  have b := Real.log_le_sub_one_of_pos (div_pos hzu hp)
  rw [Real.log_div hk.ne' hks.ne'] at a
  rw [Real.log_div hzu.ne' hp.ne'] at b
  rw [Real.log_div (div_pos hks hzu).ne' (div_pos hk hp).ne',
    Real.log_div hks.ne' hzu.ne', Real.log_div hk.ne' hp.ne']
  have h₁ : s/(k+1) ≤ s/(k+s) :=
    div_le_div_of_nonneg_left hs hks (by linarith)
  have h₂ : k/(k+s) + s/(k+s) = 1 := by rw [← add_div, div_self hks.ne']
  have h₃ : (z-u)/z + u/z = 1 := by rw [← add_div, sub_add_cancel, div_self hp.ne']
  linarith

/-- Apply to each of the four factors divided by its central value.
The affine expression has mean 1 on a cube of distinct index intervals. -/
theorem density_tangent {a b c d : ℝ} (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) :
    5-a-b-c-d ≤ 1/(a*b*c*d) := by
  have hab := mul_pos ha hb
  have habc := mul_pos hab hc
  have hp := mul_pos habc hd
  have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hp)
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, Real.log_mul habc.ne' hd.ne',
    Real.log_mul hab.ne' hc.ne', Real.log_mul ha.ne' hb.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hb,
    Real.log_le_sub_one_of_pos hc, Real.log_le_sub_one_of_pos hd]

/-- Pointwise combination. P is the prefix value, G the active step,
D the exact density and Dmin a lower bound throughout the cell. -/
theorem affine_lower {P G D Dmin Dmid a b c d k z s u F : ℝ}
    (hP : 0 ≤ P) (hG : 0 ≤ G) (hD : 0 ≤ Dmin) (hlo : Dmin ≤ D)
    (hm : 0 ≤ Dmid) (hr : Dmid*(1/(a*b*c*d)) = D)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hk : 0 < k) (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : 0 ≤ u) (hz : u < z)
    (hF : P + G*log (((k+s)/(z-u))/(k/z)) ≤ F) :
    P * (Dmid * (5-a-b-c-d)) + G*(s/(k+1) + u/z)*Dmin ≤ F*D := by
  have hleft := (mul_le_mul_of_nonneg_left (density_tangent ha hb hc hd) hm).trans_eq hr
  have hsum : 0 ≤ s/(k+1) + u/z := add_nonneg
    (div_nonneg hs (by linarith)) (div_nonneg hu (hu.trans hz.le))
  have hright := mul_le_mul (mul_le_mul_of_nonneg_left (movement hk hs hs' hu hz) hG)
    hlo hD (mul_nonneg hG (hsum.trans (movement hk hs hs' hu hz)))
  refine (add_le_add (mul_le_mul_of_nonneg_left hleft hP) hright).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hF (hD.trans hlo)

#print axioms movement
#print axioms density_tangent
#print axioms affine_lower
end ThirdCell
