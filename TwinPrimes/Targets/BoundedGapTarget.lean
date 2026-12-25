import TwinPrimes.Contracts.BoundedGapContract
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Bounded Gap Combination Target (H₁ ≤ 94)

Combines `AdmissibleTupleCert` (`H₁ ≤ 94`), `ClippingMarginCert` (`44.9×` K11 margin gain),
and `SignedEnergyBound` (`R(K')`) into conditional bounded-gap positivity theorems.
-/

namespace TwinPrimes.Targets.BoundedGap

open TwinPrimes.Contracts.BoundedGap

/-- Conditional bounded-gap positivity theorem combining tuple admissibility (`diameter ≤ 94`),
the clipped kernel margin, and the signed off-diagonal energy `R(K')`. -/
theorem bounded_gap_positivity (t : AdmissibleTupleCert) (c : ClippingMarginCert)
    (e : SignedEnergyBound)
    (h_match : marginMatchesEnergy c e)
    (h_energy : -c.clippedMargin < e.offDiagEnergy) :
    0 < e.sieveScore ∧ t.diameter ≤ 94 := by
  have h_surplus : c.clippedMargin ≤ e.baseSurplus := h_match
  have h_score : e.baseSurplus + e.offDiagEnergy ≤ e.sieveScore := e.h_score_ge
  exact ⟨by linarith, t.hdiam_le⟩

#print axioms bounded_gap_positivity

/-- Bounded-gap positivity inherited directly from the `44.9×` clipping margin gain
over the baseline margin whenever `offDiagEnergy > -44.9 * baselineMargin`. -/
theorem bounded_gap_positivity_of_449_margin (t : AdmissibleTupleCert) (c : ClippingMarginCert)
    (e : SignedEnergyBound)
    (h_match : marginMatchesEnergy c e)
    (h_energy : -((449 : ℝ) / 10 * c.baselineMargin) < e.offDiagEnergy) :
    0 < e.sieveScore ∧ t.diameter ≤ 94 := by
  have h_ratio : (449 : ℝ) / 10 * c.baselineMargin ≤ c.clippedMargin := c.h_clip_ratio
  have h_surplus : c.clippedMargin ≤ e.baseSurplus := h_match
  have h_score : e.baseSurplus + e.offDiagEnergy ≤ e.sieveScore := e.h_score_ge
  exact ⟨by linarith, t.hdiam_le⟩

#print axioms bounded_gap_positivity_of_449_margin

/-- Strict dominance of the clipped margin over the unclipped baseline (`44.9× > 1`). -/
theorem clipping_margin_beats_baseline (c : ClippingMarginCert) :
    c.baselineMargin < c.clippedMargin := by
  have h_base : 0 < c.baselineMargin := c.h_base_pos
  have h_ratio : (449 : ℝ) / 10 * c.baselineMargin ≤ c.clippedMargin := c.h_clip_ratio
  linarith

#print axioms clipping_margin_beats_baseline

/-- Exact rational verification of the K11 `44.9×` margin gain
(`480569365253 / 10^15 > 44.9 * (10694708536 / 10^15)`). -/
theorem k11_explicit_margin_ratio :
    (449 : ℚ) / 10 * (10694708536 / 10 ^ 15) < (480569365253 / 10 ^ 15) := by
  norm_num

#print axioms k11_explicit_margin_ratio

end TwinPrimes.Targets.BoundedGap
