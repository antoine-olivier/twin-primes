import TwinPrimes.Contracts.BoundedGapContract
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Bounded Gap Combination Target (H₁ ≤ 94)

Combines `ClippingMarginCert` (`44.9×` K11 margin gain) and `SignedEnergyBound` (`R(K')`)
into conditional sieve-score positivity theorems, alongside the canonical `H₂₃` (`k = 23`,
`diameter = 94`) `AdmissibleTupleCert` parameter witness.

@domain Targets
@role bounded-gap-combination-target
@status conditional
@requires BoundedGapContract
@provides h23TupleCert, bounded_gap_positivity, bounded_gap_positivity_of_449_margin, clipping_margin_beats_baseline, k11_explicit_margin_ratio
@combines-with K11ClippingMargin, K11ProjectionCauchy, Admissible94, SignedEnergyCauchy
-/

namespace TwinPrimes.Targets.BoundedGap

open TwinPrimes.Contracts.BoundedGap

/-- Canonical quantitative tuple parameters for `H₂₃` (`k = 23`, `diameter = 94`). -/
def h23TupleCert : AdmissibleTupleCert where
  k := 23
  diameter := 94
  hk := by decide
  hdiam_le := le_rfl

/-- Conditional sieve-score positivity theorem combining the clipped kernel margin
with the signed off-diagonal energy `R(K')` to prove `0 < e.sieveScore` whenever
`-c.clippedMargin < e.offDiagEnergy`.

Scope: proves strict positivity `0 < e.baseSurplus + e.offDiagEnergy ≤ e.sieveScore`
from the clipping margin and signed energy bound; connecting `0 < e.sieveScore` to a
specific admissible tuple of diameter `≤ 94` is external to the algebraic contract. -/
theorem bounded_gap_positivity (c : ClippingMarginCert) (e : SignedEnergyBound)
    (h_match : marginMatchesEnergy c e)
    (h_energy : -c.clippedMargin < e.offDiagEnergy) :
    0 < e.sieveScore := by
  have h_surplus : c.clippedMargin ≤ e.baseSurplus := h_match
  have h_score : e.baseSurplus + e.offDiagEnergy ≤ e.sieveScore := e.h_score_ge
  linarith

#print axioms bounded_gap_positivity

/-- Strict sieve-score positivity inherited directly from the `44.9×` clipping margin gain
over the baseline margin whenever `offDiagEnergy > -44.9 * baselineMargin`.

Scope: combines the `44.9×` clipping margin ratio with the signed energy bound to prove
`0 < e.sieveScore`. -/
theorem bounded_gap_positivity_of_449_margin (c : ClippingMarginCert) (e : SignedEnergyBound)
    (h_match : marginMatchesEnergy c e)
    (h_energy : -((449 : ℝ) / 10 * c.baselineMargin) < e.offDiagEnergy) :
    0 < e.sieveScore := by
  have h_ratio : (449 : ℝ) / 10 * c.baselineMargin ≤ c.clippedMargin := c.h_clip_ratio
  have h_surplus : c.clippedMargin ≤ e.baseSurplus := h_match
  have h_score : e.baseSurplus + e.offDiagEnergy ≤ e.sieveScore := e.h_score_ge
  linarith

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

/-- Combined `H₁ ≤ 94` contract bundle linking an `AdmissibleTupleCert` (`diameter ≤ 94`)
with `ClippingMarginCert` and `SignedEnergyBound`. -/
theorem tuple_bounded_gap_positivity (t : AdmissibleTupleCert)
    (c : ClippingMarginCert) (e : SignedEnergyBound)
    (h_match : marginMatchesEnergy c e)
    (h_energy : -((449 : ℝ) / 10 * c.baselineMargin) < e.offDiagEnergy) :
    t.diameter ≤ 94 ∧ 0 < e.sieveScore :=
  ⟨t.hdiam_le, bounded_gap_positivity_of_449_margin c e h_match h_energy⟩

#print axioms tuple_bounded_gap_positivity

end TwinPrimes.Targets.BoundedGap
