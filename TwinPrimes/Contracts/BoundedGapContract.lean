import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Bounded Gap Contracts (H₁ ≤ 94)

Canonical interface structures for bounded gaps between primes (`H₁ ≤ 94`):
- `AdmissibleTupleCert`: admissible `k`-tuple certificate of diameter `≤ 94`.
- `ClippingMarginCert`: negative-square clipping bound and `44.9×` K11 margin gain.
- `SignedEnergyBound`: off-diagonal signed energy `R(K')` and sieve score lower bound.

No heavy proofs or domain-folder imports appear here.

@domain Contracts
@role bounded-gap-interface
@status proved
@requires none
@provides AdmissibleTupleCert, ClippingMarginCert, SignedEnergyBound, marginMatchesEnergy
@combines-with BoundedGapTarget, K11ClippingMargin, Admissible94, SignedEnergyCauchy
-/

namespace TwinPrimes.Contracts.BoundedGap

/-- Quantitative bounds for an admissible `k`-tuple (`2 ≤ k`) of diameter `≤ 94`. -/
structure AdmissibleTupleCert where
  k : ℕ
  diameter : ℕ
  hk : 2 ≤ k
  hdiam_le : diameter ≤ 94

/-- Negative-square clipping margin certificate on the frozen K11 kernel `K'`. -/
structure ClippingMarginCert where
  baselineMargin : ℝ
  clippedMargin : ℝ
  clippingCost : ℝ
  b : ℝ
  A : ℝ
  B : ℝ
  h_base_pos : 0 < baselineMargin
  h_clip_ratio : (449 : ℝ) / 10 * baselineMargin ≤ clippedMargin
  hb_nonneg : 0 ≤ b
  hA_nonneg : 0 ≤ A
  hB_nonneg : 0 ≤ B
  h_clip_bound : clippingCost ≤ b ^ 2 * A

/-- Off-diagonal signed energy bound on the same frozen kernel `K'`. -/
structure SignedEnergyBound where
  sieveScore : ℝ
  baseSurplus : ℝ
  offDiagEnergy : ℝ
  h_score_ge : baseSurplus + offDiagEnergy ≤ sieveScore

/-- Compatibility predicate linking clipping margin to the kernel surplus. -/
def marginMatchesEnergy (c : ClippingMarginCert) (e : SignedEnergyBound) : Prop :=
  c.clippedMargin ≤ e.baseSurplus

end TwinPrimes.Contracts.BoundedGap
