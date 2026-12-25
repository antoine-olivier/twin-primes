import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import TwinPrimes.Contracts.BoundedGapContract

/-!
# Analytic Over-Half Contracts (Deligne–Katz / θ > 1/2 Frontier)

Canonical interface structures isolating the analytic inputs strictly beyond the
Bombieri–Vinogradov barrier (`θ = 1/2`):
- `LevelOfDistributionCert`: level `θ ∈ (1/2, 1)` on a specified modulus class
  (e.g. smooth or well-factorable moduli).
- `BilinearTypeIIOverHalfCert`: bilinear Type II exponential/character-sum exponent
  beyond `1/2` (Deligne–Katz / spectral Kloosterman input, intentionally kept abstract
  to avoid formalizing `ℓ`-adic cohomology).
- `OverHalfBridgeCert`: links an over-half level of distribution to a `SignedEnergyBound`
  from `BoundedGapContract`.

@domain Contracts
@role analytic-over-half-interface
@status proved
@requires BoundedGapContract
@provides LevelOfDistributionCert, BilinearTypeIIOverHalfCert, OverHalfBridgeCert, overHalf_excess_pos
@combines-with BoundedGapContract, BoundedGapTarget, BombieriVinogradov
-/

namespace TwinPrimes.Contracts.AnalyticOverHalf

open TwinPrimes.Contracts.BoundedGap

/-- Level-of-distribution certificate strictly beyond Bombieri–Vinogradov (`1/2 < θ < 1`). -/
structure LevelOfDistributionCert where
  theta : ℝ
  h_gt_half : (1 : ℝ) / 2 < theta
  h_lt_one : theta < 1
  wellFactorable : Bool
  smoothBoundExp : ℝ
  h_smooth_nonneg : 0 ≤ smoothBoundExp

/-- Abstract bilinear Type II input beyond `θ = 1/2` (Deligne–Katz / Kloosterman layer). -/
structure BilinearTypeIIOverHalfCert where
  delta : ℝ
  h_delta_pos : 0 < delta
  h_delta_lt_half : delta < (1 : ℝ) / 2
  supportsSignedWeights : Bool

/-- Bridge certificate turning an over-half Type II input into a signed off-diagonal
energy bound compatible with `BoundedGapContract`. -/
structure OverHalfBridgeCert where
  level : LevelOfDistributionCert
  typeII : BilinearTypeIIOverHalfCert
  energy : SignedEnergyBound
  h_level_matches : (1 : ℝ) / 2 + typeII.delta ≤ level.theta

/-- Any `LevelOfDistributionCert` has strictly positive excess `θ - 1/2 > 0`. -/
theorem overHalf_excess_pos (c : LevelOfDistributionCert) :
    0 < c.theta - (1 : ℝ) / 2 := by
  linarith [c.h_gt_half]

#print axioms overHalf_excess_pos

end TwinPrimes.Contracts.AnalyticOverHalf
