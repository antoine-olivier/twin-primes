import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Gap Interior and Multidimensional Limit-Point Contracts

Canonical interface structures for uniform gap-interior bounds and multidimensional limit points:
- `InteriorDisagreementSpec`: 4th-moment disagreement bound on interior prime-gap starts.
- `MultidimBlockAlloc`: asymmetric Maynard–Tao–BFM block allocation (`m(d) = 8d² - 4d + 3`).

No heavy proofs or domain-folder imports appear here.

@domain Contracts
@role contract
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Tactic
@provides InteriorDisagreementSpec, MultidimBlockAlloc, mdThresholdFormula
@combines-with TwinPrimes.GapInteriors.GapInteriorUniform, TwinPrimes.GapInteriors.LimitPointsMultidim
-/

namespace TwinPrimes.Contracts.GapInterior

/-- Fourth-moment disagreement specification for uniform gap-interior bounds. -/
structure InteriorDisagreementSpec where
  X : ℝ
  L : ℝ
  r : ℝ
  mu : ℝ
  fourthMoment : ℝ
  disagreementCard : ℝ
  windowCount : ℝ
  hX_pos : 0 < X
  hL_pos : 0 < L
  hr_ge : 1 ≤ r
  hne : mu ≠ r
  h_fourth_nonneg : 0 ≤ fourthMoment
  h_markov : disagreementCard ≤ min windowCount (fourthMoment / |mu - r| ^ 4)

/-- Asymmetric multidimensional block allocation for limit points in `L_d ∩ Δ_T^(d)`. -/
structure MultidimBlockAlloc where
  d : ℕ
  m : ℕ
  C : ℝ
  T : ℝ
  volL : ℝ
  volDelta : ℝ
  Kmax : ℝ
  hd_pos : 1 ≤ d
  hC_pos : 0 < C
  hT_pos : 0 < T
  hK_pos : 0 < Kmax
  h_threshold : 2 * (d : ℝ) ^ 2 * C - 4 * (d : ℝ) + 2 < (m : ℝ)
  h_vol_nonneg : 0 ≤ volL
  h_delta_pos : 0 < volDelta

/-- Optimal block count `m(d) = 8d² - 4d + 3` for pure Bombieri–Vinogradov (`C = 4`). -/
def mdThresholdFormula (d : ℕ) : ℕ := 8 * d ^ 2 - 4 * d + 3

end TwinPrimes.Contracts.GapInterior
