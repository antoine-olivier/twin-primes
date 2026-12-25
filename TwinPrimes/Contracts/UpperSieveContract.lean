import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
@domain: TwinUpperBound
@role: contract
@status: unconditional
@requires: Mathlib.Data.Real.Basic
@provides: CutoffSpec, UpperBoundCert, TwoBandCreditSpec, compatibleCutoffs, creditTransfer, twoBandCoupling
@combines-with: TwinPrimes.Targets.UpperTarget, TwinPrimes.TwinUpperBound.TwinUpper316, TwinPrimes.TwinUpperBound.TwoBandExtended

# Upper Sieve Contracts

Canonical interface structures for twin-prime upper-bound sieve inputs:
- `CutoffSpec`: shared mark-cutoff parameters and distribution level.
- `UpperBoundCert`: normalized upper-bound ceiling from the main sieve chain.
- `TwoBandCreditSpec`: signed credit extracted on the `Ω ≤ 3` stratum.

No heavy proofs or domain-folder imports appear here.
-/

namespace TwinPrimes.Contracts.UpperSieve

/-- Shared cutoff parameters (`0 < alpha ≤ beta ≤ gamma < 1`) and distribution level. -/
structure CutoffSpec where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  level : ℝ
  h_alpha_pos : 0 < alpha
  h_alpha_beta : alpha ≤ beta
  h_beta_gamma : beta ≤ gamma
  h_gamma_lt_one : gamma < 1
  h_level_pos : 0 < level

/-- Conditional upper-bound certificate for `π₂*(x) / (S x / log² x)`. -/
structure UpperBoundCert where
  cutoffs : CutoffSpec
  baseline : ℝ
  normalizedTwinDensity : ℝ
  h_nonneg : 0 ≤ normalizedTwinDensity
  h_le_baseline : normalizedTwinDensity ≤ baseline
  h_baseline_lt : baseline < (3162910 : ℝ) / 1000000

/-- Signed credit specification on the `Ω ≤ 3` two-band stratum. -/
structure TwoBandCreditSpec where
  cutoffs : CutoffSpec
  zeroMarks : ℝ
  singleMarks : ℝ
  doubleMarks : ℝ
  omittedSingletons : ℝ
  reservationLoss : ℝ
  netCredit : ℝ
  h_omitted_nonneg : 0 ≤ omittedSingletons
  h_double_nonneg : 0 ≤ doubleMarks
  h_loss_nonneg : 0 ≤ reservationLoss
  h_credit_eq : netCredit = (singleMarks + omittedSingletons) / 2 - reservationLoss

/-- Compatibility predicate ensuring both certificates share the same cutoffs. -/
def compatibleCutoffs (u : UpperBoundCert) (c : TwoBandCreditSpec) : Prop :=
  u.cutoffs = c.cutoffs

/-- Transfer predicate: signed credit on `Ω ≤ 3` lowers the effective twin-prime ceiling. -/
def creditTransfer (u : UpperBoundCert) (c : TwoBandCreditSpec) : Prop :=
  u.cutoffs = c.cutoffs ∧ u.normalizedTwinDensity + c.netCredit ≤ u.baseline

/-- Stratum coupling predicate directly matching `TwoBandExtended.strict_gain`. -/
def twoBandCoupling (u : UpperBoundCert) (c : TwoBandCreditSpec) : Prop :=
  u.cutoffs = c.cutoffs ∧
    c.zeroMarks + (c.singleMarks + c.omittedSingletons) / 2 ≤ u.baseline + c.reservationLoss

end TwinPrimes.Contracts.UpperSieve
