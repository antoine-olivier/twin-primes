import TwinPrimes.Contracts.UpperSieveContract
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
@domain: TwinUpperBound
@role: target
@status: conditional-on:UpperBoundCert,TwoBandCreditSpec
@requires: TwinPrimes.Contracts.UpperSieveContract, Mathlib.Data.Real.Basic
@provides: upper_below_315, upper_below_315_of_two_band, upper_below_315_threshold
@combines-with: TwinPrimes.Contracts.UpperSieveContract, TwinPrimes.TwinUpperBound.TwinUpper316, TwinPrimes.TwinUpperBound.TwoBandExtended

# Twin-Prime Upper Bound Combination Target

Combines `UpperBoundCert` (`< 3.162910`) with `TwoBandCreditSpec` (signed credit on `Ω ≤ 3`)
to obtain the conditional strict upper bound `< 63 / 20 = 3.15`.
-/

namespace TwinPrimes.Targets.Upper

open TwinPrimes.Contracts.UpperSieve

/-- Main conditional combination theorem: combining the main sieve ceiling (`< 3.162910`)
with a compatible `Ω ≤ 3` signed credit exceeding `0.012910` yields `< 63 / 20 = 3.15`. -/
theorem upper_below_315 (u : UpperBoundCert) (c : TwoBandCreditSpec)
    (h_transfer : creditTransfer u c)
    (h_credit : (12910 : ℝ) / 1000000 < c.netCredit) :
    u.normalizedTwinDensity < (63 : ℝ) / 20 := by
  have h_base : u.baseline < (3162910 : ℝ) / 1000000 := u.h_baseline_lt
  have h_ineq : u.normalizedTwinDensity + c.netCredit ≤ u.baseline := h_transfer.2
  linarith

#print axioms upper_below_315

/-- Two-band mark-decomposition variant: if `z + (s + h) / 2 ≤ baseline + loss`
on `Ω ≤ 3` with net credit `> 0.012910`, then `zeroMarks < 63 / 20 = 3.15`. -/
theorem upper_below_315_of_two_band (u : UpperBoundCert) (c : TwoBandCreditSpec)
    (h_band : twoBandCoupling u c)
    (h_credit : (12910 : ℝ) / 1000000 < c.netCredit) :
    c.zeroMarks < (63 : ℝ) / 20 := by
  have h_base : u.baseline < (3162910 : ℝ) / 1000000 := u.h_baseline_lt
  have h_ineq : c.zeroMarks + (c.singleMarks + c.omittedSingletons) / 2 ≤
      u.baseline + c.reservationLoss := h_band.2
  have h_eq : c.netCredit = (c.singleMarks + c.omittedSingletons) / 2 - c.reservationLoss :=
    c.h_credit_eq
  linarith

#print axioms upper_below_315_of_two_band

/-- Non-strict credit threshold variant: `0.012910 ≤ netCredit` already suffices
because `u.baseline < 3.162910` is strict. -/
theorem upper_below_315_threshold (u : UpperBoundCert) (c : TwoBandCreditSpec)
    (h_transfer : creditTransfer u c)
    (h_credit : (12910 : ℝ) / 1000000 ≤ c.netCredit) :
    u.normalizedTwinDensity < (63 : ℝ) / 20 := by
  have h_base : u.baseline < (3162910 : ℝ) / 1000000 := u.h_baseline_lt
  have h_ineq : u.normalizedTwinDensity + c.netCredit ≤ u.baseline := h_transfer.2
  linarith

#print axioms upper_below_315_threshold

end TwinPrimes.Targets.Upper
