import TwinPrimes.TwinUpperBound.SignedWindowIdentity
import TwinPrimes.TwinUpperBound.EnhancedBetaBound

/-!
@domain: TwinUpperBound
@role: theorem
@status: conditional-on:Hyp
@requires: TwinPrimes.TwinUpperBound.SignedWindowIdentity, TwinPrimes.TwinUpperBound.EnhancedBetaBound
@provides: Choice, extended, fine, u, v, w, c, Hyp, local_bound, transfer, extension_bound, fine_bound, fine_standard
@combines-with: SignedWindowIdentity, EnhancedBetaBound, FifthEdgeBound

Conditional bridge from three estimates on actual counts.
The bounds are fixed independently of the size of the prime window.
The third-mark improvement is kept unrounded on each side.
No term in the assumptions is the twin-prime counting function. -/

open Filter
noncomputable section
namespace TwinPrimes.TwinUpperBound.FixedCutoffBridge
open DyadicWindowing
open SingularSeriesEndpoints (singularSeries singularSeries_pos standardCount)
open LocalWindowTransfer (T)

structure Choice where
  fourthA : ℝ
  fourthB : ℝ
  credit : ℝ
  fifth : ℝ
  extraA : ℝ := 0
  extraB : ℝ := 0

def extended : Choice := ⟨173389766905, 155080481071, 2285478618903, 794078703563, 0, 0⟩
def fine : Choice := ⟨188537400930, 170665289424, 3681018010627, 794078703563, 0, 0⟩

/-- Sifted count before the marked quotients are subtracted. -/
def u (r : Choice) : ℝ :=
  10 / 3 * (1 + 9267332999010 / T) -
  (1362556085928 + 1507917792424 + 211218165438 + r.extraA) / T -
  101230678358996 / T * (366224437212 / T) -
  (61160859 + r.fourthA) / T

/-- Marked quotients, raw coefficient before multiplication by 1/2. -/
def v (r : Choice) : ℝ :=
  (96485891318413 + 2 * 319608540172 +
    141665456182 + 2983904035211 + 1721128720999 + r.extraB +
    2 * (901459832304 + r.fifth) +
    2787301760 + 227726368 + 2436871632 + r.fourthB + 2 * 38662473920) / T +
    101230678358996 / T * (370939003725 / T)

/-- Uniform exceptional cost minus a single compatible sector credit. -/
def w (r : Choice) : ℝ :=
  EnhancedBetaBound.referencePrice * (2746730186936 / T) - r.credit / 10000000000000000

def c (r : Choice) : ℝ := u r - v r / 2 + w r

def Hyp (r : Choice) : Prop :=
  SignedWindowIdentity.Separate singularSeries 0.16 0.259555 (u r) (v r) (w r)

theorem local_bound {r : Choice} (h : Hyp r) : LocalUpper singularSeries (c r) :=
  SignedWindowIdentity.local_upper (by norm_num) (by norm_num) h

theorem transfer {r : Choice} {z : ℝ} (h : Hyp r) (hc : 0 ≤ c r) (hz : c r < z) :
    (limsup (fun x => standardCount x / mainTerm singularSeries x) atTop ≤ c r) ∧
    (limsup (fun x => count x / mainTerm singularSeries x) atTop ≤ c r) ∧
    (∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < z) :=
  ⟨SingularSeriesEndpoints.standard_limsup singularSeries_pos hc (local_bound h),
   global_limsup singularSeries_pos hc (local_bound h),
   SingularSeriesEndpoints.standard_eventually singularSeries_pos hc (local_bound h) hz⟩

theorem extension_bound : 0 ≤ c extended ∧ c extended ≤ EnhancedBetaBound.bound := by
  norm_num [c, u, v, w, extended, EnhancedBetaBound.referencePrice, EnhancedBetaBound.bound, T]

theorem fine_bound :
    0 ≤ c fine ∧ c fine ≤ 189876597154259146070654111504 / (6 * T^2) ∧
    189876597154259146070654111504 / (6 * T^2) < 3.164610 := by
  norm_num [c, u, v, w, fine, EnhancedBetaBound.referencePrice, T]

theorem fine_standard (h : Hyp fine) :
    limsup (fun x => standardCount x / mainTerm singularSeries x) atTop < 3.164610 ∧
    (∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.164610) := by
  have hlt := fine_bound.2.1.trans_lt fine_bound.2.2
  have h' := transfer h fine_bound.1 hlt
  exact ⟨h'.1.trans_lt hlt, h'.2.2⟩

#print axioms local_bound
#print axioms transfer
#print axioms extension_bound
#print axioms fine_bound
#print axioms fine_standard
end TwinPrimes.TwinUpperBound.FixedCutoffBridge
