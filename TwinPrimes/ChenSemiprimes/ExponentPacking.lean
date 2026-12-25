import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
# Exponent Packing

Sufficient linear inequalities on exponent maxima with small factors reserved,
together with integer budget differences.

@domain ChenSemiprimes
@role certificate
@status verified
@requires Mathlib.Tactic.Linarith, Mathlib.Data.Real.Basic
@provides fits, three, budgets
@combines-with TwinPrimes.ChenSemiprimes.PascadiReturn, TwinPrimes.ChenSemiprimes.IntegratedEnvelope
-/

namespace TwinPrimes.ChenSemiprimes.ExponentPacking

/-- Sufficient inequalities (6) on exponent maxima with small factors reserved. -/
def fits (t δ a b c : ℝ) : Prop :=
  a + δ/100 ≤ t - δ/1000 ∧
  2*t + b + 2*c ≤ 1 - 15*δ/1000 ∧
  2*t + 5*b + 2*c ≤ 2 - 40*δ/1000

theorem three (t δ x y r : ℝ) (dt : 0 < δ) (dd : δ < 1/100000)
    (tl : 274/1000 ≤ t) (th : t ≤ 315/1000)
    (_hr : 0 ≤ r) (_hy : r ≤ y) (hx : y ≤ x)
    (one : 3*x ≤ 2/3 - δ) (third : x+y+3*r ≤ 2/3 - δ) :
    fits t δ (y+r) x 0 ∨ fits t δ x y r := by
  by_cases h : y + r ≤ t - δ/10
  · left
    unfold fits
    constructor
    · linarith
    constructor <;> linarith
  · right
    unfold fits
    constructor
    · linarith
    constructor <;> linarith

theorem budgets :
    (60453879405324 : ℤ) - 65887917258630 = -5434037853306 ∧
    (60698138441335 : ℤ) - 60631821256534 = 66317184801 ∧
    (60729854399222 : ℤ) - 60453879157773 = 275975241449 ∧
    (60728984778280 : ℤ) - 60421735309623 = 307249468657 := by decide

#print axioms three
#print axioms budgets

end TwinPrimes.ChenSemiprimes.ExponentPacking
