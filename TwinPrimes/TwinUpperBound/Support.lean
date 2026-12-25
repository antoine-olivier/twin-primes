import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Data.Real.Basic, Mathlib.Tactic.Linarith
@provides: Allowed, insert_small, length_range
@combines-with: Ratio, PascadiPlacement

Margins for applying the three-factor convolution estimate.
All parameters are exponents in base X. This file checks inequalities
only, not the distribution theorem or the construction of the sequences. -/

namespace Support

/-- Conditions (4.15) expressed in logarithms to base X. -/
def Allowed (eps n a b c : ℝ) : Prop :=
  a ≤ n - eps ∧ 2*n + b + 2*c ≤ 1 - 15*eps ∧
  2*n + 5*b + 2*c ≤ 2 - 40*eps

/-- Bounds (5.3) at the larger of the actual length and the lower
endpoint. Allow a small divisor of exponent t, which must be placed too. -/
theorem insert_small {d n a b c t : ℝ}
    (hd : 0 < d) (hn : 2*(d/100) ≤ n) (ht : t ≤ d/4)
    (ha : a ≤ max n (2*d) - d)
    (hb : 2 * max n (2*d) + b + 2*c ≤ 1 - d)
    (hc : 2 * max n (2*d) + 5*b + 2*c ≤ 2 - d) :
    Allowed (d/100) n a b (c+t) ∨ Allowed (d/100) n 0 b (c+a+t) := by
  by_cases h : a ≤ n - d/100
  · left
    have hu := le_max_left n (2*d)
    exact ⟨h, by linarith, by linarith⟩
  · right
    have hn' : n < 2*d := by
      apply lt_of_not_ge
      intro hlarge
      rw [max_eq_left hlarge] at ha
      linarith
    rw [max_eq_right hn'.le] at ha hb hc
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The clamped exponent is in the range of Proposition 5.2. -/
theorem length_range {n d : ℝ} (hd : 0 < d) (hs : d < 1 / 100000)
    (hn : n ≤ 1/3 + d/100) :
    2*d ≤ max n (2*d) ∧ max n (2*d) ≤ 1/3 + d :=
  ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩

#print axioms insert_small
#print axioms length_range

end Support
