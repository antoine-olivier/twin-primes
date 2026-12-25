import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponent margins for the common twin weight

Arithmetic in §§1–6 of `twin-weight-lift.md`. These inequalities do not
establish the limiting moment formula or any distribution estimate.

@domain ParityBarriers
@role common-weight-exponent-margins
@status proved
@requires none
@provides a, b, s, σ, quadratic, moment_identity, quadratic_slack, small_divisor_budget
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.WeightBudget

noncomputable section

def a : ℝ := 1 / 23
def b : ℝ := 57 / 250
def s : ℝ := 1 / 10000
def σ : ℝ := 2 * b + s

/-- Candidate limit of the centering constant. -/
def quadratic (x y : ℝ) : ℝ := (y - x) * (1 - x - 3 * (y - x) / 2)

theorem moment_identity (x y : ℝ) :
    (y - x) - (y - x) ^ 2 - (y ^ 2 - x ^ 2) / 2 = quadratic x y := by
  unfold quadratic
  ring

theorem quadratic_slack :
    quadratic a b = 8293837 / 66125000 ∧
    quadratic a b - 1 / 8 = 7053 / 16531250 ∧
    1 / 8 < quadratic a b := by
  norm_num [quadratic, a, b]

/-- Put r = 2^(-1/2) in the geometric series for the small bands. -/
theorem small_divisor_budget {r : ℝ} (hr : r ^ 2 = 1 / 2) :
    4 / 1000000 / (1 - r) ^ 2 + 4 / 1000000000000 < s := by
  have hr' : r < 71 / 100 := by
    linarith only [hr, sq_nonneg (r - 71 / 100)]
  have hd : (29 / 100 : ℝ) ^ 2 ≤ (1 - r) ^ 2 := by
    linarith only [hr', sq_nonneg (r - 71 / 100)]
  have hp : 0 < (1 - r) ^ 2 := lt_of_lt_of_le (by norm_num) hd
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hp]
  unfold s
  linarith only [hd]

theorem prime_budget :
    σ = 4561 / 10000 ∧ 1 / 2 - a - σ = 97 / 230000 ∧
    a + σ < 1 / 2 := by
  norm_num [σ, a, b, s]

theorem fourier_budget :
    1 - 2 * a - 2 * σ = 97 / 115000 ∧ -1 + 2 * σ + 2 * a < 0 := by
  norm_num [σ, a, b, s]

theorem resonance_budget :
    a - 2 * s = 4977 / 115000 ∧ 2 * s - a < 0 := by
  norm_num [a, s]

/-- Both correction bands are disjoint and inside the central band. -/
theorem correction_bands :
    0 < s ∧ s < a ∧ a < 6 / 100 ∧ (6 : ℝ) / 100 < 10 / 100 ∧
    (10 : ℝ) / 100 < 11 / 100 ∧ (11 : ℝ) / 100 < 15 / 100 ∧
    15 / 100 < b ∧ b < 1 / 2 := by
  norm_num [a, b, s]

/-- Prime Gram matrix and cumulative Fourier rounding error in §5. -/
theorem prime_correction_budget :
    (15 : ℝ) / 100 < 1 / 2 ∧ 1 - 3 * a - 30 / 100 = 131 / 230 ∧
    3 * a + 30 / 100 - 1 < 0 := by
  norm_num [a]

/-- Diagonal and column norm errors for the second correction in §6. -/
theorem start_correction_budget :
    (30 : ℝ) / 100 - 1 < 0 ∧ 1 - 4 * a - 30 / 100 = 121 / 230 ∧
    4 * a - 70 / 100 < 0 := by
  norm_num [a]

/-- Above the proposed cutoff, the budget forces y - x < 2/11.
For a positive width, bound the quadratic by its tangent at 2/11
with x fixed at 1/22. Nonpositive widths give a nonpositive value. -/
theorem quadratic_ceiling {x y : ℝ} (hx : 1 / 22 ≤ x)
    (hbudget : 2 * y + x < 1 / 2) : quadratic x y < 15 / 121 := by
  unfold quadratic
  by_cases hd : 0 < y - x
  · have hwidth : y - x < 2 / 11 := by linarith
    have hprod := mul_nonneg hd.le (sub_nonneg.mpr hx)
    linarith only [hwidth, hprod, sq_nonneg (y - x - 2 / 11)]
  · have hfactor : 0 ≤ 1 - x - 3 * (y - x) / 2 := by linarith
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) hfactor)
      (by norm_num)

theorem infeasible_from_one_over_twenty_two {x y : ℝ} (hx : 1 / 22 ≤ x)
    (hbudget : 2 * y + x < 1 / 2) (hc : 1 / 8 < quadratic x y) : False := by
  linarith only [quadratic_ceiling hx hbudget, hc]

#print axioms moment_identity
#print axioms quadratic_slack
#print axioms small_divisor_budget
#print axioms prime_budget
#print axioms fourier_budget
#print axioms resonance_budget
#print axioms correction_bands
#print axioms prime_correction_budget
#print axioms start_correction_budget
#print axioms quadratic_ceiling
#print axioms infeasible_from_one_over_twenty_two

end

end TwinPrimes.ParityBarriers.WeightBudget
