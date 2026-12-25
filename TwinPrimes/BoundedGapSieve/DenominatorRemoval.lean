import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted Cauchy Denominator Removal

Eliminates variable `(1 + m i)` denominators in weighted quadratic energy sums via Cauchy–Schwarz (`remove_weight`).

@domain BoundedGapSieve
@role weighted-cauchy-denominator-removal
@status proved
@requires none
@provides remove_weight
@combines-with BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.DenominatorRemoval

/-- Row weights μ include 1/d. The variable m is the relative excess mass.
The energy on the left has no variable denominator. -/
theorem remove_weight {ι : Type*} (I : Finset ι) (μ b m : ι → ℝ)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (hm : ∀ i ∈ I, |b i| ≤ m i) :
    (∑ i ∈ I, μ i * b i ^ 2) ^ 2 ≤
      (∑ i ∈ I, μ i * b i ^ 2 / (1 + m i)) *
      (∑ i ∈ I, μ i * m i ^ 2 * (1 + m i)) := by
  have pos (i) (hi : i ∈ I) : 0 < 1 + m i :=
    add_pos_of_pos_of_nonneg one_pos ((abs_nonneg _).trans (hm i hi))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i hi => div_nonneg (mul_nonneg (hμ i hi) (sq_nonneg _)) (pos i hi).le)
    (fun i hi => mul_nonneg (mul_nonneg (hμ i hi) (sq_nonneg _)) (pos i hi).le) ?_
  intro i hi
  have hb : b i ^ 2 ≤ m i ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (b i)) (hm i hi) 2
  rw [sq (μ i * b i ^ 2), mul_comm (μ i * m i ^ 2), ← mul_assoc _ (1 + m i) (μ i * m i ^ 2),
    div_mul_cancel₀ _ (pos i hi).ne']
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (hμ i hi))
    (mul_nonneg (hμ i hi) (sq_nonneg _))

#print axioms remove_weight

end TwinPrimes.BoundedGapSieve.DenominatorRemoval
