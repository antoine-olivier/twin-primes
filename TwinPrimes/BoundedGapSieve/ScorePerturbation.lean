import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sieve Score Perturbation Bound

Bounds the change in weighted quadratic sieve score `∑ (S_i + F_i)^2 / W_i - ∑ S_i^2 / W_i` by `2 ∑ |F_i|` (`score_change`).

@domain BoundedGapSieve
@role sieve-score-perturbation-bound
@status proved
@requires none
@provides score_change
@combines-with BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.ScorePerturbation

/-- S is the sum of the retained terms, F the sum of the removed terms. -/
theorem score_change {ι : Type*} (I : Finset ι) (W S F : ι → ℝ)
    (hw : ∀ i ∈ I, 0 < W i)
    (hs : ∀ i ∈ I, |S i| ≤ W i)
    (ht : ∀ i ∈ I, |S i + F i| ≤ W i) :
    |(∑ i ∈ I, (S i + F i)^2 / W i) - ∑ i ∈ I, (S i)^2 / W i| ≤
      2 * ∑ i ∈ I, |F i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← sub_div, show (S i + F i)^2 - S i ^ 2 = F i * ((S i + F i) + S i) by ring,
    abs_div, abs_of_pos (hw i hi), abs_mul, div_le_iff₀ (hw i hi)]
  have h : |S i + F i + S i| ≤ W i + W i :=
    (abs_add_le _ _).trans (add_le_add (ht i hi) (hs i hi))
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg (F i))).trans_eq (by ring)

#print axioms score_change

end TwinPrimes.BoundedGapSieve.ScorePerturbation
