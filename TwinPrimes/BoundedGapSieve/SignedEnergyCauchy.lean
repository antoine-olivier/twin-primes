import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# Weighted Signed-Energy Cauchy–Schwarz Bound

Proves the two-level Cauchy–Schwarz inequality `weighted_abs_sum_sq_le` and asymptotic vanishing `normalized_abs_sum_tendsto_zero` for signed row energies.

@domain BoundedGapSieve
@role weighted-signed-energy-cauchy
@status proved
@requires none
@provides weighted_abs_sum_sq_le, normalized_abs_sum_tendsto_zero
@combines-with BoundedGapContract, BoundedGapTarget
-/

open Filter Topology

namespace TwinPrimes.BoundedGapSieve.SignedEnergyCauchy

/-- Weighted Cauchy–Schwarz over the rows selected at each site. -/
theorem weighted_abs_sum_sq_le {ι κ : Type*}
    (sites : Finset ι) (rows : ι → Finset κ) (B W : ι → κ → ℝ)
    (hW : ∀ i ∈ sites, ∀ j ∈ rows i, 0 < W i j) :
    (∑ i ∈ sites, ∑ j ∈ rows i, |B i j|) ^ 2 ≤
      (∑ i ∈ sites, ∑ j ∈ rows i, B i j ^ 2 / W i j) *
      (∑ i ∈ sites, ∑ j ∈ rows i, W i j) := by
  have he : ∀ i ∈ sites, ∀ j ∈ rows i, 0 ≤ B i j ^ 2 / W i j :=
    fun i hi j hj => div_nonneg (sq_nonneg _) (hW i hi j hj).le
  have hw : ∀ i ∈ sites, ∀ j ∈ rows i, 0 ≤ W i j :=
    fun i hi j hj => (hW i hi j hj).le
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul sites
    (fun i hi => Finset.sum_nonneg (he i hi))
    (fun i hi => Finset.sum_nonneg (hw i hi)) ?_
  intro i hi
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (rows i) (he i hi) (hw i hi) ?_
  intro j hj
  rw [sq_abs, div_mul_cancel₀ _ (hW i hi j hj).ne']

/-- All three normalized sums use the same sites, rows, index and factor. -/
theorem normalized_abs_sum_tendsto_zero {ι κ : Type*}
    (sites : ℕ → Finset ι) (rows : ℕ → ι → Finset κ)
    (B W : ℕ → ι → κ → ℝ) (c : ℕ → ℝ)
    (hW : ∀ n, ∀ i ∈ sites n, ∀ j ∈ rows n i, 0 < W n i j)
    (hc : ∀ n, 0 < c n)
    (henergy : Tendsto
      (fun n => c n * (∑ i ∈ sites n, ∑ j ∈ rows n i, B n i j ^ 2 / W n i j))
      atTop (𝓝 0))
    (hmass : ∃ C : ℝ, ∀ᶠ n in atTop,
      c n * (∑ i ∈ sites n, ∑ j ∈ rows n i, W n i j) ≤ C) :
    Tendsto (fun n => c n * (∑ i ∈ sites n, ∑ j ∈ rows n i, |B n i j|))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hmass
  have hlim := (henergy.mul_const C).sqrt
  rw [zero_mul, Real.sqrt_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (hc n).le
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  · refine hC.mono fun n hn => Real.le_sqrt_of_sq_le ?_
    have hbound := mul_le_mul_of_nonneg_left
      (weighted_abs_sum_sq_le (sites n) (rows n) (B n) (W n) (hW n)) (sq_nonneg (c n))
    rw [mul_pow]
    refine hbound.trans ?_
    rw [sq (c n), mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_left hn (mul_nonneg (hc n).le
      (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
        div_nonneg (sq_nonneg _) (hW n i hi j hj).le))

#print axioms weighted_abs_sum_sq_le
#print axioms normalized_abs_sum_tendsto_zero

end TwinPrimes.BoundedGapSieve.SignedEnergyCauchy
