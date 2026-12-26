import TwinPrimes.H1Record156.MangoldtWindow
import TwinPrimes.H1Record156.DistributionInterfaces
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absorbing the error on a logarithmic scale

At a fixed exponent A, only one additional power of log on the upper side
of the error is needed. The comparison with the actual weighted sum must
still be supplied. The abstract distribution predicates alone give no
information about this sum.

@domain H1Record156
@role logarithmic-error-absorption
@status proved
@requires MangoldtWindow, DistributionInterfaces
@provides logSaving_absorbs, primeGapLiminf_le_156_of_logSaving, primeGapLiminf_le_156_of_bv
-/

namespace TwinPrimes.H1Record156
open Filter

/-- A fixed power of the logarithm costs less than any positive fraction
of the main term on the square-root scale. -/
theorem sqrt_lt_logScale (A C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, C * Real.sqrt X < c * X / Real.log X ^ A := by
  have h := ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left C).def
    (half_pos hc)
  filter_upwards [h, eventually_gt_atTop 1] with X hX hx
  have hx0 : 0 < X := lt_trans zero_lt_one hx
  have hl := Real.log_pos hx
  simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg X)] at hX
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hl A)]
  calc
    _ = C * Real.log X ^ A * Real.sqrt X := by ring
    _ ≤ c / 2 * Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hX) (Real.sqrt_nonneg _)
    _ = c / 2 * X := by rw [mul_assoc, Real.mul_self_sqrt hx0.le]
    _ < c * X := mul_lt_mul_of_pos_right (half_lt_self hc) hx0

/-- The error can have either sign. No bound on a negative error is required. -/
theorem logSaving_absorbs (A K C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, C * Real.sqrt X + K * X / Real.log X ^ (A + 1) <
      c * X / Real.log X ^ A := by
  filter_upwards [sqrt_lt_logScale A C (half_pos hc), eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (K / (c / 2)))] with X hs hx hk
  have hl := Real.log_pos hx
  have hx0 := lt_trans zero_lt_one hx
  have he : K * X / Real.log X ^ (A + 1) ≤ c / 2 * X / Real.log X ^ A := by
    rw [Real.rpow_add hl, Real.rpow_one, mul_comm (Real.log X ^ A), ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_iff₀ hl).mpr (by
        have hK := (div_le_iff₀ (half_pos hc)).mp hk
        nlinarith only [mul_le_mul_of_nonneg_right hK hx0.le]))
      (Real.rpow_nonneg hl.le _)
  exact (add_lt_add_of_lt_of_le hs he).trans_eq (by ring)

theorem shiftBound_tendsto : Tendsto (fun N => (shiftBound N : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop_mono (fun n => show n ≤ shiftBound n by unfold shiftBound; omega) tendsto_id

/-- A single one-sided lower estimate on a cofinal set of windows. -/
theorem primeGapLiminf_le_156_of_logSaving (w : ℕ → ℕ → ℝ) (A K : ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ N in atTop, c * shiftBound N / Real.log (shiftBound N) ^ A ≤
      mangoldtExcess w N + K * shiftBound N / Real.log (shiftBound N) ^ (A + 1)) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_mangoldt w
  intro C
  refine (h.and_eventually (shiftBound_tendsto.eventually (logSaving_absorbs A K C hc))).mono ?_
  exact fun _ hN => lt_of_add_lt_add_right (hN.2.trans_le hN.1)

/-- A BV discrepancy is usable once related to the actual sum, and only
at exponent A + 1. In particular this applies to combined_bv. -/
theorem primeGapLiminf_le_156_of_bv (w : ℕ → ℕ → ℝ) {d : ℝ → ℝ}
    (hd : HasBVSaving d) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (h : ∃ᶠ N in atTop, c * shiftBound N / Real.log (shiftBound N) ^ A ≤
      mangoldtExcess w N + d (shiftBound N)) :
    primeGapLiminf ≤ (156 : EReal) := by
  obtain ⟨K, X₀, _, _, hK⟩ := hd (A + 1) (by linarith)
  apply primeGapLiminf_le_156_of_logSaving w A K hc
  refine (h.and_eventually (shiftBound_tendsto.eventually (eventually_ge_atTop X₀))).mono ?_
  exact fun N hn => hn.1.trans (add_le_add le_rfl ((le_abs_self _).trans (hK _ hn.2)))

#print axioms logSaving_absorbs
#print axioms primeGapLiminf_le_156_of_logSaving
#print axioms primeGapLiminf_le_156_of_bv
end TwinPrimes.H1Record156
