import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit Multi-Prime Small Gap Exponents (m >= 9)

Formal Lean 4 verification of the analytic chain proving `M_k > 4 * m` for all
`m >= 9` at `k = ceil(6 * m^2 * exp(4 * m))`, `R = exp(4 * m + 1)`, and
`mu = 1 - 1 / (4 * m)`, matching `research/2026-12-25-explicit-am-theorem.md`.

@domain ShortGapFrequency
@role multi-prime-exponent-bounds
@status proved
@requires none
@provides log_one_add_exp_gt, exp_one_lt_27183, step1_main_term, step2_margin, step3_chebyshev_loss, step4_conclusion
@combines-with WHCert48Bridge, SmallGapTransfer, ShortGapContract, ShortGapTarget
-/

namespace TwinPrimes.ShortGapFrequency.MultiPrimeExponents

/-- `4 * m + 1 < log(1 + exp(4 * m + 1))` for every real `m`. -/
theorem log_one_add_exp_gt (m : ℝ) :
    4 * m + 1 < Real.log (1 + Real.exp (4 * m + 1)) := by
  have hpos : 0 < Real.exp (4 * m + 1) := Real.exp_pos _
  have hlt : Real.exp (4 * m + 1) < 1 + Real.exp (4 * m + 1) := by linarith
  have hlog := Real.log_lt_log hpos hlt
  rwa [Real.log_exp] at hlog

/-- `e = exp 1 < 2.7183`. -/
theorem exp_one_lt_27183 : Real.exp 1 < (27183 : ℝ) / 10000 := by
  have h := Real.exp_one_lt_d9
  linarith

/-- Step 1: Main term `(1 - 1/(4m)) * L^2 / (L - r) > 4m + 0.93` for `m >= 9`,
`L > 4m + 1`, and `0.99 < r < 1`. -/
theorem step1_main_term (m L r : ℝ)
    (hm : 9 ≤ m) (hL : 4 * m + 1 < L) (hr_lo : (99 : ℝ) / 100 < r) (hr_hi : r < 1) :
    4 * m + (93 : ℝ) / 100 < (1 - 1 / (4 * m)) * (L ^ 2 / (L - r)) := by
  have hm0 : 0 < m := by linarith
  have hLr : 0 < L - r := by linarith
  have hmu_pos : 0 < 1 - 1 / (4 * m) := by
    have : 1 / (4 * m) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  -- L^2 / (L - r) > L + r since L^2 - (L + r)(L - r) = r^2 > 0
  have hfrac : L + r < L ^ 2 / (L - r) := by
    rw [lt_div_iff₀ hLr]
    nlinarith
  have hprod : (1 - 1 / (4 * m)) * (4 * m + (199 : ℝ) / 100) <
      (1 - 1 / (4 * m)) * (L ^ 2 / (L - r)) := by
    apply mul_lt_mul_of_pos_left _ hmu_pos
    linarith
  have h1 : (1 - 1 / (4 * m)) * (4 * m + (199 : ℝ) / 100) =
      4 * m + (99 : ℝ) / 100 - (199 : ℝ) / (400 * m) := by
    field_simp
    ring
  have hsmall : (199 : ℝ) / (400 * m) ≤ (6 : ℝ) / 100 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- Step 2: Concentration margin `k*(1 - mu) + mu - T > 1.49 * m * E` for `m >= 9`. -/
theorem step2_margin (m E e1 k T : ℝ)
    (hm : 9 ≤ m) (hE : 0 < E) (he1 : e1 < (27183 : ℝ) / 10000)
    (hk : 6 * m ^ 2 * E ≤ k) (hT : T ≤ e1 * E / (4 * m)) :
    (149 : ℝ) / 100 * m * E < k * (1 / (4 * m)) + (1 - 1 / (4 * m)) - T := by
  have hm0 : 0 < m := by linarith
  have hk_term : (3 : ℝ) / 2 * m * E ≤ k * (1 / (4 * m)) := by
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hT_bound : e1 * E / (4 * m) < (1 : ℝ) / 100 * m * E := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : e1 < (4 : ℝ) / 100 * m ^ 2 := by nlinarith
    nlinarith
  have hmu_pos : 0 < 1 - 1 / (4 * m) := by
    have : 1 / (4 * m) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  linarith

/-- Step 3: Chebyshev loss `(k - 1) * var / margin^2 < 0.46 / m^2` for `m >= 9`. -/
theorem step3_chebyshev_loss (m E e1 k c1 var margin : ℝ)
    (hm : 9 ≤ m) (hE : 0 < E) (he1_pos : 0 < e1) (he1 : e1 < (27183 : ℝ) / 10000)
    (hk_hi : k ≤ (601 : ℝ) / 100 * m ^ 2 * E)
    (hc1 : 4 * m < c1) (hvar_nonneg : 0 ≤ var) (hvar : var ≤ e1 * E / c1 ^ 2)
    (hmargin : (149 : ℝ) / 100 * m * E < margin) :
    (k - 1) * var / margin ^ 2 < (46 : ℝ) / (100 * m ^ 2) := by
  have hm0 : 0 < m := by linarith
  have hc1_pos : 0 < c1 := by linarith
  have hmargin_pos : 0 < margin := by nlinarith
  have hvar2 : var < e1 * E / (16 * m ^ 2) := by
    have h1 : e1 * E / c1 ^ 2 < e1 * E / (16 * m ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hc2 : 16 * m ^ 2 < c1 ^ 2 := by nlinarith
      have hprod : 0 < e1 * E := mul_pos he1_pos hE
      nlinarith
    linarith
  have hnum : (k - 1) * var < (601 : ℝ) / 100 * m ^ 2 * E * (e1 * E / (16 * m ^ 2)) := by
    have hk1 : k - 1 < (601 : ℝ) / 100 * m ^ 2 * E := by linarith
    have hk_pos : 0 < (601 : ℝ) / 100 * m ^ 2 * E := by positivity
    nlinarith
  have hnum_simp : (601 : ℝ) / 100 * m ^ 2 * E * (e1 * E / (16 * m ^ 2)) =
      (601 : ℝ) / 1600 * e1 * E ^ 2 := by
    field_simp
    ring
  rw [hnum_simp] at hnum
  have hden : ((149 : ℝ) / 100) ^ 2 * m ^ 2 * E ^ 2 < margin ^ 2 := by
    have hme : 0 < (149 : ℝ) / 100 * m * E := by positivity
    nlinarith [sq_nonneg (margin - (149 : ℝ) / 100 * m * E)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hconst : (601 : ℝ) / 1600 * e1 * (100 * m ^ 2) < 46 * (((149 : ℝ) / 100) ^ 2 * m ^ 2) := by
    have hm2 : 0 < m ^ 2 := by positivity
    have hc : (601 : ℝ) / 1600 * e1 * 100 < 46 * ((149 : ℝ) / 100) ^ 2 := by linarith
    nlinarith
  have hE2 : 0 < E ^ 2 := by positivity
  nlinarith

/-- Step 4: Final combination `M_main * (1 - loss) > 4 * m + 0.72 > 4 * m` for `m >= 9`. -/
theorem step4_conclusion (m M_main loss : ℝ)
    (hm : 9 ≤ m) (hmain : 4 * m + (93 : ℝ) / 100 < M_main)
    (_hloss_nonneg : 0 ≤ loss) (hloss : loss < (46 : ℝ) / (100 * m ^ 2)) :
    4 * m < M_main * (1 - loss) := by
  have hm0 : 0 < m := by linarith
  have hloss_lt1 : loss < 1 := by
    have : (46 : ℝ) / (100 * m ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have h1 : (4 * m + (93 : ℝ) / 100) * (1 - (46 : ℝ) / (100 * m ^ 2)) <
      M_main * (1 - loss) := by
    have hmain_pos : 0 < 4 * m + (93 : ℝ) / 100 := by linarith
    have h1ml_pos : 0 < 1 - (46 : ℝ) / (100 * m ^ 2) := by
      have : (46 : ℝ) / (100 * m ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
    nlinarith
  have h2 : (4 * m + (93 : ℝ) / 100) * (1 - (46 : ℝ) / (100 * m ^ 2)) =
      4 * m + (93 : ℝ) / 100 - (184 : ℝ) / (100 * m) - (4278 : ℝ) / (10000 * m ^ 2) := by
    field_simp
    ring
  have hb1 : (184 : ℝ) / (100 * m) ≤ (21 : ℝ) / 100 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hb2 : (4278 : ℝ) / (10000 * m ^ 2) ≤ (1 : ℝ) / 100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

#print axioms log_one_add_exp_gt
#print axioms exp_one_lt_27183
#print axioms step1_main_term
#print axioms step2_margin
#print axioms step3_chebyshev_loss
#print axioms step4_conclusion

end TwinPrimes.ShortGapFrequency.MultiPrimeExponents
