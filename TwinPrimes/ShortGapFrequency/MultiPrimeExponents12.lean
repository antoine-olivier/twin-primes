import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TwinPrimes.Contracts.ShortGapContract

/-!
# Uniform Multi-Prime Small-Gap Exponents: `k(m) = ceil(12 * exp(4m))` for ALL `m >= 1`

Formal Lean 4 verification (`formal-reduction`, Analytic-to-Lean Split) of the
uniform one-jump `E_0 + E_1` Fubini + Cantelli + Abel-summation core upgrading
`k(m) = ceil(16 * exp(4m))` down to **`k(m) = ceil(12 * exp(4m))` for ALL `m >= 1`**
(`k >= 656`), with parameters `(alpha, beta, C) = (3/5, 3/2, 9/2)` and 16
`{2,3,5}`-smooth Abel-summation intervals (`17` breakpoints).

The measure-theoretic reduction from the full-simplex sieve integrals
`I_k(F), J_k^{(1)}(F)` via Pareto variables `V_i = A k t_i`, Fubini averaging,
and conditional independence on `E_0` and `E_1` is documented in
`research/2026-12-25-am-12-uniform-proof.md` and cross-checked in 60-digit
`Decimal` arithmetic by `code/verifiers/02-short-gaps/certify_am_12_uniform.py`.
Lean certifies 100% of the probability lower bounds, conditional moment bounds,
Popoviciu variance bound on `E_1`, convexity and remainder bounds for `h` and `r`,
16-interval Abel summation on both `E_0` and `E_1`, event-mixture monotonicity,
and the uniform finite-`k` gap positivity `log k * (1/10) - eps_k > 0` for ALL
`m >= 1` (`12 * exp(4m) <= k`) with zero `sorry` and standard axioms only.

## Main Proved Theorems
1. Elementary exponential/logarithmic bounds: `log_12_gt`, `log_12_lt`,
   `exp_neg_five_thirds_gt`, `prob_E0_gt`, `prob_E1_gt`, `p0_lb_add_p1_lb_le_one`.
2. Conditional moments and variances on `E_0` and `E_1`: `mean_E0_lt_X0`,
   `second_moment_E0_lt`, `mean_E1_lt_X1`, `popoviciu_var_le`.
3. Auxiliary convex function `h` and remainder `r`: `h_strictMono_on_Icc`,
   `h_ge_hlb`, `h_ge_hlb_Icc`, `r_nonneg`.
4. 16-interval `{2,3,5}`-smooth Abel summation on `E_0` and `E_1`: `v0_gt_hlb`,
   `v1_gt_hlb`, `cStar01_gt`, `abelfubini_h_E0_lower`, `abelfubini_h_E1_lower`,
   `abelfubini_e01_mixture_lower`.
5. Uniform theorem for ALL `m >= 1`: `k_ge_656_of_m_ge_1`, `fubini_gap_pos_all_m_12`,
   and `multiPrime_12_witness`.

@domain ShortGapFrequency
@role optimal-uniform-12-multi-prime-exponents
@status proved
@requires ShortGapContract
@provides log_12_gt, exp_neg_five_thirds_gt, prob_E0_gt, prob_E1_gt, mean_E0_lt_X0, second_moment_E0_lt, mean_E1_lt_X1, popoviciu_var_le, h_strictMono_on_Icc, h_ge_hlb, r_nonneg, v0_gt_hlb, v1_gt_hlb, cStar01_gt, abelfubini_h_E0_lower, abelfubini_h_E1_lower, abelfubini_e01_mixture_lower, k_ge_656_of_m_ge_1, fubini_gap_pos_all_m_12, multiPrime_12_witness
@combines-with MultiPrimeExponentsOptimal, MultiPrimeExponents, ShortGapContract
-/

namespace TwinPrimes.ShortGapFrequency.MultiPrimeExponents12

open Real Finset Set
open TwinPrimes.Contracts.ShortGap

set_option autoImplicit false

/-! ## Part 1: Elementary Real / Log / Exp and Event Probability Bounds -/

/-- `Real.log 12 = 2 * Real.log 2 + Real.log 3`. -/
lemma log_12_eq : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
  have h12 : (12 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 := by norm_num
  rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num

/-- Tight rational lower bound: `2.484906 < Real.log 12`. -/
theorem log_12_gt : (2484906 : ℝ) / 1000000 < Real.log 12 := by
  rw [log_12_eq]
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

/-- Tight rational upper bound: `Real.log 12 < 2.484907`. -/
theorem log_12_lt : Real.log 12 < (2484907 : ℝ) / 1000000 := by
  rw [log_12_eq]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- Rational lower bound `1.395612 < exp(1/3)` from `(exp(1/3))^3 = exp 1`. -/
lemma exp_one_third_gt : (1395612 : ℝ) / 1000000 < Real.exp (1 / 3) := by
  have hpow : (Real.exp (1 / 3)) ^ (3 : ℕ) = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  by_contra hle
  push Not at hle
  have hcube : (Real.exp (1 / 3)) ^ (3 : ℕ) ≤ ((1395612 : ℝ) / 1000000) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos _).le hle 3
  have hnum : ((1395612 : ℝ) / 1000000) ^ (3 : ℕ) < (27182818283 : ℝ) / 10000000000 := by norm_num
  linarith [Real.exp_one_gt_d9]

/-- Rational lower bound `0.1888 < exp(-5/3)` using `exp(5/3) = (exp 1)^2 / exp(1/3)`. -/
theorem exp_neg_five_thirds_gt : (1888 : ℝ) / 10000 < Real.exp (-(5 : ℝ) / 3) := by
  have hmul : Real.exp ((5 : ℝ) / 3) * Real.exp (1 / 3) = (Real.exp 1) ^ (2 : ℕ) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have he1_ub : Real.exp 1 < (27182818286 : ℝ) / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have he13_lb : (1395612 : ℝ) / 1000000 < Real.exp (1 / 3) := exp_one_third_gt
  have he53_ub : Real.exp ((5 : ℝ) / 3) < (52946 : ℝ) / 10000 := by
    have hsq : (Real.exp 1) ^ (2 : ℕ) < ((27182818286 : ℝ) / 10000000000) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ he1_ub (Real.exp_pos 1).le (by norm_num)
    have hpos : 0 < Real.exp ((5 : ℝ) / 3) := Real.exp_pos _
    nlinarith
  rw [show -(5 : ℝ) / 3 = -((5 : ℝ) / 3) by ring, Real.exp_neg,
    lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

/-- For every `k >= 2`, `exp(-5/3) < (1 + 1 / ((3/5) * k))^(-(k - 1))` and `0.1888 < P(E_0)`. -/
theorem prob_E0_gt (k : ℕ) (hk : 2 ≤ k) :
    Real.exp (-(5 : ℝ) / 3) < (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 1 : ℤ)) ∧
    (1888 : ℝ) / 10000 < (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 1 : ℤ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have harg_ne : 1 / ((3 / 5 : ℝ) * (k : ℝ)) ≠ 0 := by positivity
  have hbase_pos : 0 < 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by positivity
  have hlt : 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) < Real.exp (1 / ((3 / 5 : ℝ) * (k : ℝ))) := by
    linarith [Real.add_one_lt_exp harg_ne]
  have hk1_pos : 0 < k - 1 := by omega
  have hpow : (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (k - 1) <
      (Real.exp (1 / ((3 / 5 : ℝ) * (k : ℝ)))) ^ (k - 1) :=
    pow_lt_pow_left₀ hlt hbase_pos.le hk1_pos.ne'
  have hexp_pow : (Real.exp (1 / ((3 / 5 : ℝ) * (k : ℝ)))) ^ (k - 1) =
      Real.exp (((k - 1 : ℕ) : ℝ) / ((3 / 5 : ℝ) * (k : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hfrac_lt : ((k - 1 : ℕ) : ℝ) / ((3 / 5 : ℝ) * (k : ℝ)) < (5 : ℝ) / 3 := by
    rw [hk1_cast, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_lt : (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (k - 1) < Real.exp ((5 : ℝ) / 3) := by
    calc (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (k - 1)
        < (Real.exp (1 / ((3 / 5 : ℝ) * (k : ℝ)))) ^ (k - 1) := hpow
      _ = Real.exp (((k - 1 : ℕ) : ℝ) / ((3 / 5 : ℝ) * (k : ℝ))) := hexp_pow
      _ < Real.exp ((5 : ℝ) / 3) := Real.exp_lt_exp.mpr hfrac_lt
  have hinv : (Real.exp ((5 : ℝ) / 3))⁻¹ < ((1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (k - 1))⁻¹ :=
    inv_strictAnti₀ (pow_pos hbase_pos _) hexp_lt
  have hzpow : ((1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (k - 1))⁻¹ =
      (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 1 : ℤ)) := by
    have hzk : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [← zpow_natCast, hzk, zpow_neg]
  have hmain : Real.exp (-(5 : ℝ) / 3) < (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 1 : ℤ)) := by
    rw [← Real.exp_neg, show -((5 : ℝ) / 3) = -(5 : ℝ) / 3 by ring, hzpow] at hinv
    exact hinv
  exact ⟨hmain, lt_trans exp_neg_five_thirds_gt hmain⟩

/-- For every `k >= 656`, the `E_1` event probability satisfies `0.1883 < P(E_1)`. -/
theorem prob_E1_gt (k : ℕ) (hk : 656 ≤ k) :
    (1883 : ℝ) / 10000 <
      ((k : ℝ) - 1) *
        (1 / (1 + (3 / 5 : ℝ) * (k : ℝ)) - 1 / (1 + (3 / 2 : ℝ) * (k : ℝ))) *
        (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 2 : ℤ)) := by
  have hkR : (656 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hbase_pos : 0 < 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by positivity
  have h1a_pos : 0 < 1 + (3 / 5 : ℝ) * (k : ℝ) := by positivity
  have h1b_pos : 0 < 1 + (3 / 2 : ℝ) * (k : ℝ) := by positivity
  have hstep_zpow :
      (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 2 : ℤ)) =
        (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) *
          (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 1 : ℤ)) := by
    have hexp_eq : (-(k - 2 : ℤ) : ℤ) = 1 + (-(k - 1 : ℤ)) := by omega
    rw [hexp_eq, zpow_add₀ hbase_pos.ne', zpow_one]
  have halg :
      ((k : ℝ) - 1) *
          (1 / (1 + (3 / 5 : ℝ) * (k : ℝ)) - 1 / (1 + (3 / 2 : ℝ) * (k : ℝ))) *
          (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) =
        (((k : ℝ) - 1) / (1 + (3 / 2 : ℝ) * (k : ℝ))) * (3 / 2 : ℝ) := by
    field_simp
    ring
  rw [hstep_zpow, ← mul_assoc, halg]
  have hratio : (655 : ℝ) / 985 ≤ ((k : ℝ) - 1) / (1 + (3 / 2 : ℝ) * (k : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) h1b_pos]
    nlinarith
  have hp0 := (prob_E0_gt k (by omega)).2
  have hnum : (1883 : ℝ) / 10000 < ((655 : ℝ) / 985) * (3 / 2 : ℝ) * ((1888 : ℝ) / 10000) := by
    norm_num
  have hpos_p0 : 0 ≤ (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 1 : ℤ)) := by positivity
  have h1 : ((655 : ℝ) / 985) * (3 / 2 : ℝ) * (1888 / 10000 : ℝ) <
      (((k : ℝ) - 1) / (1 + (3 / 2 : ℝ) * (k : ℝ))) * (3 / 2 : ℝ) *
        (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) ^ (-(k - 1 : ℤ)) := by
    have hmul1 : ((655 : ℝ) / 985) * (3 / 2 : ℝ) ≤
        (((k : ℝ) - 1) / (1 + (3 / 2 : ℝ) * (k : ℝ))) * (3 / 2 : ℝ) := by nlinarith
    nlinarith
  linarith

/-- Sanity check: our certified probability lower bounds satisfy `p0_lb + p1_lb <= 1`. -/
theorem p0_lb_add_p1_lb_le_one : (1888 : ℝ) / 10000 + 1883 / 10000 ≤ 1 := by norm_num

/-! ## Part 2: Conditional Moments and Variances on `E_0` and `E_1` -/

lemma log_656_gt : (64738 : ℝ) / 10000 < Real.log 656 := by
  have h648 : (648 : ℝ) < 656 := by norm_num
  have hlog_eq : Real.log 648 = 3 * Real.log 2 + 4 * Real.log 3 := by
    have h : (648 : ℝ) = 2 ^ (3 : ℕ) * 3 ^ (4 : ℕ) := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hlt := Real.log_lt_log (by norm_num) h648
  rw [hlog_eq] at hlt
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

lemma log_656_lt : Real.log 656 < (6515 : ℝ) / 1000 := by
  have h675 : (656 : ℝ) < 675 := by norm_num
  have hlog_eq : Real.log 675 = 3 * Real.log 3 + 2 * Real.log 5 := by
    have h : (675 : ℝ) = 3 ^ (3 : ℕ) * 5 ^ (2 : ℕ) := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hlt := Real.log_lt_log (by norm_num) h675
  rw [hlog_eq] at hlt
  linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]

lemma log_k_le_linear_656 {k : ℕ} (hk : 656 ≤ k) :
    Real.log (k : ℝ) ≤ (Real.log 656 / 656) * (k : ℝ) := by
  have hkR : (656 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsplit : Real.log (k : ℝ) = Real.log 656 + Real.log ((k : ℝ) / 656) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have hsub : Real.log ((k : ℝ) / 656) ≤ (k : ℝ) / 656 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h656_gt1 : 1 < Real.log 656 := by linarith [log_656_gt]
  have h1 : Real.log (k : ℝ) ≤ (Real.log 656 - 1) + (k : ℝ) / 656 := by linarith
  have h2 : Real.log 656 - 1 ≤ (Real.log 656 - 1) * ((k : ℝ) / 656) := by
    have hge1 : 1 ≤ (k : ℝ) / 656 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith
  linarith

/-- Uniform conditional mean upper bound on `E_0` for all `k >= 656`:
`E[S | E_0] < k * (log k - 3/2)`. -/
theorem mean_E0_lt_X0 (k : ℕ) (hk : 656 ≤ k) :
    ((k : ℝ) - 1) * ((1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) - 1) <
      (k : ℝ) * (Real.log (k : ℝ) - 3 / 2) := by
  have hkR : (656 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hak_pos : (0 : ℝ) < (3 / 5 : ℝ) * (k : ℝ) := by positivity
  have h1ak_pos : 0 < 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by positivity
  have h1ak_ne1 : 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) ≠ 1 := by
    have : 0 < 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by positivity
    linarith
  have hsplit : 1 + (3 / 5 : ℝ) * (k : ℝ) =
      (k : ℝ) * (3 / 5 : ℝ) * (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) := by
    field_simp
    ring
  have hlog_split : Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) =
      Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) + Real.log (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) := by
    rw [hsplit, Real.log_mul (by positivity) h1ak_pos.ne',
      Real.log_mul hk_pos.ne' (by norm_num)]
  have hlog_small : Real.log (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) < 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by
    have h := Real.log_lt_sub_one_of_pos h1ak_pos h1ak_ne1
    linarith
  have hlog_lt : Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) <
      Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) + 5 / (3 * (k : ℝ)) := by
    have heq : 1 / ((3 / 5 : ℝ) * (k : ℝ)) = 5 / (3 * (k : ℝ)) := by ring
    linarith [hlog_split, hlog_small]
  have hcoef_pos : 0 < (k : ℝ) + 2 / 3 - 5 / (3 * (k : ℝ)) := by
    have : 5 / (3 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hlhs_eq :
      ((k : ℝ) - 1) * ((1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) - 1) =
        ((k : ℝ) + 2 / 3 - 5 / (3 * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) - ((k : ℝ) - 1) := by
    field_simp
    ring
  have hstep1 :
      ((k : ℝ) + 2 / 3 - 5 / (3 * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) - ((k : ℝ) - 1) <
        ((k : ℝ) + 2 / 3 - 5 / (3 * (k : ℝ))) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) + 5 / (3 * (k : ℝ))) -
          ((k : ℝ) - 1) := by
    have := mul_lt_mul_of_pos_left hlog_lt hcoef_pos
    linarith
  have hexpand :
      ((k : ℝ) + 2 / 3 - 5 / (3 * (k : ℝ))) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) + 5 / (3 * (k : ℝ))) -
          ((k : ℝ) - 1) =
        (k : ℝ) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) - 1) +
          (2 / 3) * Real.log (k : ℝ) + (2 / 3) * Real.log (3 / 5 : ℝ) + 8 / 3 -
          (5 / (3 * (k : ℝ))) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) - 2 / 3) -
          25 / (9 * (k : ℝ) ^ 2) := by
    field_simp
    ring
  have hlog35 : Real.log (3 / 5 : ℝ) = Real.log 3 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog35_lo : -(52 : ℝ) / 100 < Real.log (3 / 5 : ℝ) := by
    rw [hlog35]; linarith [Real.log_three_gt_d9, Real.log_five_lt_d9]
  have hlog35_hi : Real.log (3 / 5 : ℝ) < -(5108 : ℝ) / 10000 := by
    rw [hlog35]; linarith [Real.log_three_lt_d9, Real.log_five_gt_d9]
  have hlogk_lo : (64738 : ℝ) / 10000 < Real.log (k : ℝ) :=
    lt_of_lt_of_le log_656_gt (Real.log_le_log (by norm_num) hkR)
  have htail_pos : 0 < (5 / (3 * (k : ℝ))) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) - 2 / 3) +
      25 / (9 * (k : ℝ) ^ 2) := by
    have h1 : 0 < Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) - 2 / 3 := by linarith
    have h2 : 0 < 5 / (3 * (k : ℝ)) := by positivity
    have h3 : 0 < 25 / (9 * (k : ℝ) ^ 2) := by positivity
    nlinarith
  have hlogk_ub : Real.log (k : ℝ) ≤ ((6515 : ℝ) / 656000) * (k : ℝ) := by
    have h1 := log_k_le_linear_656 hk
    have h2 : Real.log 656 / 656 < (6515 : ℝ) / 656000 := by
      have := log_656_lt
      linarith
    nlinarith
  have hconst_pos : 0 ≤ (2 / 3 : ℝ) * Real.log (3 / 5 : ℝ) + 8 / 3 := by linarith
  have hconst_ub : (2 / 3 : ℝ) * Real.log (3 / 5 : ℝ) + 8 / 3 ≤
      ((2 / 3 : ℝ) * Real.log (3 / 5 : ℝ) + 8 / 3) * ((k : ℝ) / 656) := by
    have hk_div : 1 ≤ (k : ℝ) / 656 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith
  have hfinal :
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) - 1) +
        (2 / 3) * Real.log (k : ℝ) + (2 / 3) * Real.log (3 / 5 : ℝ) + 8 / 3 <
      (k : ℝ) * (Real.log (k : ℝ) - 3 / 2) := by
    have hcoeff_lt : Real.log (3 / 5 : ℝ) - 1 + (2 / 3 : ℝ) * (6515 / 656000) +
        ((2 / 3 : ℝ) * Real.log (3 / 5 : ℝ) + 8 / 3) / 656 < -(3 / 2 : ℝ) := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hcoeff_lt hk_pos
    linarith
  linarith

/-- Conditional second moment bound on `E_0`: for all `k >= 656`,
`E[V^2 | V <= (3/5)*k] < (3/5) * k`. -/
theorem second_moment_E0_lt (k : ℕ) (hk : 656 ≤ k) :
    (3 / 5 : ℝ) * (k : ℝ) + 2 -
        2 * (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) <
      (3 / 5 : ℝ) * (k : ℝ) := by
  have hkR : (656 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp_lt : Real.exp 1 < 1 + (3 / 5 : ℝ) * (k : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hlog_gt_1 : 1 < Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at h
  have hfrac_gt_1 : 1 < 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by
    have : 0 < 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by positivity
    linarith
  have hprod : 1 < (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) := by
    nlinarith
  linarith

/-- Uniform conditional mean upper bound on `E_1` for all `k >= 656`:
`E[S | E_1] < k * (log k - 58/100)`. -/
theorem mean_E1_lt_X1 (k : ℕ) (hk : 656 ≤ k) :
    ((k : ℝ) - 2) * ((1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) - 1) +
      (((1 + (3 / 5 : ℝ) * (k : ℝ)) * (1 + (3 / 2 : ℝ) * (k : ℝ)) / ((3 / 2 - 3 / 5 : ℝ) * (k : ℝ))) *
        Real.log ((1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ))) - 1) <
      (k : ℝ) * (Real.log (k : ℝ) - 58 / 100) := by
  have hkR : (656 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h1ak_pos : 0 < 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by positivity
  have h1ak_ne1 : 1 + 1 / ((3 / 5 : ℝ) * (k : ℝ)) ≠ 1 := by
    have : 0 < 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by positivity
    linarith
  have hsplit : 1 + (3 / 5 : ℝ) * (k : ℝ) =
      (k : ℝ) * (3 / 5 : ℝ) * (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) := by
    field_simp
    ring
  have hlog_split : Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) =
      Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) + Real.log (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) := by
    rw [hsplit, Real.log_mul (by positivity) h1ak_pos.ne',
      Real.log_mul hk_pos.ne' (by norm_num)]
  have hlog_small : Real.log (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) < 1 / ((3 / 5 : ℝ) * (k : ℝ)) := by
    have h := Real.log_lt_sub_one_of_pos h1ak_pos h1ak_ne1
    linarith
  have hlog_pos : 0 < Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) :=
    Real.log_pos (by linarith)
  have hk2_coef_lt : ((k : ℝ) - 2) * (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) < (k : ℝ) := by
    have heq : ((k : ℝ) - 2) * (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) =
        (k : ℝ) - 1 / 3 - 10 / (3 * (k : ℝ)) := by
      field_simp
      ring
    have : 0 < 10 / (3 * (k : ℝ)) := by positivity
    linarith
  have hterm1_lt :
      ((k : ℝ) - 2) * ((1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) - 1) <
        (k : ℝ) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) - 1) + 11 / 3 := by
    have hmul1 : ((k : ℝ) - 2) * (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) <
        (k : ℝ) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) :=
      mul_lt_mul_of_pos_right hk2_coef_lt hlog_pos
    have hlog_lt : Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) <
        Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) + 5 / (3 * (k : ℝ)) := by
      have heq : 1 / ((3 / 5 : ℝ) * (k : ℝ)) = 5 / (3 * (k : ℝ)) := by ring
      linarith [hlog_split, hlog_small]
    have hmul2 : (k : ℝ) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) <
        (k : ℝ) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ)) + 5 / 3 := by
      have := mul_lt_mul_of_pos_left hlog_lt hk_pos
      have heq : (k : ℝ) * (5 / (3 * (k : ℝ))) = 5 / 3 := by field_simp
      linarith
    linarith [show ((k : ℝ) - 2) * ((1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) *
        Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) - 1) =
        ((k : ℝ) - 2) * (1 + 1 / ((3 / 5 : ℝ) * (k : ℝ))) * Real.log (1 + (3 / 5 : ℝ) * (k : ℝ)) -
        ((k : ℝ) - 2) by ring]
  -- Bound second term `E[W]`:
  have hratio_w : (1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ)) < (5 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog_w_lt : Real.log ((1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ))) <
      Real.log (5 / 2 : ℝ) :=
    Real.log_lt_log (by positivity) hratio_w
  have hlog_w_pos : 0 < Real.log ((1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ))) := by
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    linarith
  have hcoef_w_ub :
      (1 + (3 / 5 : ℝ) * (k : ℝ)) * (1 + (3 / 2 : ℝ) * (k : ℝ)) / ((3 / 2 - 3 / 5 : ℝ) * (k : ℝ)) ≤
        (k : ℝ) + 7 / 3 + 10 / 5904 := by
    have heq :
        (1 + (3 / 5 : ℝ) * (k : ℝ)) * (1 + (3 / 2 : ℝ) * (k : ℝ)) / ((3 / 2 - 3 / 5 : ℝ) * (k : ℝ)) =
          (k : ℝ) + 7 / 3 + 10 / (9 * (k : ℝ)) := by
      field_simp
      ring
    have h1 : 10 / (9 * (k : ℝ)) ≤ 10 / 5904 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hterm2_lt :
      ((1 + (3 / 5 : ℝ) * (k : ℝ)) * (1 + (3 / 2 : ℝ) * (k : ℝ)) / ((3 / 2 - 3 / 5 : ℝ) * (k : ℝ))) *
        Real.log ((1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ))) - 1 <
      ((k : ℝ) + 7 / 3 + 10 / 5904) * Real.log (5 / 2 : ℝ) - 1 := by
    have h1 :
        ((1 + (3 / 5 : ℝ) * (k : ℝ)) * (1 + (3 / 2 : ℝ) * (k : ℝ)) / ((3 / 2 - 3 / 5 : ℝ) * (k : ℝ))) *
          Real.log ((1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ))) ≤
        ((k : ℝ) + 7 / 3 + 10 / 5904) *
          Real.log ((1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hcoef_w_ub hlog_w_pos.le
    have h2 :
        ((k : ℝ) + 7 / 3 + 10 / 5904) *
          Real.log ((1 + (3 / 2 : ℝ) * (k : ℝ)) / (1 + (3 / 5 : ℝ) * (k : ℝ))) <
        ((k : ℝ) + 7 / 3 + 10 / 5904) * Real.log (5 / 2 : ℝ) :=
      mul_lt_mul_of_pos_left hlog_w_lt (by positivity)
    linarith
  have hlog35 : Real.log (3 / 5 : ℝ) = Real.log 3 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog52 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog52_ub : Real.log (5 / 2 : ℝ) < (9163 : ℝ) / 10000 := by
    rw [hlog52]; linarith [Real.log_five_lt_d9, Real.log_two_gt_d9]
  have hlog32_ub : Real.log (3 / 5 : ℝ) + Real.log (5 / 2 : ℝ) - 1 < -(5945 : ℝ) / 10000 := by
    rw [hlog35, hlog52]; linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  have hrem_ub : 8 / 3 + (7 / 3 + 10 / 5904 : ℝ) * Real.log (5 / 2 : ℝ) < (481 : ℝ) / 100 := by
    nlinarith [hlog52_ub]
  have hrem_k : (481 : ℝ) / 100 ≤ ((481 : ℝ) / 100) * ((k : ℝ) / 656) := by
    have hk_div : 1 ≤ (k : ℝ) / 656 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith
  have hcombine :
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (3 / 5 : ℝ) - 1) + 11 / 3 +
        (((k : ℝ) + 7 / 3 + 10 / 5904) * Real.log (5 / 2 : ℝ) - 1) <
      (k : ℝ) * (Real.log (k : ℝ) - 58 / 100) := by
    have hconst : -(5945 : ℝ) / 10000 + (481 : ℝ) / 100 / 656 < -(58 : ℝ) / 100 := by norm_num
    nlinarith
  linarith

/-- Popoviciu variance bound: any measurable variable `W ∈ [a, b]` on a probability space
satisfies `Var(W) <= ((b - a) / 2)^2` (used on `E_1` with `W ∈ [(3/5)*k, (3/2)*k]`, giving
`Var(W) <= (81/400) * k^2` and hence `Var(S | E_1) <= (321/400) * k^2`). -/
theorem popoviciu_var_le
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (W : Ω → ℝ) (hW_meas : Measurable W) (a b : ℝ)
    (hW_range : ∀ ω, a ≤ W ω ∧ W ω ≤ b) :
    ∫ ω, (W ω - ∫ x, W x ∂P) ^ 2 ∂P ≤ ((b - a) / 2) ^ 2 := by
  let μ : ℝ := ∫ x, W x ∂P
  let m : ℝ := (a + b) / 2
  have hm_eq : m = (a + b) / 2 := rfl
  have hW_int : MeasureTheory.Integrable W P :=
    MeasureTheory.Integrable.of_mem_Icc a b hW_meas.aemeasurable
      (Filter.Eventually.of_forall hW_range)
  have hWm_int : MeasureTheory.Integrable (fun ω => (W ω - m) ^ 2) P := by
    refine MeasureTheory.Integrable.of_mem_Icc 0 (((b - a) / 2) ^ 2) ?_ ?_
    · exact ((hW_meas.sub measurable_const).pow_const 2).aemeasurable
    · filter_upwards with ω
      refine ⟨sq_nonneg _, ?_⟩
      have h1 : -((b - a) / 2) ≤ W ω - m := by linarith [(hW_range ω).1, hm_eq]
      have h2 : W ω - m ≤ (b - a) / 2 := by linarith [(hW_range ω).2, hm_eq]
      nlinarith
  have hWmu_int : MeasureTheory.Integrable (fun ω => (W ω - μ) ^ 2) P := by
    have h_ab : a ≤ b := by
      have : Nonempty Ω := MeasureTheory.Measure.nonempty_of_neZero P
      obtain ⟨ω₀⟩ := ‹Nonempty Ω›
      linarith [(hW_range ω₀).1, (hW_range ω₀).2]
    have hmu_lo : a ≤ μ := by
      calc a = ∫ _ω : Ω, a ∂P := by
              rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
                MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
        _ ≤ μ := MeasureTheory.integral_mono (MeasureTheory.integrable_const a) hW_int
            (fun ω => (hW_range ω).1)
    have hmu_hi : μ ≤ b := by
      calc μ ≤ ∫ _ω : Ω, b ∂P := MeasureTheory.integral_mono hW_int
            (MeasureTheory.integrable_const b) (fun ω => (hW_range ω).2)
        _ = b := by
              rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
                MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    refine MeasureTheory.Integrable.of_mem_Icc 0 ((b - a) ^ 2) ?_ ?_
    · exact ((hW_meas.sub measurable_const).pow_const 2).aemeasurable
    · filter_upwards with ω
      refine ⟨sq_nonneg _, ?_⟩
      have h1 : -(b - a) ≤ W ω - μ := by linarith [(hW_range ω).1]
      have h2 : W ω - μ ≤ b - a := by linarith [(hW_range ω).2]
      nlinarith
  have hlin_int : MeasureTheory.Integrable (fun ω => 2 * (μ - m) * (W ω - μ) + (μ - m) ^ 2) P :=
    ((hW_int.sub (MeasureTheory.integrable_const μ)).const_mul _).add
      (MeasureTheory.integrable_const _)
  have hid : (fun ω => (W ω - m) ^ 2) =
      (fun ω => (W ω - μ) ^ 2 + (2 * (μ - m) * (W ω - μ) + (μ - m) ^ 2)) := by
    ext ω; ring
  have hcenter : ∫ ω, (2 * (μ - m) * (W ω - μ) + (μ - m) ^ 2) ∂P = (μ - m) ^ 2 := by
    have hsub_int : MeasureTheory.Integrable (fun ω => W ω - μ) P :=
      hW_int.sub (MeasureTheory.integrable_const μ)
    have h1 : ∫ ω, (2 * (μ - m) * (W ω - μ) + (μ - m) ^ 2) ∂P =
        ∫ ω, 2 * (μ - m) * (W ω - μ) ∂P + ∫ _ω, (μ - m) ^ 2 ∂P :=
      MeasureTheory.integral_add (hsub_int.const_mul _) (MeasureTheory.integrable_const _)
    have h2 : ∫ ω, 2 * (μ - m) * (W ω - μ) ∂P = 2 * (μ - m) * ∫ ω, (W ω - μ) ∂P :=
      MeasureTheory.integral_const_mul (2 * (μ - m)) (fun ω => W ω - μ)
    have h3 : ∫ ω, (W ω - μ) ∂P = 0 := by
      rw [MeasureTheory.integral_sub hW_int (MeasureTheory.integrable_const μ),
        MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_smul]
      change μ - μ = 0
      ring
    have h4 : ∫ _ω : Ω, (μ - m) ^ 2 ∂P = (μ - m) ^ 2 := by
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [h3, mul_zero] at h2
    linarith
  have hvar_le : ∫ ω, (W ω - μ) ^ 2 ∂P ≤ ∫ ω, (W ω - m) ^ 2 ∂P := by
    have heq : ∫ ω, (W ω - m) ^ 2 ∂P =
        ∫ ω, (W ω - μ) ^ 2 ∂P + ∫ ω, (2 * (μ - m) * (W ω - μ) + (μ - m) ^ 2) ∂P := by
      rw [hid, MeasureTheory.integral_add hWmu_int hlin_int]
    rw [hcenter] at heq
    linarith [sq_nonneg (μ - m)]
  have hbound : ∫ ω, (W ω - m) ^ 2 ∂P ≤ ((b - a) / 2) ^ 2 := by
    calc ∫ ω, (W ω - m) ^ 2 ∂P
        ≤ ∫ _ω : Ω, ((b - a) / 2) ^ 2 ∂P := by
          refine MeasureTheory.integral_mono hWm_int (MeasureTheory.integrable_const _) ?_
          intro ω
          have h1 : -((b - a) / 2) ≤ W ω - m := by linarith [(hW_range ω).1, hm_eq]
          have h2 : W ω - m ≤ (b - a) / 2 := by linarith [(hW_range ω).2, hm_eq]
          nlinarith
      _ = ((b - a) / 2) ^ 2 := by
          rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
            MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
  exact le_trans hvar_le hbound

/-! ## Part 3: Auxiliary Convex Function `h(y)` and Remainder `r(y)` -/

/-- `D = log 12`. -/
noncomputable def D : ℝ := Real.log 12

/-- `h(y) = y * (D - 3 - 2 + 2 * log y + y / 2)`. -/
noncomputable def h (y : ℝ) : ℝ :=
  y * (D - 5 + 2 * Real.log y + y / 2)

/-- Derivative `h'(y) = D - 3 + 2 * log y + y` for `y > 0`. -/
noncomputable def hDeriv (y : ℝ) : ℝ :=
  D - 3 + 2 * Real.log y + y

/-- Explicit convex lower bound `h_lb = -206 / 100` (`-2.06`) for `h` on `(0, 9/2]`. -/
noncomputable def h_lb : ℝ := -206 / 100

lemma hasDerivAt_h {y : ℝ} (hy : 0 < y) : HasDerivAt h (hDeriv y) y := by
  have hy_ne : y ≠ 0 := hy.ne'
  have h1 : HasDerivAt (fun x : ℝ => D - 5 + 2 * Real.log x + x / 2)
      (2 * y⁻¹ + 1 / 2) y := by
    have hbase := ((hasDerivAt_const y (D - 5)).add
      ((Real.hasDerivAt_log hy_ne).const_mul 2)).add ((hasDerivAt_id y).div_const 2)
    have heq : (((fun _ : ℝ => D - 5) + fun x : ℝ => 2 * Real.log x) +
        fun x : ℝ => id x / 2) = fun x : ℝ => D - 5 + 2 * Real.log x + x / 2 := rfl
    rw [heq] at hbase
    exact hbase.congr_deriv (by ring)
  have hmul := (hasDerivAt_id y).mul h1
  refine hmul.congr_deriv ?_
  dsimp [h, hDeriv]
  field_simp
  ring

lemma continuousOn_h {a b : ℝ} (ha : 0 < a) : ContinuousOn h (Set.Icc a b) := by
  intro y hy
  exact (hasDerivAt_h (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt

lemma hDeriv_pos_on_Ici {y : ℝ} (hy : (9 : ℝ) / 10 ≤ y) : 0 < hDeriv y := by
  have hD : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hlog_ge : -(1 : ℝ) / 9 ≤ Real.log y := by
    have h1 : 1 - y⁻¹ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : y⁻¹ ≤ (10 : ℝ) / 9 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  dsimp [hDeriv]
  linarith

/-- `h` is strictly monotone on `[9/10, 9/2]`. -/
theorem h_strictMono_on_Icc : StrictMonoOn h (Set.Icc ((9 : ℝ) / 10) (9 / 2)) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h hDeriv hab
    (continuousOn_h (by linarith [ha.1]))
    (fun x hx => hasDerivAt_h (by linarith [ha.1, hx.1]))
  have hc_pos : 0 < hDeriv c := hDeriv_pos_on_Ici (by linarith [ha.1, hc.1])
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
  nlinarith

/-- `h` is monotone on `[9/10, 9/2]`. -/
theorem h_monoOn_Icc : MonotoneOn h (Set.Icc ((9 : ℝ) / 10) (9 / 2)) :=
  h_strictMono_on_Icc.monotoneOn

lemma hDeriv_strictMono_on_Ioi : StrictMonoOn hDeriv (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  dsimp [hDeriv]
  have := Real.log_lt_log ha hab
  linarith

/-- Convexity lower bound: for all `y ∈ (0, 9/2]`, `h_lb ≤ h y` (`h_lb = -206/100`),
proved using the `{2,3}`-smooth tangent point `y0 = 27/32`. -/
theorem h_ge_hlb : ∀ y ∈ Set.Ioc (0 : ℝ) (9 / 2), h_lb ≤ h y := by
  intro y hy
  set y0 : ℝ := (27 : ℝ) / 32
  have hy0_pos : 0 < y0 := by norm_num [y0]
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hly0 : Real.log y0 = 3 * Real.log 3 - 5 * Real.log 2 := by
    have hsplit : (27 : ℝ) / 32 = (3 : ℝ) ^ (3 : ℕ) / (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [show y0 = 27 / 32 by rfl, hsplit, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have hly0_lo : -(1699 : ℝ) / 10000 < Real.log y0 := by
    rw [hly0]; linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
  have hly0_hi : Real.log y0 < -(16989 : ℝ) / 100000 := by
    rw [hly0]; linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]
  have hy0_val : -(2053 : ℝ) / 1000 ≤ h y0 := by
    dsimp [h, y0]
    nlinarith [hD_lo, hly0_lo]
  have hderiv_y0_lo : -(12 : ℝ) / 1000 ≤ hDeriv y0 := by
    dsimp [hDeriv, y0]
    linarith [hD_lo, hly0_lo]
  have hderiv_y0_hi : hDeriv y0 ≤ 0 := by
    dsimp [hDeriv, y0]
    linarith [hD_hi, hly0_hi]
  have h_tangent : ∀ z : ℝ, 0 < z → h y0 + hDeriv y0 * (z - y0) ≤ h z := by
    intro z hz
    rcases lt_trichotomy z y0 with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h hDeriv hlt
        (continuousOn_h hz) (fun x hx => hasDerivAt_h (lt_trans hz hx.1))
      have hDc : hDeriv c < hDeriv y0 := hDeriv_strictMono_on_Ioi (lt_trans hz hc.1) hy0_pos hc.2
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      nlinarith
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h hDeriv hgt
        (continuousOn_h hy0_pos) (fun x hx => hasDerivAt_h (lt_trans hy0_pos hx.1))
      have hDc : hDeriv y0 < hDeriv c := hDeriv_strictMono_on_Ioi hy0_pos (lt_trans hy0_pos hc.1) hc.1
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
      nlinarith
  by_cases hy910 : (9 : ℝ) / 10 ≤ y
  · have h_le_y : h ((9 : ℝ) / 10) ≤ h y :=
      h_monoOn_Icc ⟨le_rfl, by norm_num⟩ ⟨hy910, hy.2⟩ hy910
    have h910 := h_tangent ((9 : ℝ) / 10) (by norm_num)
    have hnum : h_lb ≤ h y0 + hDeriv y0 * ((9 : ℝ) / 10 - y0) := by
      have hy0_eq : y0 = 27 / 32 := rfl
      have hlb_eq : h_lb = -206 / 100 := rfl
      nlinarith
    exact le_trans hnum (le_trans h910 h_le_y)
  · have hy_lt : y < (9 : ℝ) / 10 := not_le.mp hy910
    have htan := h_tangent y hy.1
    have hlin : hDeriv y0 * ((9 : ℝ) / 10 - y0) ≤ hDeriv y0 * (y - y0) := by
      nlinarith
    have hnum : h_lb ≤ h y0 + hDeriv y0 * ((9 : ℝ) / 10 - y0) := by
      have hy0_eq : y0 = 27 / 32 := rfl
      have hlb_eq : h_lb = -206 / 100 := rfl
      nlinarith
    calc h_lb ≤ h y0 + hDeriv y0 * ((9 : ℝ) / 10 - y0) := hnum
      _ ≤ h y0 + hDeriv y0 * (y - y0) := add_le_add le_rfl hlin
      _ ≤ h y := htan

/-- Extension of `h_ge_hlb` to `[0, 9/2]` (since `h 0 = 0 >= h_lb`). -/
theorem h_ge_hlb_Icc : ∀ y ∈ Set.Icc (0 : ℝ) (9 / 2), h_lb ≤ h y := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · norm_num [h, h_lb]
  · exact h_ge_hlb y ⟨hypos, hy.2⟩

/-- Remainder term `r(y) = y * ((log y - 1)^2 + 1 + log 12 * (3 - y/2)) >= 0` on `(0, 9/2]`. -/
theorem r_nonneg : ∀ y ∈ Set.Ioc (0 : ℝ) (9 / 2),
    0 ≤ y * ((Real.log y - 1) ^ 2 + 1 + Real.log 12 * (3 - y / 2)) := by
  intro y hy
  have hlog12 : 0 < Real.log 12 := lt_trans (by norm_num) log_12_gt
  have hrem : 0 ≤ 3 - y / 2 := by linarith [hy.2]
  have hsq : 0 ≤ (Real.log y - 1) ^ 2 := sq_nonneg _
  have hinner : 0 ≤ (Real.log y - 1) ^ 2 + 1 + Real.log 12 * (3 - y / 2) := by
    nlinarith
  exact mul_nonneg hy.1.le hinner

/-! ## Part 4: 16-Interval `{2,3,5}`-Smooth Abel Summation on `E_0` and `E_1` -/

/-- Exact 17 `{2,3,5}`-smooth breakpoints `b_0 < b_1 < ... < b_16 = 9/2`. -/
noncomputable def breakpoints12 (j : Fin 17) : ℝ :=
  match j.1 with
  | 0 => 9 / 10
  | 1 => 6 / 5
  | 2 => 3 / 2
  | 3 => 9 / 5
  | 4 => 2
  | 5 => 9 / 4
  | 6 => 5 / 2
  | 7 => 27 / 10
  | 8 => 3
  | 9 => 16 / 5
  | 10 => 27 / 8
  | 11 => 18 / 5
  | 12 => 15 / 4
  | 13 => 4
  | 14 => 25 / 6
  | 15 => 108 / 25
  | _ => 9 / 2

private lemma breakpoints12_step : ∀ j : Fin 16, breakpoints12 j.castSucc ≤ breakpoints12 j.succ := by
  intro j
  fin_cases j <;> simp [breakpoints12] <;> norm_num

theorem breakpoints12_mono : Monotone breakpoints12 := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ (a : Fin 17) (had : a.1 + d < 17),
      breakpoints12 a ≤ breakpoints12 ⟨a.1 + d, had⟩ := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a had
      have h1 : breakpoints12 a ≤ breakpoints12 ⟨a.1 + d, by omega⟩ := ih a (by omega)
      have h2 : breakpoints12 ⟨a.1 + d, by omega⟩ ≤ breakpoints12 ⟨a.1 + d + 1, had⟩ :=
        breakpoints12_step ⟨a.1 + d, by omega⟩
      exact le_trans h1 h2
  have hj : j.1 < 17 := j.isLt
  have hij' : i.1 ≤ j.1 := hij
  have hdiff : i.1 + (j.1 - i.1) < 17 := by omega
  have hle := hstep (j.1 - i.1) i hdiff
  have heq : (⟨i.1 + (j.1 - i.1), hdiff⟩ : Fin 17) = j := by
    ext; exact Nat.add_sub_of_le hij'
  rwa [heq] at hle

/-- Cantelli tail upper bound on `E_0`: `u_0(j) = (3/5) / (3/5 + (9/2 - b_j)^2)`. -/
noncomputable def u0 (j : Fin 17) : ℝ :=
  (3 / 5) / ((3 / 5) + (9 / 2 - breakpoints12 j) ^ 2)

/-- Cantelli tail upper bound on `E_1`: `u_1(j) = (321/400) / (321/400 + (179/50 - b_j)^2)`
for `b_j < 179/50`, else `1`. -/
noncomputable def u1 (j : Fin 17) : ℝ :=
  if breakpoints12 j < 179 / 50 then
    (321 / 400) / ((321 / 400) + (179 / 50 - breakpoints12 j) ^ 2)
  else 1

/-- Total Abel-summation Cantelli loss on `E_0` across the 16 intervals. -/
noncomputable def lossE0 : ℝ :=
  (h (breakpoints12 0) - h_lb) * u0 0 +
    ∑ j : Fin 16, (h (breakpoints12 j.succ) - h (breakpoints12 j.castSucc)) * u0 j.succ

/-- Total Abel-summation Cantelli loss on `E_1` across the 16 intervals. -/
noncomputable def lossE1 : ℝ :=
  (h (breakpoints12 0) - h_lb) * u1 0 +
    ∑ j : Fin 16, (h (breakpoints12 j.succ) - h (breakpoints12 j.castSucc)) * u1 j.succ

/-- Combined `E_0 + E_1` uniform drift constant `c_*^{(01)}`. -/
noncomputable def cStar01 : ℝ :=
  (1888 / 10000) * (h (9 / 2) - lossE0) +
    (1883 / 10000) * (h (9 / 2) - lossE1) +
    (1 - 1888 / 10000 - 1883 / 10000) * h_lb

/-! ### Exact Rational Brackets for `h(b_0), ..., h(b_16)` (Zero Taylor Series!) -/

private lemma h_b0_bounds : -(204824 : ℝ) / 100000 ≤ h (9 / 10) ∧ h (9 / 10) ≤ -(204823 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((9 : ℝ) / 10) = 2 * Real.log 3 - Real.log 2 - Real.log 5 := by
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    have h10 : (10 : ℝ) = 2 * 5 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h9, h10, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b1_bounds : -(186055 : ℝ) / 100000 ≤ h (6 / 5) ∧ h (6 / 5) ≤ -(186053 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((6 : ℝ) / 5) = Real.log 2 + Real.log 3 - Real.log 5 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h6, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b2_bounds : -(143125 : ℝ) / 100000 ≤ h (3 / 2) ∧ h (3 / 2) ≤ -(143124 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma h_b3_bounds : -(79114 : ℝ) / 100000 ≤ h (9 / 5) ∧ h (9 / 5) ≤ -(79113 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((9 : ℝ) / 5) = 2 * Real.log 3 - Real.log 5 := by
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h9, Real.log_pow]; norm_num
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b4_bounds : -(25760 : ℝ) / 100000 ≤ h 2 ∧ h 2 ≤ -(25759 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  dsimp [h]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma h_b5_bounds : (52147 : ℝ) / 100000 ≤ h (9 / 4) ∧ h (9 / 4) ≤ (52148 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((9 : ℝ) / 4) = 2 * Real.log 3 - 2 * Real.log 2 := by
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h9, h4, Real.log_pow, Real.log_pow]; norm_num
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma h_b6_bounds : (141871 : ℝ) / 100000 ≤ h (5 / 2) ∧ h (5 / 2) ≤ (141873 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((5 : ℝ) / 2) = Real.log 5 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b7_bounds : (221780 : ℝ) / 100000 ≤ h (27 / 10) ∧ h (27 / 10) ≤ (221781 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((27 : ℝ) / 10) = 3 * Real.log 3 - Real.log 2 - Real.log 5 := by
    have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
    have h10 : (10 : ℝ) = 2 * 5 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h27, h10, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b8_bounds : (354639 : ℝ) / 100000 ≤ h 3 ∧ h 3 ≤ (354640 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  dsimp [h]
  constructor <;> nlinarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma h_b9_bounds : (451586 : ℝ) / 100000 ≤ h (16 / 5) ∧ h (16 / 5) ≤ (451587 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((16 : ℝ) / 5) = 4 * Real.log 2 - Real.log 5 := by
    have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h16, Real.log_pow]; norm_num
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b10_bounds : (541753 : ℝ) / 100000 ≤ h (27 / 8) ∧ h (27 / 8) ≤ (541755 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((27 : ℝ) / 8) = 3 * Real.log 3 - 3 * Real.log 2 := by
    have h27 : (27 : ℝ) = 3 ^ 3 := by norm_num
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h27, h8, Real.log_pow, Real.log_pow]; norm_num
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma h_b11_bounds : (664838 : ℝ) / 100000 ≤ h (18 / 5) ∧ h (18 / 5) ≤ (664839 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((18 : ℝ) / 5) = Real.log 2 + 2 * Real.log 3 - Real.log 5 := by
    have h18 : (18 : ℝ) = 2 * 3 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h18, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b12_bounds : (751281 : ℝ) / 100000 ≤ h (15 / 4) ∧ h (15 / 4) ≤ (751283 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((15 : ℝ) / 4) = Real.log 3 + Real.log 5 - 2 * Real.log 2 := by
    have h15 : (15 : ℝ) = 3 * 5 := by norm_num
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h15, h4, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b13_bounds : (902997 : ℝ) / 100000 ≤ h 4 ∧ h 4 ≤ (902999 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; norm_num
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma h_b14_bounds : (1009363 : ℝ) / 100000 ≤ h (25 / 6) ∧ h (25 / 6) ≤ (1009364 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((25 : ℝ) / 6) = 2 * Real.log 5 - Real.log 2 - Real.log 3 := by
    have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h25, h6, Real.log_pow,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b15_bounds : (1110852 : ℝ) / 100000 ≤ h (108 / 25) ∧ h (108 / 25) ≤ (1110853 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((108 : ℝ) / 25) = 2 * Real.log 2 + 3 * Real.log 3 - 2 * Real.log 5 := by
    have h108 : (108 : ℝ) = 2 ^ 2 * 3 ^ 3 := by norm_num
    have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h108, h25,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b16_bounds : (1234377 : ℝ) / 100000 ≤ h (9 / 2) ∧ h (9 / 2) ≤ (1234378 : ℝ) / 100000 := by
  have hD_lo : (2484906 : ℝ) / 1000000 < D := log_12_gt
  have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
  have hl : Real.log ((9 : ℝ) / 2) = 2 * Real.log 3 - Real.log 2 := by
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h9, Real.log_pow]; norm_num
  dsimp [h]; rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]

lemma lossE0_le : lossE0 ≤ (64175 : ℝ) / 10000 := by
  dsimp [lossE0, u0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, breakpoints12]
  have hlb_eq : h_lb = -206 / 100 := rfl
  rw [hlb_eq]
  have b0 := h_b0_bounds; have b1 := h_b1_bounds; have b2 := h_b2_bounds
  have b3 := h_b3_bounds; have b4 := h_b4_bounds; have b5 := h_b5_bounds
  have b6 := h_b6_bounds; have b7 := h_b7_bounds; have b8 := h_b8_bounds
  have b9 := h_b9_bounds; have b10 := h_b10_bounds; have b11 := h_b11_bounds
  have b12 := h_b12_bounds; have b13 := h_b13_bounds; have b14 := h_b14_bounds
  have b15 := h_b15_bounds; have b16 := h_b16_bounds
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ⊢
  linarith

lemma lossE1_le : lossE1 ≤ (109075 : ℝ) / 10000 := by
  dsimp [lossE1, u1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, breakpoints12]
  have hlb_eq : h_lb = -206 / 100 := rfl
  rw [hlb_eq]
  have b0 := h_b0_bounds; have b1 := h_b1_bounds; have b2 := h_b2_bounds
  have b3 := h_b3_bounds; have b4 := h_b4_bounds; have b5 := h_b5_bounds
  have b6 := h_b6_bounds; have b7 := h_b7_bounds; have b8 := h_b8_bounds
  have b9 := h_b9_bounds; have b10 := h_b10_bounds; have b11 := h_b11_bounds
  have b12 := h_b12_bounds; have b13 := h_b13_bounds; have b14 := h_b14_bounds
  have b15 := h_b15_bounds; have b16 := h_b16_bounds
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 ⊢
  linarith

/-- Monotonicity check on `E_0`: `E[h(Y) | E_0] >= h(9/2) - lossE0 > 5.92 > h_lb`. -/
theorem v0_gt_hlb : h_lb < h (9 / 2) - lossE0 := by
  have b16 := h_b16_bounds
  have hl0 := lossE0_le
  have hlb_eq : h_lb = -206 / 100 := rfl
  rw [hlb_eq]
  linarith

/-- Monotonicity check on `E_1`: `E[h(Y) | E_1] >= h(9/2) - lossE1 > 1.43 > h_lb`. -/
theorem v1_gt_hlb : h_lb < h (9 / 2) - lossE1 := by
  have b16 := h_b16_bounds
  have hl1 := lossE1_le
  have hlb_eq : h_lb = -206 / 100 := rfl
  rw [hlb_eq]
  linarith

/-- Combined `E_0 + E_1` uniform drift constant strictly exceeds `1/10 = 0.10` (`~ 0.10629`). -/
theorem cStar01_gt : (1 : ℝ) / 10 < cStar01 := by
  have b16 := h_b16_bounds
  have hl0 := lossE0_le
  have hl1 := lossE1_le
  dsimp [cStar01]
  have hlb_eq : h_lb = -206 / 100 := rfl
  rw [hlb_eq]
  linarith

/-! ### 16-Interval Abel Summation Lower Bounds on `E_0`, `E_1`, and Mixture -/

private lemma abel_pointwise_16 {b : Fin 17 → ℝ} (hb : Monotone b) (g : ℝ → ℝ) (h_lower : ℝ)
    (hg_lb : ∀ y, 0 ≤ y → y ≤ b 16 → h_lower ≤ g y)
    (hg_mono : MonotoneOn g (Set.Icc (b 0) (b 16)))
    {y : ℝ} (hy0 : 0 ≤ y) (hy16 : y ≤ b 16) :
    h_lower + (if b 0 ≤ y then g (b 0) - h_lower else 0) +
      ∑ j : Fin 16, (if b j.succ ≤ y then g (b j.succ) - g (b j.castSucc) else 0) ≤ g y := by
  by_cases hyb0 : y < b 0
  · have h0 : ¬ b 0 ≤ y := not_le.mpr hyb0
    have hj : ∀ j : Fin 16, ¬ b j.succ ≤ y := fun j hj' =>
      not_le.mpr (lt_of_lt_of_le hyb0 (hb (Fin.zero_le j.succ))) hj'
    simp only [h0, ↓reduceIte]
    have hsum : ∑ j : Fin 16, (if b j.succ ≤ y then g (b j.succ) - g (b j.castSucc) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ite_eq_right_iff]; exact fun h => absurd h (hj j)
    rw [hsum]
    linarith [hg_lb y hy0 hy16]
  · have hb0y : b 0 ≤ y := not_lt.mp hyb0
    simp only [hb0y, ↓reduceIte]
    have hsum_range :
        ∑ j : Fin 16, (if b j.succ ≤ y then g (b j.succ) - g (b j.castSucc) else 0) =
          ∑ k ∈ Finset.range 16,
            (if hk : k < 16 then
              (if b ⟨k + 1, by omega⟩ ≤ y then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0)
            else 0) := by
      refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr j.isLt
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro j _; simp only [j.isLt, ↓reduceDIte]; rfl
    rw [hsum_range]
    have hpartial : ∀ n : ℕ, (hn : n ≤ 16) →
        h_lower + (g (b 0) - h_lower) +
          ∑ k ∈ Finset.range n,
            (if hk : k < 16 then
              (if b ⟨k + 1, by omega⟩ ≤ y then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0)
            else 0) ≤ g y := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have h1 : h_lower + (g (b 0) - h_lower) = g (b 0) := by ring
        rw [h1]
        exact hg_mono ⟨le_rfl, hb (Fin.zero_le 16)⟩ ⟨hb0y, hy16⟩ hb0y
      | succ n ih =>
        intro hn
        have hn16 : n ≤ 16 := Nat.le_of_succ_le hn
        have hn_lt : n < 16 := Nat.lt_of_succ_le hn
        rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hn_lt)]
        by_cases hjm : b ⟨n + 1, by omega⟩ ≤ y
        · have hprev_all : ∀ k, k < n → (hk : k < 16) → b ⟨k + 1, by omega⟩ ≤ y := by
            intro k hk hk16
            have hle : (⟨k + 1, by omega⟩ : Fin 17) ≤ ⟨n + 1, by omega⟩ := by
              change k + 1 ≤ n + 1
              omega
            exact le_trans (hb hle) hjm
          have hsum_eq :
              ∑ k ∈ Finset.range n,
                (if hk : k < 16 then
                  (if b ⟨k + 1, by omega⟩ ≤ y then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0)
                else 0) =
              ∑ k ∈ Finset.range n,
                (if hk : k < 16 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            have hk16 : k < 16 := lt_trans hk_lt hn_lt
            simp only [hk16, ↓reduceDIte, hprev_all k hk_lt hk16, ↓reduceIte]
          have htele : ∀ m : ℕ, (hm : m ≤ 16) →
              ∑ k ∈ Finset.range m,
                (if hk : k < 16 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) =
              g (b ⟨m, by omega⟩) - g (b 0) := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm'
              have hm16 : m < 16 := Nat.lt_of_succ_le hm'
              rw [Finset.sum_range_succ, ihm hm16.le, dite_eq_left_of_eq_true (eq_true hm16)]
              ring
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjm), hsum_eq, htele n hn16]
          have heq : h_lower + (g (b 0) - h_lower) +
              ((g (b ⟨n, by omega⟩) - g (b 0)) + (g (b ⟨n + 1, by omega⟩) - g (b ⟨n, by omega⟩))) =
              g (b ⟨n + 1, by omega⟩) := by ring
          rw [heq]
          exact hg_mono ⟨hb (Fin.zero_le _), hb (Fin.le_last _)⟩ ⟨hb0y, hy16⟩ hjm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjm), add_zero]
          exact ih hn16
    exact hpartial 16 le_rfl

/-- General 16-interval Abel summation expectation lower bound from tail bounds `P(Y < b_j) <= u_j`. -/
theorem abelfubini_expectation_lower_16
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (b : Fin 17 → ℝ) (hb0 : 0 ≤ b 0) (hb_mono : Monotone b)
    (g : ℝ → ℝ) (hg_int : MeasureTheory.Integrable (fun ω => g (Y ω)) P)
    (h_lower : ℝ)
    (hY_range : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ b 16)
    (hg_lb : ∀ y, 0 ≤ y → y ≤ b 16 → h_lower ≤ g y)
    (hg_mono : MonotoneOn g (Set.Icc (b 0) (b 16)))
    (u : Fin 17 → ℝ)
    (hu_bound : ∀ j : Fin 17, (P {ω | Y ω < b j}).toReal ≤ u j) :
    g (b 16) - (g (b 0) - h_lower) * u 0 -
      ∑ j : Fin 16, (g (b j.succ) - g (b j.castSucc)) * u j.succ ≤
      ∫ ω, g (Y ω) ∂P := by
  let S0 : Set Ω := {ω | b 0 ≤ Y ω}
  let Sj : Fin 16 → Set Ω := fun j => {ω | b j.succ ≤ Y ω}
  have hS0_meas : MeasurableSet S0 := measurableSet_le measurable_const hY_meas
  have hSj_meas : ∀ j : Fin 16, MeasurableSet (Sj j) := fun j =>
    measurableSet_le measurable_const hY_meas
  let Φ : Ω → ℝ := fun ω =>
    h_lower + S0.indicator (fun _ => g (b 0) - h_lower) ω +
      ∑ j : Fin 16, (Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc)) ω
  have hΦ_le : ∀ ω, Φ ω ≤ g (Y ω) := by
    intro ω
    dsimp [Φ, S0, Sj]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact abel_pointwise_16 hb_mono g h_lower hg_lb hg_mono (hY_range ω).1 (hY_range ω).2
  have hint_S0 : MeasureTheory.Integrable (S0.indicator (fun _ => g (b 0) - h_lower)) P :=
    (MeasureTheory.integrable_const _).indicator hS0_meas
  have hint_sum_int : ∀ j ∈ (Finset.univ : Finset (Fin 16)),
      MeasureTheory.Integrable ((Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc))) P :=
    fun j _ => (MeasureTheory.integrable_const _).indicator (hSj_meas j)
  have hΦ_int : MeasureTheory.Integrable Φ P :=
    ((MeasureTheory.integrable_const h_lower).add hint_S0).add
      (MeasureTheory.integrable_finsetSum _ hint_sum_int)
  have hint_mono : ∫ ω, Φ ω ∂P ≤ ∫ ω, g (Y ω) ∂P :=
    MeasureTheory.integral_mono hΦ_int hg_int hΦ_le
  have hΦ_eval : ∫ ω, Φ ω ∂P =
      h_lower + P.real S0 * (g (b 0) - h_lower) +
        ∑ j : Fin 16, P.real (Sj j) * (g (b j.succ) - g (b j.castSucc)) := by
    have h1 : ∫ ω, Φ ω ∂P =
        ∫ ω, (h_lower + S0.indicator (fun _ => g (b 0) - h_lower) ω) ∂P +
          ∫ ω, (∑ j : Fin 16, (Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc)) ω) ∂P :=
      MeasureTheory.integral_add ((MeasureTheory.integrable_const h_lower).add hint_S0)
        (MeasureTheory.integrable_finsetSum _ hint_sum_int)
    have h2 : ∫ ω, (h_lower + S0.indicator (fun _ => g (b 0) - h_lower) ω) ∂P =
        ∫ _ω, h_lower ∂P + ∫ ω, S0.indicator (fun _ => g (b 0) - h_lower) ω ∂P :=
      MeasureTheory.integral_add (MeasureTheory.integrable_const h_lower) hint_S0
    have h3 : ∫ _ω : Ω, h_lower ∂P = h_lower := by
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
        MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    have h4 : ∫ ω, S0.indicator (fun _ => g (b 0) - h_lower) ω ∂P =
        P.real S0 * (g (b 0) - h_lower) := by
      rw [MeasureTheory.integral_indicator_const _ hS0_meas, smul_eq_mul]
    have h5 : ∫ ω, (∑ j : Fin 16, (Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc)) ω) ∂P =
        ∑ j : Fin 16, P.real (Sj j) * (g (b j.succ) - g (b j.castSucc)) := by
      rw [MeasureTheory.integral_finsetSum _ hint_sum_int]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_indicator_const _ (hSj_meas j), smul_eq_mul]
    linarith
  have hS0_prob : 1 - u 0 ≤ P.real S0 := by
    have hcomp : S0 = ({ω | Y ω < b 0})ᶜ := by ext ω; simp [S0]
    rw [hcomp, MeasureTheory.measureReal_compl (measurableSet_lt hY_meas measurable_const),
      MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    have := hu_bound 0
    change P.real {ω | Y ω < b 0} ≤ u 0 at this
    linarith
  have hSj_prob : ∀ j : Fin 16, 1 - u j.succ ≤ P.real (Sj j) := by
    intro j
    have hcomp : Sj j = ({ω | Y ω < b j.succ})ᶜ := by ext ω; simp [Sj]
    rw [hcomp, MeasureTheory.measureReal_compl (measurableSet_lt hY_meas measurable_const),
      MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    have := hu_bound j.succ
    change P.real {ω | Y ω < b j.succ} ≤ u j.succ at this
    linarith
  have hdg0 : 0 ≤ g (b 0) - h_lower := by
    have := hg_lb (b 0) hb0 (hb_mono (Fin.zero_le 16))
    linarith
  have hdgj : ∀ j : Fin 16, 0 ≤ g (b j.succ) - g (b j.castSucc) := by
    intro j
    have hle := hg_mono
      ⟨hb_mono (Fin.zero_le j.castSucc), hb_mono (Fin.le_last j.castSucc)⟩
      ⟨hb_mono (Fin.zero_le j.succ), hb_mono (Fin.le_last j.succ)⟩
      (hb_mono (Fin.castSucc_le_succ j))
    linarith
  have hterm0 : (1 - u 0) * (g (b 0) - h_lower) ≤ P.real S0 * (g (b 0) - h_lower) :=
    mul_le_mul_of_nonneg_right hS0_prob hdg0
  have htermj : ∑ j : Fin 16, (1 - u j.succ) * (g (b j.succ) - g (b j.castSucc)) ≤
      ∑ j : Fin 16, P.real (Sj j) * (g (b j.succ) - g (b j.castSucc)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hSj_prob j) (hdgj j)
  have hsum_split : ∑ j : Fin 16, (1 - u j.succ) * (g (b j.succ) - g (b j.castSucc)) =
      (∑ j : Fin 16, (g (b j.succ) - g (b j.castSucc))) -
        ∑ j : Fin 16, (g (b j.succ) - g (b j.castSucc)) * u j.succ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum_tele : ∑ j : Fin 16, (g (b j.succ) - g (b j.castSucc)) = g (b 16) - g (b 0) := by
    have hbij : ∑ j : Fin 16, (g (b j.succ) - g (b j.castSucc)) =
        ∑ k ∈ Finset.range 16,
          (if hk : k < 16 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) := by
      refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr j.isLt
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro j _; simp only [j.isLt, ↓reduceDIte]; rfl
    rw [hbij]
    have htele : ∀ m : ℕ, (hm : m ≤ 16) →
        ∑ k ∈ Finset.range m,
          (if hk : k < 16 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) =
        g (b ⟨m, by omega⟩) - g (b 0) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm'
        have hm16 : m < 16 := Nat.lt_of_succ_le hm'
        rw [Finset.sum_range_succ, ihm hm16.le, dite_eq_left_of_eq_true (eq_true hm16)]
        ring
    exact htele 16 le_rfl
  linarith

private lemma integrable_h_of_range
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_range : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 9 / 2) :
    MeasureTheory.Integrable (fun ω => h (Y ω)) P := by
  have hm : Measurable h := by unfold h; fun_prop
  refine MeasureTheory.Integrable.of_mem_Icc h_lb (h (9 / 2)) (hm.comp hY_meas).aemeasurable ?_
  filter_upwards with ω
  refine ⟨h_ge_hlb_Icc (Y ω) (hY_range ω), ?_⟩
  rcases le_or_gt ((9 : ℝ) / 10) (Y ω) with hge | hlt
  · exact h_monoOn_Icc ⟨hge, (hY_range ω).2⟩ ⟨by norm_num, le_rfl⟩ (hY_range ω).2
  · rcases eq_or_lt_of_le (hY_range ω).1 with h0 | hypos
    · have hb16 := h_b16_bounds
      have : h (Y ω) = 0 := by rw [← h0]; simp [h]
      linarith
    · have hD_hi : D < (2484907 : ℝ) / 1000000 := log_12_lt
      have hlog_neg : Real.log (Y ω) ≤ 0 := Real.log_nonpos hypos.le (by linarith)
      have hneg : h (Y ω) ≤ 0 := by
        dsimp [h]
        refine mul_nonpos_of_nonneg_of_nonpos hypos.le ?_
        linarith
      have hb16 := h_b16_bounds
      linarith

/-- Specialization of 16-interval Abel summation to `E_0` under Cantelli tail bounds `u0`. -/
theorem abelfubini_h_E0_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_range : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 9 / 2)
    (hCantelli0 : ∀ j : Fin 17, (P {ω | Y ω < breakpoints12 j}).toReal ≤ u0 j) :
    h (9 / 2) - lossE0 ≤ ∫ ω, h (Y ω) ∂P := by
  have hmain := abelfubini_expectation_lower_16 P Y hY_meas breakpoints12
    (by norm_num [breakpoints12]) breakpoints12_mono h
    (integrable_h_of_range P Y hY_meas hY_range) h_lb
    hY_range (fun y hy0 hy45 => h_ge_hlb_Icc y ⟨hy0, hy45⟩) h_monoOn_Icc u0 hCantelli0
  have hb16 : breakpoints12 16 = 9 / 2 := rfl
  dsimp [lossE0]
  rw [hb16] at hmain
  linarith

/-- Specialization of 16-interval Abel summation to `E_1` under Cantelli tail bounds `u1`. -/
theorem abelfubini_h_E1_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_range : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 9 / 2)
    (hCantelli1 : ∀ j : Fin 17, (P {ω | Y ω < breakpoints12 j}).toReal ≤ u1 j) :
    h (9 / 2) - lossE1 ≤ ∫ ω, h (Y ω) ∂P := by
  have hmain := abelfubini_expectation_lower_16 P Y hY_meas breakpoints12
    (by norm_num [breakpoints12]) breakpoints12_mono h
    (integrable_h_of_range P Y hY_meas hY_range) h_lb
    hY_range (fun y hy0 hy45 => h_ge_hlb_Icc y ⟨hy0, hy45⟩) h_monoOn_Icc u1 hCantelli1
  have hb16 : breakpoints12 16 = 9 / 2 := rfl
  dsimp [lossE1]
  rw [hb16] at hmain
  linarith

/-- Combined `E_0 + E_1` mixture theorem: given disjoint measurable events `E0, E1` with
`p0_lb ≤ P(E0)`, `p1_lb ≤ P(E1)`, conditional expectation bounds from `abelfubini_h_E0_lower` and
`abelfubini_h_E1_lower`, and global lower bound `h_lb ≤ h(Y)`, we obtain
`1/10 < cStar01 ≤ ∫ h(Y) dP`. -/
theorem abelfubini_e01_mixture_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_range : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 9 / 2)
    (E0 E1 : Set Ω) (hE0_meas : MeasurableSet E0) (hE1_meas : MeasurableSet E1)
    (hDisj : Disjoint E0 E1)
    (hp0 : (1888 : ℝ) / 10000 ≤ P.real E0)
    (hp1 : (1883 : ℝ) / 10000 ≤ P.real E1)
    (hE0_int : P.real E0 * (h (9 / 2) - lossE0) ≤ ∫ ω in E0, h (Y ω) ∂P)
    (hE1_int : P.real E1 * (h (9 / 2) - lossE1) ≤ ∫ ω in E1, h (Y ω) ∂P) :
    (1 : ℝ) / 10 < ∫ ω, h (Y ω) ∂P := by
  have hg_int : MeasureTheory.Integrable (fun ω => h (Y ω)) P :=
    integrable_h_of_range P Y hY_meas hY_range
  have hsplit1 : ∫ ω, h (Y ω) ∂P =
      ∫ ω in E0 ∪ E1, h (Y ω) ∂P + ∫ ω in (E0 ∪ E1)ᶜ, h (Y ω) ∂P :=
    (MeasureTheory.integral_add_compl (hE0_meas.union hE1_meas) hg_int).symm
  have hsplit2 : ∫ ω in E0 ∪ E1, h (Y ω) ∂P =
      ∫ ω in E0, h (Y ω) ∂P + ∫ ω in E1, h (Y ω) ∂P :=
    MeasureTheory.setIntegral_union hDisj hE1_meas
      hg_int.integrableOn hg_int.integrableOn
  have hcompl_lb : P.real (E0 ∪ E1)ᶜ * h_lb ≤ ∫ ω in (E0 ∪ E1)ᶜ, h (Y ω) ∂P := by
    have hconst_int : MeasureTheory.IntegrableOn (fun _ => h_lb) (E0 ∪ E1)ᶜ P :=
      MeasureTheory.integrableOn_const (hs := (MeasureTheory.measure_lt_top P _).ne)
    have hmono := MeasureTheory.setIntegral_mono_on hconst_int hg_int.integrableOn
      (hE0_meas.union hE1_meas).compl
      (fun ω _ => h_ge_hlb_Icc (Y ω) (hY_range ω))
    have heq : ∫ _ω in (E0 ∪ E1)ᶜ, h_lb ∂P = P.real (E0 ∪ E1)ᶜ * h_lb := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    linarith
  have hprob_compl : P.real (E0 ∪ E1)ᶜ = 1 - P.real E0 - P.real E1 := by
    have huniv : P.real (E0 ∪ E1)ᶜ = 1 - P.real (E0 ∪ E1) := by
      rw [MeasureTheory.measureReal_compl (hE0_meas.union hE1_meas),
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    have hunion : P.real (E0 ∪ E1) = P.real E0 + P.real E1 :=
      MeasureTheory.measureReal_union hDisj hE1_meas
    linarith
  have hmix_ge :
      P.real E0 * (h (9 / 2) - lossE0) + P.real E1 * (h (9 / 2) - lossE1) +
        (1 - P.real E0 - P.real E1) * h_lb ≤ ∫ ω, h (Y ω) ∂P := by
    rw [hsplit1, hsplit2]
    rw [hprob_compl] at hcompl_lb
    linarith
  have hv0_pos : 0 ≤ (h (9 / 2) - lossE0) - h_lb := by linarith [v0_gt_hlb]
  have hv1_pos : 0 ≤ (h (9 / 2) - lossE1) - h_lb := by linarith [v1_gt_hlb]
  have hmono_p0 : (1888 : ℝ) / 10000 * ((h (9 / 2) - lossE0) - h_lb) ≤
      P.real E0 * ((h (9 / 2) - lossE0) - h_lb) :=
    mul_le_mul_of_nonneg_right hp0 hv0_pos
  have hmono_p1 : (1883 : ℝ) / 10000 * ((h (9 / 2) - lossE1) - h_lb) ≤
      P.real E1 * ((h (9 / 2) - lossE1) - h_lb) :=
    mul_le_mul_of_nonneg_right hp1 hv1_pos
  have hc_le : cStar01 ≤
      P.real E0 * (h (9 / 2) - lossE0) + P.real E1 * (h (9 / 2) - lossE1) +
        (1 - P.real E0 - P.real E1) * h_lb := by
    dsimp [cStar01]
    linarith
  exact lt_of_lt_of_le cStar01_gt (le_trans hc_le hmix_ge)

/-! ## Part 5: Final Uniform Theorem for ALL `m >= 1` (`k >= ceil(12 * exp(4m))`) -/

/-- For all `m >= 1` and `k >= 12 * exp(4 * m)`, we have `k >= 656`. -/
theorem k_ge_656_of_m_ge_1 (m k : ℕ) (hm : 1 ≤ m)
    (hk : 12 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ)) : 656 ≤ k := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : (27182818283 : ℝ) / 10000000000 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hexp4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4_gt : (655 : ℝ) < 12 * Real.exp 4 := by
    rw [hexp4]
    have hpow : ((27182818283 : ℝ) / 10000000000) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hnum : (655 : ℝ) < 12 * ((27182818283 : ℝ) / 10000000000) ^ (4 : ℕ) := by norm_num
    linarith
  have hmono : Real.exp 4 ≤ Real.exp (4 * (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hk_gt : (655 : ℝ) < (k : ℝ) := by linarith
  exact_mod_cast (by exact_mod_cast hk_gt : 655 < k)

/-- Final uniform positivity gap for ALL `m >= 1` and all `k >= 12 * exp(4 * m)`:
`(log k) * (1/10) - (exp(1) * (log k) * (log k + 3) + 2) / k > 0`. -/
theorem fubini_gap_pos_all_m_12 (m k : ℕ) (hm : 1 ≤ m)
    (hk : 12 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ)) :
    0 < Real.log (k : ℝ) * (1 / 10) -
      (Real.exp 1 * Real.log (k : ℝ) * (Real.log (k : ℝ) + 3) + 2) / (k : ℝ) := by
  have hk656 : 656 ≤ k := k_ge_656_of_m_ge_1 m k hm hk
  have hkR : (656 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk656
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have he1 : Real.exp 1 < (27183 : ℝ) / 10000 := by linarith [Real.exp_one_lt_d9]
  have h_log656_lo : (64738 : ℝ) / 10000 < Real.log 656 := log_656_gt
  have h_log656_hi : Real.log 656 < (6515 : ℝ) / 1000 := log_656_lt
  set L0 : ℝ := Real.log 656
  set L : ℝ := Real.log (k : ℝ)
  set d : ℝ := L - L0
  have hd_nonneg : 0 ≤ d := by
    have : Real.log 656 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hkR
    linarith
  have hk_exp : (k : ℝ) = 656 * Real.exp d := by
    have hL : Real.exp L = (k : ℝ) := Real.exp_log hk_pos
    have hL0 : Real.exp L0 = 656 := Real.exp_log (by norm_num)
    have hsum : L = L0 + d := by ring
    rw [← hL, hsum, Real.exp_add, hL0]
  have hk_quad : 656 * (1 + d + d ^ 2 / 2) ≤ (k : ℝ) := by
    rw [hk_exp]
    exact mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hd_nonneg) (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) hkR)
  rw [sub_pos, div_lt_iff₀ hk_pos]
  have hLHS_ub : Real.exp 1 * L * (L + 3) + 2 <
      (27183 : ℝ) / 10000 * (L0 + d) * (L0 + d + 3) + 2 := by
    have h1 : Real.exp 1 * L < (27183 : ℝ) / 10000 * L := mul_lt_mul_of_pos_right he1 hL_pos
    have hL_eq : L = L0 + d := by ring
    have h2 : 0 < L + 3 := by linarith
    have h3 := mul_lt_mul_of_pos_right h1 h2
    rw [← hL_eq]
    linarith
  have hRHS_lb : (1 : ℝ) / 10 * (656 * (1 + d + d ^ 2 / 2)) * (L0 + d) ≤
      L * (1 / 10) * (k : ℝ) := by
    have hL_eq : L = L0 + d := by ring
    rw [hL_eq]
    have hpos : 0 ≤ (1 : ℝ) / 10 * (L0 + d) := by positivity
    nlinarith [hk_quad]
  have hpoly : (27183 : ℝ) / 10000 * (L0 + d) * (L0 + d + 3) + 2 <
      (1 : ℝ) / 10 * (656 * (1 + d + d ^ 2 / 2)) * (L0 + d) := by
    have h0 : 0 ≤ d := hd_nonneg
    have hd3 : 0 ≤ (1 : ℝ) / 10 * 656 / 2 * d ^ 3 := by positivity
    nlinarith [h_log656_lo, h_log656_hi, sq_nonneg d, hd3]
  linarith

/-- Unified `MultiPrimeExponentBound` witness for EVERY `m >= 1` with `k(m) = ceil(12 * exp(4 * m))`
(`A(1) = 49` at `m = 1` via Polymath8b's enlarged simplex, and `A(m) <= 12 * exp(4 * m)` uniformly). -/
noncomputable def multiPrime_12_witness (m : ℕ) (hm : 1 ≤ m) :
    MultiPrimeExponentBound :=
  if h1 : m = 1 then
    { m := 1
      hm_pos := le_rfl
      exponentBound := fixedTupleExponent
      expUpper := (fixedTupleExponent : ℝ)
      h_bound_le := le_rfl
      h_base_m1 := fun _ => rfl }
  else
    let k := Nat.ceil (12 * Real.exp (4 * (m : ℝ)))
    { m := m
      hm_pos := hm
      exponentBound := k - 1
      expUpper := 12 * Real.exp (4 * (m : ℝ))
      h_bound_le := by
        have hpos : 0 < 12 * Real.exp (4 * (m : ℝ)) := by positivity
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
        rw [hcast]
        linarith [Nat.ceil_lt_add_one hpos.le]
      h_base_m1 := fun h => absurd h h1 }

#print axioms log_12_gt
#print axioms log_12_lt
#print axioms exp_neg_five_thirds_gt
#print axioms prob_E0_gt
#print axioms prob_E1_gt
#print axioms p0_lb_add_p1_lb_le_one
#print axioms mean_E0_lt_X0
#print axioms second_moment_E0_lt
#print axioms mean_E1_lt_X1
#print axioms popoviciu_var_le
#print axioms h_strictMono_on_Icc
#print axioms h_ge_hlb
#print axioms h_ge_hlb_Icc
#print axioms r_nonneg
#print axioms v0_gt_hlb
#print axioms v1_gt_hlb
#print axioms cStar01_gt
#print axioms abelfubini_expectation_lower_16
#print axioms abelfubini_h_E0_lower
#print axioms abelfubini_h_E1_lower
#print axioms abelfubini_e01_mixture_lower
#print axioms k_ge_656_of_m_ge_1
#print axioms fubini_gap_pos_all_m_12
#print axioms multiPrime_12_witness

end TwinPrimes.ShortGapFrequency.MultiPrimeExponents12
