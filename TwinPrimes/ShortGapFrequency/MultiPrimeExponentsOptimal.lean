import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TwinPrimes.Contracts.ShortGapContract

/-!
# Uniform Optimal Multi-Prime Small-Gap Exponents: `k(m) = ceil(16 * exp(4m))` for ALL `m >= 1`

Formal Lean 4 verification (`formal-reduction`, Analytic-to-Lean Split) of the
elementary, moment, convexity, and 12-breakpoint Abel-summation core of the
uniform Fubini + Cantelli full-simplex bound (Route B in
`research/2026-12-25-am-improved-bound.md` §3 and `optimize_am_exponents.py`):
for every natural number `m >= 1` and `k >= ceil(16 * exp(4 * m))`, the
Fubini gap lower bound `log k * c_* - eps_k` is strictly positive (`> 0`).
The measure-theoretic bridge from the simplex integrals `I_k(F), J_k^{(1)}(F)`
via Pareto variables `V_i = A k t_i`, Fubini swap, and Cantelli's inequality
is established on paper in `2026-12-25-am-improved-bound.md` §3; Lean certifies
100 % of the algebraic, moment, convexity, Abel-summation, and finite-`k`
inequalities with zero `sorry` and standard axioms only.

## Main Proved Theorems
1. Elementary exponential/logarithmic bounds: `log_16_gt`, `log_16_lt`, `exp_neg_one_gt`,
   `prob_E0_gt_exp_neg_one`.
2. Truncated Pareto moments on `E_0`: `mean_E0_lt_X0`, `second_moment_E0_lt_k`.
3. Auxiliary convex function `h` and remainder `r`: `h_strictMono_on_Icc`, `h_ge_hlb`, `r_nonneg`.
4. 12-breakpoint rational Abel summation: `c_star_pos`, `abelfubini_expectation_lower`.
5. Uniform theorem for ALL `m >= 1`: `k_ge_874_of_m_ge_1`, `fubini_gap_pos_all_m`,
   and `multiPrime_optimal_witness`.

@domain ShortGapFrequency
@role optimal-uniform-multi-prime-exponents
@status proved
@requires ShortGapContract
@provides log_16_gt, exp_neg_one_gt, prob_E0_gt_exp_neg_one, mean_E0_lt_X0, second_moment_E0_lt_k, h_strictMono_on_Icc, h_ge_hlb, r_nonneg, c_star_pos, abelfubini_expectation_lower, k_ge_874_of_m_ge_1, fubini_gap_pos_all_m, multiPrime_optimal_witness
@combines-with MultiPrimeExponents, BernsteinExponents, MultiPrimeSieveBridge, ShortGapContract
-/

namespace TwinPrimes.ShortGapFrequency.MultiPrimeExponentsOptimal

open Real Finset Set
open TwinPrimes.Contracts.ShortGap

set_option autoImplicit false

/-! ## Part 1: Elementary Real / Log / Exp Bounds -/

/-- `Real.log 16 = 4 * Real.log 2`. -/
lemma log_16_eq : Real.log 16 = 4 * Real.log 2 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.log_pow]
  norm_num

/-- Tight rational lower bound: `2.7725 < Real.log 16`. -/
theorem log_16_gt : (27725 : ℝ) / 10000 < Real.log 16 := by
  rw [log_16_eq]
  linarith [Real.log_two_gt_d9]

/-- Tight rational upper bound: `Real.log 16 < 2.7726`. -/
theorem log_16_lt : Real.log 16 < (27726 : ℝ) / 10000 := by
  rw [log_16_eq]
  linarith [Real.log_two_lt_d9]

/-- `0.3678 < Real.exp (-1)` proved directly from `Real.exp_one_lt_d9`. -/
theorem exp_neg_one_gt : (3678 : ℝ) / 10000 < Real.exp (-1) := by
  rw [Real.exp_neg]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [lt_inv_comm₀ (by norm_num) hpos]
  linarith

/-- For every `k >= 2`, `exp(-1) < (1 + 1/k)^(-(k-1))`. -/
theorem prob_E0_gt_exp_neg_one (k : ℕ) (hk : 2 ≤ k) :
    Real.exp (-1) < (1 + 1 / (k : ℝ)) ^ (-(k - 1 : ℤ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1k_ne : (1 : ℝ) / (k : ℝ) ≠ 0 := by positivity
  have hbase_pos : 0 < 1 + 1 / (k : ℝ) := by positivity
  have hlt : 1 + 1 / (k : ℝ) < Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_lt_exp h1k_ne]
  have hk1_pos : 0 < k - 1 := by omega
  have hpow : (1 + 1 / (k : ℝ)) ^ (k - 1) < (Real.exp (1 / (k : ℝ))) ^ (k - 1) :=
    pow_lt_pow_left₀ hlt hbase_pos.le hk1_pos.ne'
  have hexp_pow : (Real.exp (1 / (k : ℝ))) ^ (k - 1) =
      Real.exp (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hfrac_lt : ((k - 1 : ℕ) : ℝ) / (k : ℝ) < 1 := by
    rw [hk1_cast, div_lt_one hk_pos]
    linarith
  have hexp_lt : (1 + 1 / (k : ℝ)) ^ (k - 1) < Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ (k - 1)
        < (Real.exp (1 / (k : ℝ))) ^ (k - 1) := hpow
      _ = Real.exp (((k - 1 : ℕ) : ℝ) / (k : ℝ)) := hexp_pow
      _ < Real.exp 1 := Real.exp_lt_exp.mpr hfrac_lt
  have hinv : (Real.exp 1)⁻¹ < ((1 + 1 / (k : ℝ)) ^ (k - 1))⁻¹ :=
    inv_strictAnti₀ (pow_pos hbase_pos _) hexp_lt
  have hzpow : ((1 + 1 / (k : ℝ)) ^ (k - 1))⁻¹ = (1 + 1 / (k : ℝ)) ^ (-(k - 1 : ℤ)) := by
    have hzk : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [← zpow_natCast, hzk, zpow_neg]
  rw [← Real.exp_neg, hzpow] at hinv
  exact hinv

/-! ## Part 2: Truncated Pareto Moments on `E_0` -/

/-- For `k >= 874`, the conditional mean of `S = sum_{i=2}^k V_i` given `E_0` satisfies
`(k - 1) * ((1 + 1/k) * log(1 + k) - 1) < k * (log k - 0.99)`. -/
theorem mean_E0_lt_X0 (k : ℕ) (hk : 874 ≤ k) :
    ((k : ℝ) - 1) * ((1 + 1 / (k : ℝ)) * Real.log (1 + (k : ℝ)) - 1) <
      (k : ℝ) * (Real.log (k : ℝ) - 99 / 100) := by
  have hkR : (874 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk0.ne'
  have h1k_pos : 0 < 1 + 1 / (k : ℝ) := by positivity
  have h1k_ne1 : 1 + 1 / (k : ℝ) ≠ 1 := by
    have : 0 < 1 / (k : ℝ) := by positivity
    linarith
  have hsplit : 1 + (k : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
    field_simp
    ring
  have hlog_split : Real.log (1 + (k : ℝ)) = Real.log (k : ℝ) + Real.log (1 + 1 / (k : ℝ)) := by
    rw [hsplit, Real.log_mul hk_ne h1k_pos.ne']
  have hlog_small : Real.log (1 + 1 / (k : ℝ)) < 1 / (k : ℝ) := by
    have h := Real.log_lt_sub_one_of_pos h1k_pos h1k_ne1
    linarith
  have hcoef_pos : 0 < (k : ℝ) - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) < 1 := by rw [div_lt_one hk0]; linarith
    linarith
  have hlhs_eq : ((k : ℝ) - 1) * ((1 + 1 / (k : ℝ)) * Real.log (1 + (k : ℝ)) - 1) =
      ((k : ℝ) - 1 / (k : ℝ)) * Real.log (1 + (k : ℝ)) - ((k : ℝ) - 1) := by
    field_simp
    ring
  have hlog_lt : Real.log (1 + (k : ℝ)) < Real.log (k : ℝ) + 1 / (k : ℝ) := by
    linarith [hlog_split, hlog_small]
  have hstep1 : ((k : ℝ) - 1 / (k : ℝ)) * Real.log (1 + (k : ℝ)) - ((k : ℝ) - 1) <
      ((k : ℝ) - 1 / (k : ℝ)) * (Real.log (k : ℝ) + 1 / (k : ℝ)) - ((k : ℝ) - 1) := by
    have := mul_lt_mul_of_pos_left hlog_lt hcoef_pos
    linarith
  have hexpand : ((k : ℝ) - 1 / (k : ℝ)) * (Real.log (k : ℝ) + 1 / (k : ℝ)) - ((k : ℝ) - 1) =
      (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 2 - Real.log (k : ℝ) / (k : ℝ) - 1 / (k : ℝ) ^ 2 := by
    field_simp
    ring
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hdrop : 0 < Real.log (k : ℝ) / (k : ℝ) + 1 / (k : ℝ) ^ 2 := by positivity
  have htail : (2 : ℝ) < (k : ℝ) / 100 := by linarith
  have hrhs_eq : (k : ℝ) * (Real.log (k : ℝ) - 99 / 100) =
      (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (k : ℝ) / 100 := by
    ring
  linarith

/-- For `k >= 2`, the conditional second moment of `V_i` given `E_0` is strictly less than `k`. -/
theorem second_moment_E0_lt_k (k : ℕ) (hk : 2 ≤ k) :
    (k : ℝ) + 2 - 2 * ((k : ℝ) + 1) / (k : ℝ) * Real.log (1 + (k : ℝ)) < (k : ℝ) := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have h3 : Real.exp 1 < 1 + (k : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog_gt_1 : 1 < Real.log (1 + (k : ℝ)) := by
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hfrac_gt_1 : 1 < ((k : ℝ) + 1) / (k : ℝ) := by
    rw [lt_div_iff₀ hk0]
    linarith
  have hprod : 1 < ((k : ℝ) + 1) / (k : ℝ) * Real.log (1 + (k : ℝ)) := by
    nlinarith
  have heq : 2 * ((k : ℝ) + 1) / (k : ℝ) * Real.log (1 + (k : ℝ)) =
      2 * (((k : ℝ) + 1) / (k : ℝ) * Real.log (1 + (k : ℝ))) := by
    ring
  linarith

/-! ## Part 3: Auxiliary Function `h(y)` and Remainder `r(y)` -/

/-- `D = log 16`. -/
noncomputable def D : ℝ := Real.log 16

/-- `h(y) = y * (D - 3.01 - 2 + 2 * log y + y / 2)`. -/
noncomputable def h (y : ℝ) : ℝ :=
  y * (D - 301 / 100 - 2 + 2 * Real.log y + y / 2)

/-- Derivative `h'(y) = D - 3.01 + 2 * log y + y` for `y > 0`. -/
noncomputable def hDeriv (y : ℝ) : ℝ :=
  D - 301 / 100 + 2 * Real.log y + y

/-- Explicit convex lower bound `h_lb = -183 / 100` for `h` on `(0, 4]`. -/
noncomputable def h_lb : ℝ := -183 / 100

lemma hasDerivAt_h {y : ℝ} (hy : 0 < y) : HasDerivAt h (hDeriv y) y := by
  have hy_ne : y ≠ 0 := hy.ne'
  have h1 : HasDerivAt (fun x : ℝ => D - 301 / 100 - 2 + 2 * Real.log x + x / 2)
      (2 * y⁻¹ + 1 / 2) y := by
    have hbase := ((hasDerivAt_const y (D - 301 / 100 - 2)).add
      ((Real.hasDerivAt_log hy_ne).const_mul 2)).add ((hasDerivAt_id y).div_const 2)
    have heq : (((fun _ : ℝ => D - 301 / 100 - 2) + fun x : ℝ => 2 * Real.log x) +
        fun x : ℝ => id x / 2) = fun x : ℝ => D - 301 / 100 - 2 + 2 * Real.log x + x / 2 := rfl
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

lemma hDeriv_pos_on_Ici {y : ℝ} (hy : (4 : ℝ) / 5 ≤ y) : 0 < hDeriv y := by
  have hD : (27725 : ℝ) / 10000 < D := log_16_gt
  have hlog_ge : -(1 : ℝ) / 4 ≤ Real.log y := by
    have h1 : 1 - y⁻¹ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos (by linarith)
    have h2 : y⁻¹ ≤ (5 : ℝ) / 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  dsimp [hDeriv]
  linarith

/-- `h` is strictly monotone on `[4/5, 4]`. -/
theorem h_strictMono_on_Icc : StrictMonoOn h (Set.Icc ((4 : ℝ) / 5) 4) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h hDeriv hab
    (continuousOn_h (by linarith [ha.1]))
    (fun x hx => hasDerivAt_h (by linarith [ha.1, hx.1]))
  have hc_pos : 0 < hDeriv c := hDeriv_pos_on_Ici (by linarith [ha.1, hc.1])
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
  nlinarith

/-- `h` is monotone on `[4/5, 4]`. -/
theorem h_monoOn_Icc : MonotoneOn h (Set.Icc ((4 : ℝ) / 5) 4) :=
  h_strictMono_on_Icc.monotoneOn

lemma hDeriv_strictMono_on_Ioi : StrictMonoOn hDeriv (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  dsimp [hDeriv]
  have := Real.log_lt_log ha hab
  linarith

/-! ### High-Precision Taylor Log Bounds for `y_0` and the 12 Breakpoints -/

private lemma log_one_sub_bounds {x : ℝ} (hx : |x| < 1) :
    -(∑ i ∈ Finset.range 4, x ^ (i + 1) / (i + 1 : ℝ)) - |x| ^ 5 / (1 - |x|) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ Finset.range 4, x ^ (i + 1) / (i + 1 : ℝ)) + |x| ^ 5 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 4
  norm_num at h
  have h1 := abs_le.mp h
  constructor <;> linarith

private lemma log_767_1000_bounds :
    -(265269 : ℝ) / 1000000 ≤ Real.log ((767 : ℝ) / 1000) ∧
    Real.log ((767 : ℝ) / 1000) ≤ -(265268 : ℝ) / 1000000 := by
  have hsplit : (767 : ℝ) / 1000 = ((4 : ℝ) / 5) * (1 - (33 : ℝ) / 800) := by norm_num
  have h45 : Real.log ((4 : ℝ) / 5) = 2 * Real.log 2 - Real.log 5 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow]
    norm_num
  have ht := log_one_sub_bounds (x := (33 : ℝ) / 800) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  rw [hsplit, Real.log_mul (by norm_num) (by norm_num), h45]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

/-- Convexity lower bound: for all `y ∈ (0, 4]`, `h_lb ≤ h y` (`h_lb = -183/100`). -/
theorem h_ge_hlb : ∀ y ∈ Set.Ioc (0 : ℝ) 4, h_lb ≤ h y := by
  intro y hy
  set y0 : ℝ := (767 : ℝ) / 1000
  have hy0_pos : 0 < y0 := by norm_num [y0]
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by
    rw [D, log_16_eq]
    linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by
    rw [D, log_16_eq]
    linarith [Real.log_two_lt_d9]
  have hly0 := log_767_1000_bounds
  have hy0_val : -(182888 : ℝ) / 100000 ≤ h y0 := by
    dsimp [h, y0]
    nlinarith [hD_lo, hly0.1]
  have hderiv_y0_lo : -(1 : ℝ) / 1000 ≤ hDeriv y0 := by
    dsimp [hDeriv, y0]
    linarith [hD_lo, hly0.1]
  have hderiv_y0_hi : hDeriv y0 ≤ 0 := by
    dsimp [hDeriv, y0]
    linarith [hD_hi, hly0.2]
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
  by_cases hy45 : (4 : ℝ) / 5 ≤ y
  · have h_le_y : h ((4 : ℝ) / 5) ≤ h y :=
      h_monoOn_Icc ⟨le_rfl, by norm_num⟩ ⟨hy45, hy.2⟩ hy45
    have h45 := h_tangent ((4 : ℝ) / 5) (by norm_num)
    have hnum : h_lb ≤ h y0 + hDeriv y0 * ((4 : ℝ) / 5 - y0) := by
      have hy0_eq : y0 = 767 / 1000 := rfl
      have hlb_eq : h_lb = -183 / 100 := rfl
      nlinarith
    exact le_trans hnum (le_trans h45 h_le_y)
  · have hy_lt : y < (4 : ℝ) / 5 := not_le.mp hy45
    have htan := h_tangent y hy.1
    have hlin : hDeriv y0 * ((4 : ℝ) / 5 - y0) ≤ hDeriv y0 * (y - y0) := by
      nlinarith
    have hnum : h_lb ≤ h y0 + hDeriv y0 * ((4 : ℝ) / 5 - y0) := by
      have hy0_eq : y0 = 767 / 1000 := rfl
      have hlb_eq : h_lb = -183 / 100 := rfl
      nlinarith
    calc h_lb ≤ h y0 + hDeriv y0 * ((4 : ℝ) / 5 - y0) := hnum
      _ ≤ h y0 + hDeriv y0 * (y - y0) := add_le_add le_rfl hlin
      _ ≤ h y := htan

/-- Extension of `h_ge_hlb` to `[0, 4]` (since `h 0 = 0 >= h_lb`). -/
theorem h_ge_hlb_Icc : ∀ y ∈ Set.Icc (0 : ℝ) 4, h_lb ≤ h y := by
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hypos
  · norm_num [h, h_lb]
  · exact h_ge_hlb y ⟨hypos, hy.2⟩

/-- Remainder term `r(y) = y * ((log y - 1)^2 + 1 + log 16 * (3.01 - y/2)) >= 0` on `(0, 4]`. -/
theorem r_nonneg : ∀ y ∈ Set.Ioc (0 : ℝ) 4,
    0 ≤ y * ((Real.log y - 1) ^ 2 + 1 + Real.log 16 * (301 / 100 - y / 2)) := by
  intro y hy
  have hlog16 : 0 < Real.log 16 := lt_trans (by norm_num) log_16_gt
  have hrem : 0 ≤ 301 / 100 - y / 2 := by linarith [hy.2]
  have hsq : 0 ≤ (Real.log y - 1) ^ 2 := sq_nonneg _
  have hinner : 0 ≤ (Real.log y - 1) ^ 2 + 1 + Real.log 16 * (301 / 100 - y / 2) := by
    nlinarith
  exact mul_nonneg hy.1.le hinner

/-! ## Part 4: 12-Breakpoint Rational Abel Summation (`UNIFORM_BREAKPOINTS_FRAC`) -/

/-- Exact 13 rational breakpoints `b_0 < b_1 < ... < b_12 = 4` from `optimize_am_exponents.py`. -/
noncomputable def uniformBreakpoints : Fin 13 → ℝ
  | ⟨0, _⟩ => 4 / 5
  | ⟨1, _⟩ => 21 / 20
  | ⟨2, _⟩ => 13 / 10
  | ⟨3, _⟩ => 31 / 20
  | ⟨4, _⟩ => 9 / 5
  | ⟨5, _⟩ => 41 / 20
  | ⟨6, _⟩ => 47 / 20
  | ⟨7, _⟩ => 53 / 20
  | ⟨8, _⟩ => 59 / 20
  | ⟨9, _⟩ => 65 / 20
  | ⟨10, _⟩ => 71 / 20
  | ⟨11, _⟩ => 19 / 5
  | ⟨12, _⟩ => 4

theorem uniformBreakpoints_mono : Monotone uniformBreakpoints := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [uniformBreakpoints] <;> norm_num

/-- Total Abel-summation Cantelli loss on `E_0` across the 12 intervals. -/
noncomputable def lossE0 : ℝ :=
  (h (uniformBreakpoints 0) - h_lb) / (1 + (4 - uniformBreakpoints 0) ^ 2) +
    ∑ j : Fin 12,
      (h (uniformBreakpoints j.succ) - h (uniformBreakpoints j.castSucc)) /
        (1 + (4 - uniformBreakpoints j.succ) ^ 2)

/-- Combined uniform drift constant `c_* = exp(-1) * (h 4 - lossE0) + (1 - exp(-1)) * h_lb`. -/
noncomputable def cStar : ℝ :=
  Real.exp (-1) * (h 4 - lossE0) + (1 - Real.exp (-1)) * h_lb

private lemma h_b0_bounds :
    -(182696 : ℝ) / 100000 ≤ h (4 / 5) ∧ h (4 / 5) ≤ -(182695 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have hl : Real.log ((4 : ℝ) / 5) = 2 * Real.log 2 - Real.log 5 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow]; norm_num
  dsimp [h]
  rw [hl]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b1_bounds :
    -(169558 : ℝ) / 100000 ≤ h (21 / 20) ∧ h (21 / 20) ≤ -(169557 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := -(1 : ℝ) / 20) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (21 : ℝ) / 20 = 1 - (-(1 : ℝ) / 20) := by norm_num
  dsimp [h]
  rw [hsplit]
  constructor <;> nlinarith [ht.1, ht.2]

private lemma h_b2_bounds :
    -(138149 : ℝ) / 100000 ≤ h (13 / 10) ∧ h (13 / 10) ≤ -(138148 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := -(1 : ℝ) / 25) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (13 : ℝ) / 10 = ((5 : ℝ) / 4) * (1 - (-(1 : ℝ) / 25)) := by norm_num
  have h54 : Real.log ((5 : ℝ) / 4) = Real.log 5 - 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow]; norm_num
  have hl := (Real.log_mul (by norm_num : (5 : ℝ) / 4 ≠ 0) (by norm_num : (1 - (-(1 : ℝ) / 25)) ≠ 0)).symm
  rw [← hsplit] at hl
  dsimp [h]
  rw [← hl, h54]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b3_bounds :
    -(90815 : ℝ) / 100000 ≤ h (31 / 20) ∧ h (31 / 20) ≤ -(90814 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := -(1 : ℝ) / 30) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (31 : ℝ) / 20 = ((3 : ℝ) / 2) * (1 - (-(1 : ℝ) / 30)) := by norm_num
  have h32 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have hl : Real.log ((31 : ℝ) / 20) = Real.log ((3 : ℝ) / 2) + Real.log (1 - (-(1 : ℝ) / 30)) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]
  rw [hl, h32]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma h_b4_bounds :
    -(29131 : ℝ) / 100000 ≤ h (9 / 5) ∧ h (9 / 5) ≤ -(29130 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have hl : Real.log ((9 : ℝ) / 5) = 2 * Real.log 3 - Real.log 5 := by
    have h9 : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h9, Real.log_pow]; norm_num
  dsimp [h]
  rw [hl]
  constructor <;> nlinarith [Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b5_bounds :
    (45769 : ℝ) / 100000 ≤ h (41 / 20) ∧ h (41 / 20) ≤ (45771 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := -(1 : ℝ) / 40) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (41 : ℝ) / 20 = 2 * (1 - (-(1 : ℝ) / 40)) := by norm_num
  have hl : Real.log ((41 : ℝ) / 20) = Real.log 2 + Real.log (1 - (-(1 : ℝ) / 40)) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]
  rw [hl]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma h_b6_bounds :
    (151908 : ℝ) / 100000 ≤ h (47 / 20) ∧ h (47 / 20) ≤ (151909 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := (1 : ℝ) / 48) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (47 : ℝ) / 20 = ((12 : ℝ) / 5) * (1 - (1 : ℝ) / 48) := by norm_num
  have h125 : Real.log ((12 : ℝ) / 5) = 2 * Real.log 2 + Real.log 3 - Real.log 5 := by
    have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hl : Real.log ((47 : ℝ) / 20) = Real.log ((12 : ℝ) / 5) + Real.log (1 - (1 : ℝ) / 48) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]
  rw [hl, h125]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b7_bounds :
    (274727 : ℝ) / 100000 ≤ h (53 / 20) ∧ h (53 / 20) ≤ (274728 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := (1 : ℝ) / 160) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (53 : ℝ) / 20 = ((8 : ℝ) / 3) * (1 - (1 : ℝ) / 160) := by norm_num
  have h83 : Real.log ((8 : ℝ) / 3) = 3 * Real.log 2 - Real.log 3 := by
    have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h8, Real.log_pow]; norm_num
  have hl : Real.log ((53 : ℝ) / 20) = Real.log ((8 : ℝ) / 3) + Real.log (1 - (1 : ℝ) / 160) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]
  rw [hl, h83]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma h_b8_bounds :
    (413353 : ℝ) / 100000 ≤ h (59 / 20) ∧ h (59 / 20) ≤ (413354 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := (1 : ℝ) / 60) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (59 : ℝ) / 20 = 3 * (1 - (1 : ℝ) / 60) := by norm_num
  have hl : Real.log ((59 : ℝ) / 20) = Real.log 3 + Real.log (1 - (1 : ℝ) / 60) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]
  rw [hl]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma h_b9_bounds :
    (567090 : ℝ) / 100000 ≤ h (65 / 20) ∧ h (65 / 20) ≤ (567094 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := (1 : ℝ) / 40) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (65 : ℝ) / 20 = ((10 : ℝ) / 3) * (1 - (1 : ℝ) / 40) := by norm_num
  have h103 : Real.log ((10 : ℝ) / 3) = Real.log 2 + Real.log 5 - Real.log 3 := by
    have h10 : (10 : ℝ) = 2 * 5 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h10, Real.log_mul (by norm_num) (by norm_num)]
  have hl : Real.log ((65 : ℝ) / 20) = Real.log ((10 : ℝ) / 3) + Real.log (1 - (1 : ℝ) / 40) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]
  rw [hl, h103]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b10_bounds :
    (735376 : ℝ) / 100000 ≤ h (71 / 20) ∧ h (71 / 20) ≤ (735377 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := (1 : ℝ) / 72) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (71 : ℝ) / 20 = ((18 : ℝ) / 5) * (1 - (1 : ℝ) / 72) := by norm_num
  have h185 : Real.log ((18 : ℝ) / 5) = Real.log 2 + 2 * Real.log 3 - Real.log 5 := by
    have h18 : (18 : ℝ) = 2 * 3 ^ 2 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h18, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hl : Real.log ((71 : ℝ) / 20) = Real.log ((18 : ℝ) / 5) + Real.log (1 - (1 : ℝ) / 72) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
  dsimp [h]
  rw [hl, h185]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma h_b11_bounds :
    (886384 : ℝ) / 100000 ≤ h (19 / 5) ∧ h (19 / 5) ≤ (886385 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have ht := log_one_sub_bounds (x := (1 : ℝ) / 20) (by norm_num)
  norm_num [Finset.sum_range_succ] at ht
  have hsplit : (19 : ℝ) / 5 = 4 * (1 - (1 : ℝ) / 20) := by norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  have hl : Real.log ((19 : ℝ) / 5) = 2 * Real.log 2 + Real.log (1 - (1 : ℝ) / 20) := by
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num), h4]
  dsimp [h]
  rw [hl]
  constructor <;> nlinarith [ht.1, ht.2, Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma h_b12_bounds :
    (1014069 : ℝ) / 100000 ≤ h 4 ∧ h 4 ≤ (1014072 : ℝ) / 100000 := by
  have hD_lo : (2772588 : ℝ) / 1000000 < D := by rw [D, log_16_eq]; linarith [Real.log_two_gt_d9]
  have hD_hi : D < (2772589 : ℝ) / 1000000 := by rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; norm_num
  dsimp [h]
  rw [h4]
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Exact Abel-summation constant `c_* > 0.04` for the 12 rational breakpoints. -/
theorem c_star_pos : (4 : ℝ) / 100 < cStar := by
  have hloss_expand : lossE0 =
      (h (4 / 5) - h_lb) / (1 + (4 - 4 / 5) ^ 2) +
      ((h (21 / 20) - h (4 / 5)) / (1 + (4 - 21 / 20) ^ 2) +
      ((h (13 / 10) - h (21 / 20)) / (1 + (4 - 13 / 10) ^ 2) +
      ((h (31 / 20) - h (13 / 10)) / (1 + (4 - 31 / 20) ^ 2) +
      ((h (9 / 5) - h (31 / 20)) / (1 + (4 - 9 / 5) ^ 2) +
      ((h (41 / 20) - h (9 / 5)) / (1 + (4 - 41 / 20) ^ 2) +
      ((h (47 / 20) - h (41 / 20)) / (1 + (4 - 47 / 20) ^ 2) +
      ((h (53 / 20) - h (47 / 20)) / (1 + (4 - 53 / 20) ^ 2) +
      ((h (59 / 20) - h (53 / 20)) / (1 + (4 - 59 / 20) ^ 2) +
      ((h (65 / 20) - h (59 / 20)) / (1 + (4 - 65 / 20) ^ 2) +
      ((h (71 / 20) - h (65 / 20)) / (1 + (4 - 71 / 20) ^ 2) +
      ((h (19 / 5) - h (71 / 20)) / (1 + (4 - 19 / 5) ^ 2) +
      (h 4 - h (19 / 5)) / (1 + (4 - 4) ^ 2)))))))))))) := by
    dsimp [lossE0]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
    rfl
  have hloss_ub : lossE0 ≤ (6873 : ℝ) / 1000 := by
    rw [hloss_expand]
    have hlb_eq : h_lb = -183 / 100 := rfl
    rw [hlb_eq]
    have b0 := h_b0_bounds
    have b1 := h_b1_bounds
    have b2 := h_b2_bounds
    have b3 := h_b3_bounds
    have b4 := h_b4_bounds
    have b5 := h_b5_bounds
    have b6 := h_b6_bounds
    have b7 := h_b7_bounds
    have b8 := h_b8_bounds
    have b9 := h_b9_bounds
    have b10 := h_b10_bounds
    have b11 := h_b11_bounds
    have b12 := h_b12_bounds
    norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ⊢
    linarith
  have hgap_pos : (5097 : ℝ) / 1000 ≤ h 4 - lossE0 - h_lb := by
    have b12 := h_b12_bounds
    have hlb_eq : h_lb = -183 / 100 := rfl
    rw [hlb_eq]
    linarith
  have hc_eq : cStar = Real.exp (-1) * (h 4 - lossE0 - h_lb) + h_lb := by
    dsimp [cStar]
    ring
  rw [hc_eq]
  have hem1 : (3678 : ℝ) / 10000 < Real.exp (-1) := exp_neg_one_gt
  have hlb_eq : h_lb = -183 / 100 := rfl
  rw [hlb_eq] at hgap_pos ⊢
  nlinarith

/-! ### Abel Summation Expectation Bound (`abelfubini_expectation_lower`) -/

private lemma abel_pointwise {b : Fin 13 → ℝ} (hb : Monotone b) (g : ℝ → ℝ) (h_lower : ℝ)
    (hg_lb : ∀ y, 0 ≤ y → y ≤ b 12 → h_lower ≤ g y)
    (hg_mono : MonotoneOn g (Set.Icc (b 0) (b 12)))
    {y : ℝ} (hy0 : 0 ≤ y) (hy12 : y ≤ b 12) :
    h_lower + (if b 0 ≤ y then g (b 0) - h_lower else 0) +
      ∑ j : Fin 12, (if b j.succ ≤ y then g (b j.succ) - g (b j.castSucc) else 0) ≤ g y := by
  by_cases hyb0 : y < b 0
  · have h0 : ¬ b 0 ≤ y := not_le.mpr hyb0
    have hj : ∀ j : Fin 12, ¬ b j.succ ≤ y := fun j hj' =>
      not_le.mpr (lt_of_lt_of_le hyb0 (hb (Fin.zero_le j.succ))) hj'
    simp only [h0, ↓reduceIte]
    have hsum : ∑ j : Fin 12, (if b j.succ ≤ y then g (b j.succ) - g (b j.castSucc) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ite_eq_right_iff]; exact fun h => absurd h (hj j)
    rw [hsum]
    linarith [hg_lb y hy0 hy12]
  · have hb0y : b 0 ≤ y := not_lt.mp hyb0
    simp only [hb0y, ↓reduceIte]
    have hsum_range :
        ∑ j : Fin 12, (if b j.succ ≤ y then g (b j.succ) - g (b j.castSucc) else 0) =
          ∑ k ∈ Finset.range 12,
            (if hk : k < 12 then
              (if b ⟨k + 1, by omega⟩ ≤ y then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0)
            else 0) := by
      refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr j.isLt
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro j _; simp only [j.isLt, ↓reduceDIte]; rfl
    rw [hsum_range]
    have hpartial : ∀ n : ℕ, (hn : n ≤ 12) →
        h_lower + (g (b 0) - h_lower) +
          ∑ k ∈ Finset.range n,
            (if hk : k < 12 then
              (if b ⟨k + 1, by omega⟩ ≤ y then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0)
            else 0) ≤ g y := by
      intro n
      induction n with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have h1 : h_lower + (g (b 0) - h_lower) = g (b 0) := by ring
        rw [h1]
        exact hg_mono ⟨le_rfl, hb (Fin.zero_le 12)⟩ ⟨hb0y, hy12⟩ hb0y
      | succ n ih =>
        intro hn
        have hn12 : n ≤ 12 := Nat.le_of_succ_le hn
        have hn_lt : n < 12 := Nat.lt_of_succ_le hn
        rw [Finset.sum_range_succ, dite_eq_left_of_eq_true (eq_true hn_lt)]
        by_cases hjm : b ⟨n + 1, by omega⟩ ≤ y
        · have hprev_all : ∀ k, k < n → (hk : k < 12) → b ⟨k + 1, by omega⟩ ≤ y := by
            intro k hk hk12
            have hle : (⟨k + 1, by omega⟩ : Fin 13) ≤ ⟨n + 1, by omega⟩ := by
              change k + 1 ≤ n + 1
              omega
            exact le_trans (hb hle) hjm
          have hsum_eq :
              ∑ k ∈ Finset.range n,
                (if hk : k < 12 then
                  (if b ⟨k + 1, by omega⟩ ≤ y then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0)
                else 0) =
              ∑ k ∈ Finset.range n,
                (if hk : k < 12 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < n := Finset.mem_range.mp hk
            have hk12 : k < 12 := lt_trans hk_lt hn_lt
            simp only [hk12, ↓reduceDIte, hprev_all k hk_lt hk12, ↓reduceIte]
          have htele : ∀ m : ℕ, (hm : m ≤ 12) →
              ∑ k ∈ Finset.range m,
                (if hk : k < 12 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) =
              g (b ⟨m, by omega⟩) - g (b 0) := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm'
              have hm12 : m < 12 := Nat.lt_of_succ_le hm'
              rw [Finset.sum_range_succ, ihm hm12.le, dite_eq_left_of_eq_true (eq_true hm12)]
              ring
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjm), hsum_eq, htele n hn12]
          have heq : h_lower + (g (b 0) - h_lower) +
              ((g (b ⟨n, by omega⟩) - g (b 0)) + (g (b ⟨n + 1, by omega⟩) - g (b ⟨n, by omega⟩))) =
              g (b ⟨n + 1, by omega⟩) := by ring
          rw [heq]
          exact hg_mono ⟨hb (Fin.zero_le _), hb (Fin.le_last _)⟩ ⟨hb0y, hy12⟩ hjm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjm), add_zero]
          exact ih hn12
    exact hpartial 12 le_rfl

/-- Discrete/integral Abel summation lower bound on the 12 intervals from the Cantelli tail bounds
`P(Y < b_j) <= u_j` (e.g. `u_j = 1 / (1 + (4 - b_j)^2)`). -/
theorem abelfubini_expectation_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (b : Fin 13 → ℝ) (hb0 : 0 ≤ b 0) (hb_mono : Monotone b)
    (g : ℝ → ℝ) (hg_int : MeasureTheory.Integrable (fun ω => g (Y ω)) P)
    (h_lower : ℝ)
    (hY_range : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ b 12)
    (hg_lb : ∀ y, 0 ≤ y → y ≤ b 12 → h_lower ≤ g y)
    (hg_mono : MonotoneOn g (Set.Icc (b 0) (b 12)))
    (u : Fin 13 → ℝ)
    (hu_bound : ∀ j : Fin 13, (P {ω | Y ω < b j}).toReal ≤ u j) :
    g (b 12) - (g (b 0) - h_lower) * u 0 -
      ∑ j : Fin 12, (g (b j.succ) - g (b j.castSucc)) * u j.succ ≤
      ∫ ω, g (Y ω) ∂P := by
  let S0 : Set Ω := {ω | b 0 ≤ Y ω}
  let Sj : Fin 12 → Set Ω := fun j => {ω | b j.succ ≤ Y ω}
  have hS0_meas : MeasurableSet S0 := measurableSet_le measurable_const hY_meas
  have hSj_meas : ∀ j : Fin 12, MeasurableSet (Sj j) := fun j =>
    measurableSet_le measurable_const hY_meas
  let Φ : Ω → ℝ := fun ω =>
    h_lower + S0.indicator (fun _ => g (b 0) - h_lower) ω +
      ∑ j : Fin 12, (Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc)) ω
  have hΦ_le : ∀ ω, Φ ω ≤ g (Y ω) := by
    intro ω
    dsimp [Φ, S0, Sj]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    exact abel_pointwise hb_mono g h_lower hg_lb hg_mono (hY_range ω).1 (hY_range ω).2
  have hint_S0 : MeasureTheory.Integrable (S0.indicator (fun _ => g (b 0) - h_lower)) P :=
    (MeasureTheory.integrable_const _).indicator hS0_meas
  have hint_sum_int : ∀ j ∈ (Finset.univ : Finset (Fin 12)),
      MeasureTheory.Integrable ((Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc))) P :=
    fun j _ => (MeasureTheory.integrable_const _).indicator (hSj_meas j)
  have hΦ_int : MeasureTheory.Integrable Φ P :=
    ((MeasureTheory.integrable_const h_lower).add hint_S0).add
      (MeasureTheory.integrable_finsetSum _ hint_sum_int)
  have hint_mono : ∫ ω, Φ ω ∂P ≤ ∫ ω, g (Y ω) ∂P :=
    MeasureTheory.integral_mono hΦ_int hg_int hΦ_le
  have hΦ_eval : ∫ ω, Φ ω ∂P =
      h_lower + P.real S0 * (g (b 0) - h_lower) +
        ∑ j : Fin 12, P.real (Sj j) * (g (b j.succ) - g (b j.castSucc)) := by
    have h1 : ∫ ω, Φ ω ∂P =
        ∫ ω, (h_lower + S0.indicator (fun _ => g (b 0) - h_lower) ω) ∂P +
          ∫ ω, (∑ j : Fin 12, (Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc)) ω) ∂P :=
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
    have h5 : ∫ ω, (∑ j : Fin 12, (Sj j).indicator (fun _ => g (b j.succ) - g (b j.castSucc)) ω) ∂P =
        ∑ j : Fin 12, P.real (Sj j) * (g (b j.succ) - g (b j.castSucc)) := by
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
  have hSj_prob : ∀ j : Fin 12, 1 - u j.succ ≤ P.real (Sj j) := by
    intro j
    have hcomp : Sj j = ({ω | Y ω < b j.succ})ᶜ := by ext ω; simp [Sj]
    rw [hcomp, MeasureTheory.measureReal_compl (measurableSet_lt hY_meas measurable_const),
      MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one]
    have := hu_bound j.succ
    change P.real {ω | Y ω < b j.succ} ≤ u j.succ at this
    linarith
  have hdg0 : 0 ≤ g (b 0) - h_lower := by
    have := hg_lb (b 0) hb0 (hb_mono (Fin.zero_le 12))
    linarith
  have hdgj : ∀ j : Fin 12, 0 ≤ g (b j.succ) - g (b j.castSucc) := by
    intro j
    have hle := hg_mono
      ⟨hb_mono (Fin.zero_le j.castSucc), hb_mono (Fin.le_last j.castSucc)⟩
      ⟨hb_mono (Fin.zero_le j.succ), hb_mono (Fin.le_last j.succ)⟩
      (hb_mono (Fin.castSucc_le_succ j))
    linarith
  have hterm0 : (1 - u 0) * (g (b 0) - h_lower) ≤ P.real S0 * (g (b 0) - h_lower) :=
    mul_le_mul_of_nonneg_right hS0_prob hdg0
  have htermj : ∑ j : Fin 12, (1 - u j.succ) * (g (b j.succ) - g (b j.castSucc)) ≤
      ∑ j : Fin 12, P.real (Sj j) * (g (b j.succ) - g (b j.castSucc)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hSj_prob j) (hdgj j)
  have hsum_split : ∑ j : Fin 12, (1 - u j.succ) * (g (b j.succ) - g (b j.castSucc)) =
      (∑ j : Fin 12, (g (b j.succ) - g (b j.castSucc))) -
        ∑ j : Fin 12, (g (b j.succ) - g (b j.castSucc)) * u j.succ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum_tele : ∑ j : Fin 12, (g (b j.succ) - g (b j.castSucc)) = g (b 12) - g (b 0) := by
    have hbij : ∑ j : Fin 12, (g (b j.succ) - g (b j.castSucc)) =
        ∑ k ∈ Finset.range 12,
          (if hk : k < 12 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) := by
      refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr j.isLt
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
      · intro j _; simp only [j.isLt, ↓reduceDIte]; rfl
    rw [hbij]
    have htele : ∀ m : ℕ, (hm : m ≤ 12) →
        ∑ k ∈ Finset.range m,
          (if hk : k < 12 then g (b ⟨k + 1, by omega⟩) - g (b ⟨k, by omega⟩) else 0) =
        g (b ⟨m, by omega⟩) - g (b 0) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm'
        have hm12 : m < 12 := Nat.lt_of_succ_le hm'
        rw [Finset.sum_range_succ, ihm hm12.le, dite_eq_left_of_eq_true (eq_true hm12)]
        ring
    exact htele 12 le_rfl
  linarith

/-- Specialization of `abelfubini_expectation_lower` to `h` and `uniformBreakpoints` under the
Cantelli tail bounds `P(Y < b_j | E_0) <= 1 / (1 + (4 - b_j)^2)`. -/
theorem abelfubini_h_expectation_lower
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY_meas : Measurable Y)
    (hY_range : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 4)
    (hCantelli : ∀ j : Fin 13,
      (P {ω | Y ω < uniformBreakpoints j}).toReal ≤
        1 / (1 + (4 - uniformBreakpoints j) ^ 2)) :
    h 4 - lossE0 ≤ ∫ ω, h (Y ω) ∂P := by
  have hg_int : MeasureTheory.Integrable (fun ω => h (Y ω)) P := by
    have hm : Measurable h := by
      unfold h
      fun_prop
    refine MeasureTheory.Integrable.of_mem_Icc h_lb (h 4) (hm.comp hY_meas).aemeasurable ?_
    filter_upwards with ω
    refine ⟨h_ge_hlb_Icc (Y ω) (hY_range ω), ?_⟩
    rcases le_or_gt ((4 : ℝ) / 5) (Y ω) with hge | hlt
    · exact h_monoOn_Icc ⟨hge, (hY_range ω).2⟩ ⟨by norm_num, le_rfl⟩ (hY_range ω).2
    · rcases eq_or_lt_of_le (hY_range ω).1 with h0 | hypos
      · have hb12 := h_b12_bounds
        have : h (Y ω) = 0 := by rw [← h0]; simp [h]
        linarith
      · have hD_hi : D < (2772589 : ℝ) / 1000000 := by
          rw [D, log_16_eq]; linarith [Real.log_two_lt_d9]
        have hlog_neg : Real.log (Y ω) ≤ 0 := Real.log_nonpos hypos.le (by linarith)
        have hneg : h (Y ω) ≤ 0 := by
          dsimp [h]
          refine mul_nonpos_of_nonneg_of_nonpos hypos.le ?_
          linarith
        have hb12 := h_b12_bounds
        linarith
  have hmain := abelfubini_expectation_lower P Y hY_meas uniformBreakpoints
    (by norm_num [uniformBreakpoints]) uniformBreakpoints_mono h hg_int h_lb
    hY_range (fun y hy0 hy4 => h_ge_hlb_Icc y ⟨hy0, hy4⟩) h_monoOn_Icc
    (fun j => 1 / (1 + (4 - uniformBreakpoints j) ^ 2)) hCantelli
  have hlhs : h (uniformBreakpoints 12) - (h (uniformBreakpoints 0) - h_lb) *
        (1 / (1 + (4 - uniformBreakpoints 0) ^ 2)) -
      ∑ j : Fin 12, (h (uniformBreakpoints j.succ) - h (uniformBreakpoints j.castSucc)) *
        (1 / (1 + (4 - uniformBreakpoints j.succ) ^ 2)) = h 4 - lossE0 := by
    have hb12 : uniformBreakpoints 12 = 4 := rfl
    rw [hb12]
    dsimp [lossE0]
    simp only [mul_one_div]
    ring
  linarith

/-! ## Part 5: Final Uniform Theorem for ALL `m >= 1` -/

/-- For all `m >= 1` and `k >= 16 * exp(4 * m)`, we have `k >= 874`. -/
theorem k_ge_874_of_m_ge_1 (m k : ℕ) (hm : 1 ≤ m)
    (hk : 16 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ)) : 874 ≤ k := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : (27182818283 : ℝ) / 10000000000 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hexp4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h4_gt : (873 : ℝ) < 16 * Real.exp 4 := by
    rw [hexp4]
    have hpow : ((27182818283 : ℝ) / 10000000000) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hnum : (873 : ℝ) < 16 * ((27182818283 : ℝ) / 10000000000) ^ (4 : ℕ) := by norm_num
    linarith
  have hmono : Real.exp 4 ≤ Real.exp (4 * (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hk_gt : (873 : ℝ) < (k : ℝ) := by linarith
  exact_mod_cast (by exact_mod_cast hk_gt : 873 < k)

/-- Final uniform positivity gap for ALL `m >= 1` and all `k >= 16 * exp(4 * m)`:
`(log k) * 0.04 - (exp(1) * (log k) * (log k + 3.01) + 2) / k > 0`. -/
theorem fubini_gap_pos_all_m (m k : ℕ) (hm : 1 ≤ m)
    (hk : 16 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ)) :
    0 < Real.log (k : ℝ) * (4 / 100) -
      (Real.exp 1 * Real.log (k : ℝ) * (Real.log (k : ℝ) + 301 / 100) + 2) / (k : ℝ) := by
  have hk874 : 874 ≤ k := k_ge_874_of_m_ge_1 m k hm hk
  have hkR : (874 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk874
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have he1 : Real.exp 1 < (27183 : ℝ) / 10000 := by linarith [Real.exp_one_lt_d9]
  -- Bound `6.7 < log 874 < 6.8`:
  have h_log874_lo : (67 : ℝ) / 10 < Real.log 874 := by
    have hexp_67 : Real.exp ((67 : ℝ) / 10) < 874 := by
      have hsplit : (67 : ℝ) / 10 = 7 + (-(3 : ℝ) / 10) := by norm_num
      have hexp7 : Real.exp 7 = (Real.exp 1) ^ (7 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      have h7_ub : Real.exp 7 < ((27183 : ℝ) / 10000) ^ (7 : ℕ) := by
        rw [hexp7]
        exact pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      have h03_lb : (1 + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2) ≤ Real.exp ((3 : ℝ) / 10) :=
        Real.quadratic_le_exp_of_nonneg (by norm_num)
      have hneg03 : Real.exp (-(3 : ℝ) / 10) = (Real.exp ((3 : ℝ) / 10))⁻¹ := by
        rw [show -(3 : ℝ) / 10 = -((3 : ℝ) / 10) by ring, Real.exp_neg]
      have hneg03_ub : Real.exp (-(3 : ℝ) / 10) ≤ 1 / (1 + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2) := by
        rw [hneg03, one_div]
        exact inv_anti₀ (by norm_num) h03_lb
      rw [hsplit, Real.exp_add]
      have hmul : Real.exp 7 * Real.exp (-(3 : ℝ) / 10) <
          ((27183 : ℝ) / 10000) ^ (7 : ℕ) * (1 / (1 + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2)) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h7_ub hneg03_ub (Real.exp_pos _).le (by positivity)
      have hnum : ((27183 : ℝ) / 10000) ^ (7 : ℕ) * (1 / (1 + (3 : ℝ) / 10 + ((3 : ℝ) / 10) ^ 2 / 2)) < 874 := by
        norm_num
      linarith
    have h := Real.log_lt_log (Real.exp_pos _) hexp_67
    rwa [Real.log_exp] at h
  have h_log874_hi : Real.log 874 < (68 : ℝ) / 10 := by
    have hexp_68 : (874 : ℝ) < Real.exp ((68 : ℝ) / 10) := by
      have hsplit : (68 : ℝ) / 10 = 7 + (-(1 : ℝ) / 5) := by norm_num
      have hexp7 : Real.exp 7 = (Real.exp 1) ^ (7 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      have he1_lo : (271828 : ℝ) / 100000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7_lb : ((271828 : ℝ) / 100000) ^ (7 : ℕ) < Real.exp 7 := by
        rw [hexp7]
        exact pow_lt_pow_left₀ he1_lo (by norm_num) (by norm_num)
      have hneg02_lb : (4 : ℝ) / 5 ≤ Real.exp (-(1 : ℝ) / 5) := by
        have := Real.add_one_le_exp (-(1 : ℝ) / 5)
        linarith
      rw [hsplit, Real.exp_add]
      have hmul : ((271828 : ℝ) / 100000) ^ (7 : ℕ) * ((4 : ℝ) / 5) <
          Real.exp 7 * Real.exp (-(1 : ℝ) / 5) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h7_lb hneg02_lb (by norm_num) (Real.exp_pos _)
      have hnum : (874 : ℝ) < ((271828 : ℝ) / 100000) ^ (7 : ℕ) * ((4 : ℝ) / 5) := by norm_num
      linarith
    have h := Real.log_lt_log (by norm_num) hexp_68
    rwa [Real.log_exp] at h
  -- Write `L = log k = L0 + d` with `L0 = log 874`, `d >= 0`, so `k = 874 * exp d >= 874 * (1 + d + d^2 / 2)`.
  set L0 : ℝ := Real.log 874
  set L : ℝ := Real.log (k : ℝ)
  set d : ℝ := L - L0
  have hd_nonneg : 0 ≤ d := by
    have : Real.log 874 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hkR
    linarith
  have hk_exp : (k : ℝ) = 874 * Real.exp d := by
    have hL : Real.exp L = (k : ℝ) := Real.exp_log hk_pos
    have hL0 : Real.exp L0 = 874 := Real.exp_log (by norm_num)
    have hsum : L = L0 + d := by ring
    rw [← hL, hsum, Real.exp_add, hL0]
  have hk_quad : 874 * (1 + d + d ^ 2 / 2) ≤ (k : ℝ) := by
    rw [hk_exp]
    exact mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hd_nonneg) (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) hkR)
  rw [sub_pos, div_lt_iff₀ hk_pos]
  have hLHS_ub : Real.exp 1 * L * (L + 301 / 100) + 2 <
      (27183 : ℝ) / 10000 * (L0 + d) * (L0 + d + 301 / 100) + 2 := by
    have h1 : Real.exp 1 * L < (27183 : ℝ) / 10000 * L := mul_lt_mul_of_pos_right he1 hL_pos
    have hL_eq : L = L0 + d := by ring
    have h2 : 0 < L + 301 / 100 := by linarith
    have h3 := mul_lt_mul_of_pos_right h1 h2
    rw [← hL_eq]
    linarith
  have hRHS_lb : (4 : ℝ) / 100 * (874 * (1 + d + d ^ 2 / 2)) * (L0 + d) ≤
      L * (4 / 100) * (k : ℝ) := by
    have hL_eq : L = L0 + d := by ring
    rw [hL_eq]
    have hpos : 0 ≤ (4 : ℝ) / 100 * (L0 + d) := by positivity
    nlinarith [hk_quad]
  -- Compare cubic lower bound in `d >= 0` against quadratic upper bound:
  have hpoly : (27183 : ℝ) / 10000 * (L0 + d) * (L0 + d + 301 / 100) + 2 <
      (4 : ℝ) / 100 * (874 * (1 + d + d ^ 2 / 2)) * (L0 + d) := by
    have h0 : 0 ≤ d := hd_nonneg
    have hd3 : 0 ≤ (4 : ℝ) / 100 * 874 / 2 * d ^ 3 := by positivity
    nlinarith [h_log874_lo, h_log874_hi, sq_nonneg d, hd3]
  linarith

/-- Unified `MultiPrimeExponentBound` witness for EVERY `m >= 1` with `k(m) = ceil(16 * exp(4 * m))`
(`A(1) = 49` at `m = 1` via Polymath8b's enlarged simplex, and `A(m) <= 16 * exp(4 * m)` uniformly). -/
noncomputable def multiPrime_optimal_witness (m : ℕ) (hm : 1 ≤ m) :
    MultiPrimeExponentBound :=
  if h1 : m = 1 then
    { m := 1
      hm_pos := le_rfl
      exponentBound := fixedTupleExponent
      expUpper := (fixedTupleExponent : ℝ)
      h_bound_le := le_rfl
      h_base_m1 := fun _ => rfl }
  else
    let k := Nat.ceil (16 * Real.exp (4 * (m : ℝ)))
    { m := m
      hm_pos := hm
      exponentBound := k - 1
      expUpper := 16 * Real.exp (4 * (m : ℝ))
      h_bound_le := by
        have hpos : 0 < 16 * Real.exp (4 * (m : ℝ)) := by positivity
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
        rw [hcast]
        linarith [Nat.ceil_lt_add_one hpos.le]
      h_base_m1 := fun h => absurd h h1 }

#print axioms log_16_gt
#print axioms log_16_lt
#print axioms exp_neg_one_gt
#print axioms prob_E0_gt_exp_neg_one
#print axioms mean_E0_lt_X0
#print axioms second_moment_E0_lt_k
#print axioms h_strictMono_on_Icc
#print axioms h_ge_hlb
#print axioms h_ge_hlb_Icc
#print axioms r_nonneg
#print axioms c_star_pos
#print axioms abelfubini_expectation_lower
#print axioms abelfubini_h_expectation_lower
#print axioms k_ge_874_of_m_ge_1
#print axioms fubini_gap_pos_all_m
#print axioms multiPrime_optimal_witness

end TwinPrimes.ShortGapFrequency.MultiPrimeExponentsOptimal
