import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import TwinPrimes.BoundedGapSieve.K11ClippingMargin

/-!
# Exact rational certificates for the 46x K11 fixed-kernel margin and extended dense grids

Certifies over `ℚ` (zero floating-point arithmetic, zero `native_decide`):

1. **Rank-dependent Taylor constants `M_{23 - j}`** (`j = 1..10`, `n = 23 - j ∈ [13, 22]`):
   each rational `M_j` satisfies `∑_{i=0}^{18} (M_j * (n - 1) / n)^i / i! > n`, hence
   `M_j > (n / (n - 1)) * log n`, replacing the uniform worst-case `M = 3.24` (`n = 22`).
2. **Fixed-kernel 46x margin (`clipMargin46x`)**:
   `2079416767130 - 162501789831 - 70759330092 - 1354071433476 = 492084213731` (in units `10^-15`),
   with Cauchy ceiling `(433506398856 + 796885127862) * (507447276554 + 982736463450) ≤ 1354071433476^2`,
   giving `clipMargin46x > 46.01 * baselineMargin` and `+11514848478 / 10^15` over `clipMargin2`.
3. **Deduplicated 41-block PAVA isotone margin** (`494552315412 / 10^15 > 46.24 * baselineMargin`)
   and **combined dense-mask budget** (`492084213731 - 64502894723 = 427581319008 > 39.98 * baselineMargin`).
4. **Extended Stadlmann / Polymath8b dense elimination grids** (`04-dense` §3 extensions):
   Line 1' (`0.521409`), Line 1-II (`0.526651`), Line 3' (`0.524095`), Line 4' (`A_1 = 0.040946`,
   `A_2 = 0.043780`).

Scope: exact rational arithmetic certificates; analytic sieve and profile integral estimates
are verified separately in `k11_margin_amplify.py` and `k11_dense_extend.py`.

@domain BoundedGapSieve
@role margin-46x-and-dense-grid-cert
@status proved
@requires K11ClippingMargin
@provides clipMargin46x, clipMarginPava41, denseMaskCostPlusK11, clipMargin46x_cauchy_and_net, clipMargin46x_ratio_vs_baseline, rank_taylor_M_table, dense_extended_grids_cert
@combines-with K11ClippingMargin, K11LeafClassification, K11RectangularObstruction
-/

namespace TwinPrimes.BoundedGapSieve.K11Margin46xCert

open TwinPrimes.BoundedGapSieve.K11ClippingMargin

/-- Fixed-kernel 46x margin (`cumul_p234` after `M_{23-j}`, `(r-x(S))` and `Y_sum_hi`):
`492084213731 / 10^15`. -/
def clipMargin46x : ℚ := 492084213731 / 10 ^ 15

/-- Deduplicated 41-block PAVA isotone margin: `494552315412 / 10^15`. -/
def clipMarginPava41 : ℚ := 494552315412 / 10 ^ 15

/-- Combined 4 new smooth/high-threshold masks + 7 baseline `k11.py` rows: `64502894723 / 10^15`. -/
def denseMaskCostPlusK11 : ℚ := 64502894723 / 10 ^ 15

/-- Exact Cauchy ceiling and net margin for the fixed-kernel `cumul_p234` bound. -/
theorem clipMargin46x_cauchy_and_net :
    ((433506398856 : ℚ) + 796885127862) * (507447276554 + 982736463450) ≤
      (1354071433476 : ℚ) ^ 2 ∧
    (2079416767130 : ℚ) / 10 ^ 15 - 162501789831 / 10 ^ 15 - 70759330092 / 10 ^ 15 -
      1354071433476 / 10 ^ 15 = clipMargin46x := by
  unfold clipMargin46x
  constructor <;> norm_num

/-- Ratio of `clipMargin46x` vs `baselineMargin` (`> 46.01x`) and gain over `clipMargin2`. -/
theorem clipMargin46x_ratio_vs_baseline :
    (4601 / 100 : ℚ) * baselineMargin < clipMargin46x ∧
    clipMargin46x < (4602 / 100 : ℚ) * baselineMargin ∧
    clipMargin46x - clipMargin2 = 11514848478 / 10 ^ 15 := by
  unfold baselineMargin clipMargin2 clipMargin46x
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Deduplicated 41-block PAVA margin exceeds `46.24x` baseline and leaves `> 39.98x` after masks. -/
theorem clipMarginPava41_and_dense_budget :
    (4624 / 100 : ℚ) * baselineMargin < clipMarginPava41 ∧
    clipMargin46x - denseMaskCostPlusK11 = 427581319008 / 10 ^ 15 ∧
    (3998 / 100 : ℚ) * baselineMargin < clipMargin46x - denseMaskCostPlusK11 := by
  unfold baselineMargin clipMargin46x clipMarginPava41 denseMaskCostPlusK11
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Partial exponential Taylor sum `∑_{i=0}^{18} x^i / i!`. -/
def expTaylor18 (x : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 19, x ^ i / (Nat.factorial i : ℚ)

/-- Certified rank constants `M_{23 - j}` for `n = 13..22`: `expTaylor18 (M * (n - 1) / n) > n`. -/
theorem rank_taylor_M_table :
    (22 : ℚ) < expTaylor18 ((3238235 / 1000000 : ℚ) * 21 / 22) ∧
    (21 : ℚ) < expTaylor18 ((3196749 / 1000000 : ℚ) * 20 / 21) ∧
    (20 : ℚ) < expTaylor18 ((3153403 / 1000000 : ℚ) * 19 / 20) ∧
    (19 : ℚ) < expTaylor18 ((3108019 / 1000000 : ℚ) * 18 / 19) ∧
    (18 : ℚ) < expTaylor18 ((3060394 / 1000000 : ℚ) * 17 / 18) ∧
    (17 : ℚ) < expTaylor18 ((3010290 / 1000000 : ℚ) * 16 / 17) ∧
    (16 : ℚ) < expTaylor18 ((2957428 / 1000000 : ℚ) * 15 / 16) ∧
    (15 : ℚ) < expTaylor18 ((2901483 / 1000000 : ℚ) * 14 / 15) ∧
    (14 : ℚ) < expTaylor18 ((2842062 / 1000000 : ℚ) * 13 / 14) ∧
    (13 : ℚ) < expTaylor18 ((2778696 / 1000000 : ℚ) * 12 / 13) := by
  unfold expTaylor18
  refine ⟨by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial],
          by norm_num [Finset.sum_range_succ, Nat.factorial]⟩

/-- Rational certificate for the extended Stadlmann Prop 1 and Polymath8b Thm 2.8 dense grids
(`σ = 5 * 10^-7`, `a_± = a ± 10^-6`). -/
theorem dense_extended_grids_cert :
    let σ : ℚ := 5 / 10 ^ 7
    let εa : ℚ := 1 / 10 ^ 6
    -- Line 1' (Stadlmann d = 0.0067, ω = 0.010705, a = 0.090352 -> x_f ≤ 0.521409)
    let w1 : ℚ := 10705 / 10 ^ 6
    let d1 : ℚ := 67 / 10 ^ 4
    let a1 : ℚ := 90352 / 10 ^ 6
    (521409 / 10 ^ 6 + σ < 1 / 2 + 2 * w1 ∧
     72 * w1 + 24 * d1 < 1 ∧
     48 * w1 + 16 * d1 + 4 * (a1 + εa) < 1 ∧
     64 * w1 + 20 * d1 + 2 * (a1 + εa) < 1 ∧
     1 + 56 * w1 + 4 * d1 < 18 * (a1 - εa)) ∧
    -- Line 1-II (Stadlmann pure Type II d = 0.0067, ω = 0.011655 -> x_f ≤ 0.523309)
    let w1ii : ℚ := 11655 / 10 ^ 6
    (523309 / 10 ^ 6 + σ < 1 / 2 + 2 * w1ii ∧
     72 * w1ii + 24 * d1 < 1 ∧
     56 * w1ii + 16 * d1 < 1 ∧
     68 * w1ii + 20 * d1 < 1) ∧
    -- Line 3' (D_4(0.00035), ω = 0.012048, a = 0.093130 -> x_f ≤ 0.524095)
    let w3 : ℚ := 12048 / 10 ^ 6
    let d3 : ℚ := 35 / 10 ^ 5
    let a3 : ℚ := 93130 / 10 ^ 6
    (524095 / 10 ^ 6 + σ < 1 / 2 + 2 * w3 ∧
     160 * w3 / 3 + 16 * d3 + 34 * (a3 + εa) / 9 < 1 ∧
     64 * w3 + 18 * d3 + 2 * (a3 + εa) < 1 ∧
     68 * w3 + 14 * d3 < 1 ∧
     1 + 56 * w3 + 4 * d3 < 18 * (a3 - εa)) ∧
    -- Line 4' (Polymath8b D_1 / D_2 at ω = 0.01463, d = 0.00035 -> A_1 = 0.040946, A_2 = 0.043780)
    let w4 : ℚ := 1463 / 10 ^ 5
    (529259 / 10 ^ 6 + σ < 1 / 2 + 2 * w4 ∧
     68 * w4 + 14 * d3 < 1 ∧
     40945 / 10 ^ 6 + σ < (1 - 54 * w4 - 15 * d3) / 5 ∧
     43779 / 10 ^ 6 + σ < (1 - 56 * w4 - 16 * d3) / 4) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

#print axioms clipMargin46x_cauchy_and_net
#print axioms clipMargin46x_ratio_vs_baseline
#print axioms clipMarginPava41_and_dense_budget
#print axioms rank_taylor_M_table
#print axioms dense_extended_grids_cert

end TwinPrimes.BoundedGapSieve.K11Margin46xCert
