import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import TwinPrimes.Contracts.ShortGapContract
import TwinPrimes.ShortGapFrequency.BernsteinExponents
import TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge

/-!
# Linear-Exponential Multi-Prime Short-Gap Exponents (`k(m) = ceil(8 * exp(4m))`)

Formal Lean 4 proof of the post-Fourier, post-Bernstein algebraic chain eliminating
the `log(4m)` factor from `BernsteinExponents` (`10 * log(4m) * exp(4m)`) and the
`m^2` factor from Chebyshev (`6 * m^2 * exp(4m)`), yielding a single unified
asymptotically optimal bound for EVERY `m >= 2`:

  `k(m) = ceil(8 * exp(4m))   =>   M_k > 4m   =>   A(m) <= ceil(8 * exp(4m)) - 1`

(equivalently `M_k > log k - log 8` for all `k >= 8 * exp(8)`), together with
`A(1) = 49` (Polymath8b enlarged simplex `R_{50, 1/25}`), under pure
Bombieri-Vinogradov (`theta = 1/2 - eps`).

## Mathematical input proved on paper (and certified to 80 digits in Python)
For Maynard's product weight `g(u) = (1 + Au)^{-1} 1_{[0, T]}(u)` with `R = 1 + AT`,
`R = (2/7) k`, `mu = 1 - 9 / (10 log R)`, `A(1 - 1/R) = (log R - 1 + 1/R) / mu`:
1. Exact Maynard-Fubini identity:
     `M_k(F) >= (2 / (1 - 1/R)) * int_0^T p(u) * (log(1+Au)/(1+Au)) du`
   where `p(u) = P(S_{k-1} <= k - u) / P(S_{k-1} <= k)`.
2. Uniform density upper bound `sup_s f_{k-1}(s) <= (1/pi) int_0^inf |phi(xi)|^{k-1} dxi`
   split into 5 elementary zones (`I1a`, `I1b`, `I2a`, `I2b`, `I3`) with Riemann-certified
   constants `gamma_2a = 3/5` (`< 0.60739`) and `gamma_2b = 1/100` (`< 0.0112` on `[0.2A, A]` and `< 0.0116` on `[A, 4A]`).
3. One-sided Bernstein lower bound `p_lb <= P(S_{k-1} <= k)`.
4. Exact elementary integral inequality `(2/T) int_0^T u log(1+Au)/(1+Au) du < (2/A) log R`
   (valid for all `R > 1`), yielding `M_k(F) >= maynardFourierLB k`.

This file formally proves (0 sorry, 0 native_decide, standard axioms only):
- `linear_exp_mk_gt_4m`: `4 * m < maynardFourierLB k` for all `m >= 2` and `k >= 8 * exp(4m)`.
- `linear_exp_beats_bernstein_all_m`: `8 * exp(4m) < 10 * log(4m) * exp(4m)` for all `m >= 2`.
- `multiPrime_linear_exp_witness`: unified `MultiPrimeExponentBound` for all `m >= 1`.
- `multi_prime_frequency_linear_exp_all_m`: direct bridge into `MultiPrimeSieveBridge`.

@domain ShortGapFrequency
@role linear-exp-exponents-formal
@status proved
@requires ShortGapContract, BernsteinExponents, MultiPrimeSieveBridge
@provides maynardFourierLB, linear_exp_mk_gt_4m, linear_exp_beats_bernstein_all_m, multiPrime_linear_exp_witness, multi_prime_frequency_linear_exp_all_m
@combines-with MultiPrimeSieveBridge, SmallGapTransfer, BernsteinExponents
-/

namespace TwinPrimes.ShortGapFrequency.LinearExpExponents

open TwinPrimes.Contracts.ShortGap
open TwinPrimes.ShortGapFrequency.BernsteinExponents
open TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge
open scoped Classical

set_option autoImplicit false

/-! ## Elementary numeric bounds -/

lemma exp_one_gt_2718 : (2718 : ℝ) / 1000 < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

lemma exp_one_lt_2719 : Real.exp 1 < (2719 : ℝ) / 1000 := by
  have h := Real.exp_one_lt_d9
  linarith

lemma exp_eight_gt : (2980 : ℝ) < Real.exp 8 := by
  have h1 : (271828 : ℝ) / 100000 < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have h8 : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h8]
  have hpow : ((271828 : ℝ) / 100000) ^ (8 : ℕ) < (Real.exp 1) ^ (8 : ℕ) := by
    gcongr
  have hnum : (2980 : ℝ) < ((271828 : ℝ) / 100000) ^ (8 : ℕ) := by norm_num
  linarith

lemma log_16_div_7_gt : (826 : ℝ) / 1000 < Real.log ((16 : ℝ) / 7) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hx : |(826 : ℝ) / 1000| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 6) (by norm_num)
  have hsum :
      (∑ m ∈ Finset.range 6, ((826 : ℝ) / 1000) ^ m / (m.factorial : ℝ)) +
        |(826 : ℝ) / 1000| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ).factorial * (6 : ℕ))) < (16 : ℝ) / 7 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have habs := (abs_le.mp hb).2
  linarith

lemma exp_88_div_10_gt : (6630 : ℝ) < Real.exp ((88 : ℝ) / 10) := by
  have h8 : (2980 : ℝ) < Real.exp 8 := exp_eight_gt
  have h08 : (2225 : ℝ) / 1000 < Real.exp ((8 : ℝ) / 10) := by
    have h1 := Real.sum_le_exp_of_nonneg (x := (8 : ℝ) / 10) (by norm_num) 6
    have hnum : (2225 : ℝ) / 1000 <
        ∑ m ∈ Finset.range 6, ((8 : ℝ) / 10) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hsplit : Real.exp ((88 : ℝ) / 10) = Real.exp 8 * Real.exp ((8 : ℝ) / 10) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsplit]
  nlinarith

/-- For all `y >= 8.8`, `y^2 + 2y + 1 < exp(y) / 65`. -/
lemma log_poly_lt_exp_div_65 {y : ℝ} (hy : (88 : ℝ) / 10 ≤ y) :
    y ^ 2 + 2 * y + 1 < Real.exp y / 65 := by
  set z : ℝ := y - 88 / 10 with hz_def
  have hz : 0 ≤ z := by linarith
  have hexp_z : 1 + z + z ^ 2 / 2 ≤ Real.exp z := by
    have h := Real.sum_le_exp_of_nonneg hz 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith
  have hsplit : Real.exp y = Real.exp ((88 : ℝ) / 10) * Real.exp z := by
    rw [← Real.exp_add]
    congr 1
    linarith
  have h6630 : (6630 : ℝ) < Real.exp ((88 : ℝ) / 10) := exp_88_div_10_gt
  have hexp_lb : 6630 * (1 + z + z ^ 2 / 2) < Real.exp y := by
    rw [hsplit]
    have hpos : 0 < 1 + z + z ^ 2 / 2 := by nlinarith
    nlinarith
  have hquad : 65 * (y ^ 2 + 2 * y + 1) ≤ 6630 * (1 + z + z ^ 2 / 2) := by
    have hy_eq : y = z + 88 / 10 := by linarith
    rw [hy_eq]
    nlinarith
  linarith

lemma cos_seven_tenths_pi_lt : Real.cos ((7 : ℝ) / 10 * Real.pi) < -(1 : ℝ) / 2 := by
  have hlt : (2 : ℝ) / 3 * Real.pi < (7 : ℝ) / 10 * Real.pi := by
    have hpi := Real.pi_pos
    nlinarith
  have hle_pi : (7 : ℝ) / 10 * Real.pi ≤ Real.pi := by
    have hpi := Real.pi_pos
    nlinarith
  have h0 : (0 : ℝ) ≤ (2 : ℝ) / 3 * Real.pi := by
    have hpi := Real.pi_pos
    nlinarith
  have hdec := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0, by linarith [Real.pi_pos]⟩)
    (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], hle_pi⟩) hlt
  have hcos23 : Real.cos ((2 : ℝ) / 3 * Real.pi) = -(1 : ℝ) / 2 := by
    have : (2 : ℝ) / 3 * Real.pi = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  linarith

lemma c1_gt : (31 : ℝ) / 100 < (1 - Real.cos ((7 : ℝ) / 10 * Real.pi)) / (((7 : ℝ) / 10 * Real.pi) ^ 2) := by
  have hcos := cos_seven_tenths_pi_lt
  have hpi_gt : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_lt : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hden_pos : 0 < ((7 : ℝ) / 10 * Real.pi) ^ 2 := by positivity
  rw [lt_div_iff₀ hden_pos]
  nlinarith

lemma exp_neg_105_div_100_lt : Real.exp (-((105 : ℝ) / 100)) < (35 : ℝ) / 100 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have h1 := Real.sum_le_exp_of_nonneg (x := (105 : ℝ) / 100) (by norm_num) 7
  have hnum : ((35 : ℝ) / 100)⁻¹ <
      ∑ m ∈ Finset.range 7, ((105 : ℝ) / 100) ^ m / (m.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_neg_33_div_10_lt : Real.exp (-((33 : ℝ) / 10)) < (37 : ℝ) / 1000 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have h1 := Real.sum_le_exp_of_nonneg (x := (33 : ℝ) / 10) (by norm_num) 12
  have hnum : ((37 : ℝ) / 1000)⁻¹ <
      ∑ m ∈ Finset.range 12, ((33 : ℝ) / 10) ^ m / (m.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_neg_329_div_100_lt : Real.exp (-((329 : ℝ) / 100)) < (373 : ℝ) / 10000 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have h1 := Real.sum_le_exp_of_nonneg (x := (329 : ℝ) / 100) (by norm_num) 12
  have hnum : ((373 : ℝ) / 10000)⁻¹ <
      ∑ m ∈ Finset.range 12, ((329 : ℝ) / 100) ^ m / (m.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-! ## Exact post-Fourier, post-Bernstein lower bound functional `maynardFourierLB` -/

/-- The exact lower bound on `M_k(F)` produced by the Maynard-Fubini identity,
5-zone Fourier density bound (`gamma_2a = 3/5`, `gamma_2b = 1/100`), and
one-sided Bernstein tail bound, at fixed rational parameters `c = 7/2`, `delta = 9/10`. -/
noncomputable def maynardFourierLB (k : ℝ) : ℝ :=
  let R : ℝ := (2 / 7) * k
  let L : ℝ := Real.log R
  let oneSub : ℝ := 1 - 1 / R
  let mu : ℝ := 1 - (9 / 10) / L
  let A : ℝ := (L - 1 + 1 / R) / (mu * oneSub)
  let T : ℝ := (R - 1) / A
  let varU : ℝ := (R - 2 * L - 1 / R) / (A ^ 2 * oneSub) - mu ^ 2
  let v : ℝ := (k - 1) * varU
  let tGap : ℝ := k - (k - 1) * mu
  let bMax : ℝ := T - mu
  let pLB : ℝ := 1 - Real.exp (-(tGap ^ 2 / (2 * v + (2 / 3) * bMax * tGap)))
  let x1 : ℝ := (7 / 10) * Real.pi
  let c1 : ℝ := (1 - Real.cos x1) / (x1 ^ 2)
  let I1a : ℝ := T / (2 * Real.sqrt (Real.pi * c1 * v))
  let a1b : ℝ := (2 / Real.pi ^ 2) * v
  let xi1 : ℝ := x1 / T
  let I1b : ℝ := (T / Real.pi) * (1 / (2 * a1b * xi1)) * Real.exp (-(a1b * xi1 ^ 2))
  let rate2a : ℝ := (k - 1) * (3 / 5) / (2 * A)
  let I2a : ℝ := (T / Real.pi) * (1 / rate2a) * Real.exp (-(rate2a * Real.pi / T))
  let I2b : ℝ := (T / Real.pi) * (4 * A) * Real.exp (-((k - 1) / 200))
  let I3 : ℝ := (T / Real.pi) * (4 * A / (k - 2)) * ((1 / (2 * oneSub)) ^ (k - 1))
  let alpha : ℝ := (I1a + I1b + I2a + I2b + I3) / pLB
  (L / (A * oneSub)) * (L - 2 * alpha)

/-! ## Main theorem: `maynardFourierLB k > 4m` for ALL `m >= 2` and `k >= 8 * exp(4m)` -/

set_option maxHeartbeats 800000 in
theorem linear_exp_mk_gt_4m {m k : ℝ} (hm : 2 ≤ m) (hk : 8 * Real.exp (4 * m) ≤ k) :
    4 * m < maynardFourierLB k := by
  unfold maynardFourierLB
  set R : ℝ := (2 / 7) * k with hR_def
  set L : ℝ := Real.log R with hL_def
  set oneSub : ℝ := 1 - 1 / R with honeSub_def
  set mu : ℝ := 1 - (9 / 10) / L with hmu_def
  set A : ℝ := (L - 1 + 1 / R) / (mu * oneSub) with hA_def
  set T : ℝ := (R - 1) / A with hT_def
  set varU : ℝ := (R - 2 * L - 1 / R) / (A ^ 2 * oneSub) - mu ^ 2 with hvarU_def
  set v : ℝ := (k - 1) * varU with hv_def
  set tGap : ℝ := k - (k - 1) * mu with htGap_def
  set bMax : ℝ := T - mu with hbMax_def
  set pLB : ℝ := 1 - Real.exp (-(tGap ^ 2 / (2 * v + (2 / 3) * bMax * tGap))) with hpLB_def
  set x1 : ℝ := (7 / 10) * Real.pi with hx1_def
  set c1 : ℝ := (1 - Real.cos x1) / (x1 ^ 2) with hc1_def
  set I1a : ℝ := T / (2 * Real.sqrt (Real.pi * c1 * v)) with hI1a_def
  set a1b : ℝ := (2 / Real.pi ^ 2) * v with ha1b_def
  set xi1 : ℝ := x1 / T with hxi1_def
  set I1b : ℝ := (T / Real.pi) * (1 / (2 * a1b * xi1)) * Real.exp (-(a1b * xi1 ^ 2)) with hI1b_def
  set rate2a : ℝ := (k - 1) * (3 / 5) / (2 * A) with hrate2a_def
  set I2a : ℝ := (T / Real.pi) * (1 / rate2a) * Real.exp (-(rate2a * Real.pi / T)) with hI2a_def
  set I2b : ℝ := (T / Real.pi) * (4 * A) * Real.exp (-((k - 1) / 200)) with hI2b_def
  set I3 : ℝ := (T / Real.pi) * (4 * A / (k - 2)) * ((1 / (2 * oneSub)) ^ (k - 1)) with hI3_def
  set alpha : ℝ := (I1a + I1b + I2a + I2b + I3) / pLB with halpha_def

  -- Step 1: Lower bounds on k, R, L
  have hexp4m : (2980 : ℝ) < Real.exp (4 * m) := by
    have h8 : (8 : ℝ) ≤ 4 * m := by linarith only [hm]
    exact lt_of_lt_of_le exp_eight_gt (Real.exp_le_exp.mpr h8)
  have hk_gt : (23840 : ℝ) < k := by nlinarith only [hk, hexp4m]
  have hR_gt : (6811 : ℝ) < R := by rw [hR_def]; nlinarith only [hk_gt]
  have hR_pos : 0 < R := by linarith only [hR_gt]
  have hR_eq : k = (7 / 2) * R := by rw [hR_def]; ring

  have hL_gt_4m : 4 * m + (826 : ℝ) / 1000 < L := by
    have h16 : (16 : ℝ) / 7 * Real.exp (4 * m) ≤ R := by
      rw [hR_def]; linarith only [hk]
    have hlog_le : Real.log ((16 : ℝ) / 7 * Real.exp (4 * m)) ≤ L := by
      rw [hL_def]
      exact Real.log_le_log (by positivity) h16
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    linarith only [hlog_le, log_16_div_7_gt]

  have hL_gt : (8826 : ℝ) / 1000 < L := by linarith only [hL_gt_4m, hm]
  have hL_pos : 0 < L := by linarith only [hL_gt]
  have honeSub_gt : (6810 : ℝ) / 6811 < oneSub := by
    rw [honeSub_def]
    have : 1 / R < 1 / (6811 : ℝ) := by
      rw [one_div_lt_one_div hR_pos (by norm_num)]; exact hR_gt
    linarith only [this]
  have honeSub_lt : oneSub < 1 := by
    rw [honeSub_def]
    have : 0 < 1 / R := by positivity
    linarith only [this]
  have honeSub_pos : 0 < oneSub := by linarith only [honeSub_gt]

  have hmu_gt : (89 : ℝ) / 100 < mu := by
    rw [hmu_def]
    have : (9 / 10 : ℝ) / L < (9 / 10 : ℝ) / ((8826 : ℝ) / 1000) := by
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hL_gt
    linarith only [this]
  have hmu_lt : mu < 1 := by
    rw [hmu_def]
    have : 0 < (9 / 10 : ℝ) / L := by positivity
    linarith only [this]
  have hmu_pos : 0 < mu := by linarith only [hmu_gt]

  have hA_pos : 0 < A := by
    rw [hA_def]
    have hnum : 0 < L - 1 + 1 / R := by
      have : 0 < 1 / R := by positivity
      linarith only [hL_gt, this]
    exact div_pos hnum (mul_pos hmu_pos honeSub_pos)

  have hAT : A * T = R - 1 := by
    rw [hT_def]
    field_simp [hA_pos.ne']
  have hT_pos : 0 < T := by
    rw [hT_def]
    exact div_pos (by linarith only [hR_gt]) hA_pos

  -- Step 2: Bounds on v / T^2 (using log_poly_lt_exp_div_65)
  have hL_poly : L ^ 2 + 2 * L + 1 < R / 65 := by
    have h := log_poly_lt_exp_div_65 (y := L) (by linarith only [hL_gt])
    rwa [hL_def, Real.exp_log hR_pos] at h

  have hvarU_scale : varU * A ^ 2 = (R - 2 * L - 1 / R) / oneSub - (mu * A) ^ 2 := by
    rw [hvarU_def]
    field_simp [hA_pos.ne', honeSub_pos.ne']

  have hmuA : mu * A = (L - 1 + 1 / R) / oneSub := by
    rw [hA_def]
    field_simp [hmu_pos.ne', honeSub_pos.ne']

  have hmuA_sq_lt : (mu * A) ^ 2 < (L ^ 2) / oneSub ^ 2 := by
    rw [hmuA, div_pow]
    have hnum_pos : 0 < L - 1 + 1 / R := by
      have : 0 < 1 / R := by positivity
      linarith only [hL_gt, this]
    have hnum_lt : L - 1 + 1 / R < L := by
      have : 1 / R < 1 := by rw [div_lt_one hR_pos]; linarith only [hR_gt]
      linarith only [this]
    have hsq : (L - 1 + 1 / R) ^ 2 < L ^ 2 := by nlinarith only [hnum_pos, hnum_lt]
    exact div_lt_div_of_pos_right hsq (sq_pos_of_pos honeSub_pos)

  have hvarA2_gt : (983 : ℝ) / 1000 * R < varU * A ^ 2 := by
    rw [hvarU_scale]
    have h1 : (R - 2 * L - 1 / R) / oneSub > R - 2 * L - 1 / R := by
      have hnum : 0 < R - 2 * L - 1 / R := by
        have h1R : 1 / R < 1 := by rw [div_lt_one hR_pos]; linarith only [hR_gt]
        nlinarith only [hL_poly, hR_gt, h1R]
      exact (lt_div_iff₀ honeSub_pos).mpr (by nlinarith only [hnum, honeSub_lt])
    have h2 : L ^ 2 / oneSub ^ 2 < (1001 : ℝ) / 1000 * L ^ 2 := by
      have hsq : (1000 : ℝ) / 1001 < oneSub ^ 2 := by nlinarith only [honeSub_gt]
      have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL_pos
      rw [div_lt_iff₀ (sq_pos_of_pos honeSub_pos)]
      nlinarith only [hsq, hL2]
    have h1R : 1 / R < 1 := by rw [div_lt_one hR_pos]; linarith only [hR_gt]
    nlinarith only [h1, h2, hmuA_sq_lt, hL_poly, h1R, hR_gt, hL_gt]

  have hvarA2_lt : varU * A ^ 2 < R / oneSub := by
    rw [hvarU_scale]
    have h1 : (R - 2 * L - 1 / R) / oneSub < R / oneSub := by
      have : 0 < 2 * L + 1 / R := by positivity
      exact div_lt_div_of_pos_right (by linarith only [this]) honeSub_pos
    have h2 : 0 ≤ (mu * A) ^ 2 := sq_nonneg _
    linarith only [h1, h2]

  have hv_div_T2_eq : v / T ^ 2 = ((k - 1) / (R - 1) ^ 2) * (varU * A ^ 2) := by
    rw [hv_def, hT_def]
    have hR1 : R - 1 ≠ 0 := by linarith only [hR_gt]
    field_simp [hA_pos.ne', hR1]

  have hv_div_T2_gt : (343 : ℝ) / 100 < v / T ^ 2 := by
    rw [hv_div_T2_eq]
    have hkm1 : (3499 : ℝ) / 1000 * R < k - 1 := by
      rw [hR_eq]; linarith only [hR_gt]
    have hR1_sq : (R - 1) ^ 2 < R ^ 2 := by nlinarith only [hR_gt]
    have hfrac : (3499 : ℝ) / 1000 / R < (k - 1) / (R - 1) ^ 2 := by
      rw [div_lt_div_iff₀ hR_pos (sq_pos_of_pos (by linarith only [hR_gt]))]
      nlinarith only [hkm1, hR1_sq, hR_gt]
    have hmul : ((3499 : ℝ) / 1000 / R) * ((983 : ℝ) / 1000 * R) <
        ((k - 1) / (R - 1) ^ 2) * (varU * A ^ 2) := by
      exact mul_lt_mul'' hfrac hvarA2_gt (by positivity) (by positivity)
    have hsimp : ((3499 : ℝ) / 1000 / R) * ((983 : ℝ) / 1000 * R) = (3499 * 983 : ℝ) / 1000000 := by
      field_simp [hR_pos.ne']
      ring
    linarith only [hmul, hsimp]

  have hv_div_T2_lt : v / T ^ 2 < (351 : ℝ) / 100 := by
    rw [hv_div_T2_eq]
    have hkm1 : k - 1 < (7 / 2) * R := by rw [hR_eq]; linarith only [hR_gt]
    have hR1_lb : (6810 : ℝ) / 6811 * R < R - 1 := by linarith only [hR_gt]
    have hR1_pos : 0 < R - 1 := by linarith only [hR_gt]
    have hfrac : (k - 1) / (R - 1) ^ 2 < ((7 / 2) * R) / (((6810 : ℝ) / 6811 * R) ^ 2) := by
      have hsq : ((6810 : ℝ) / 6811 * R) ^ 2 < (R - 1) ^ 2 := by nlinarith only [hR1_lb, hR_pos]
      rw [div_lt_div_iff₀ (sq_pos_of_pos hR1_pos) (sq_pos_of_pos (by positivity))]
      nlinarith only [hkm1, hsq, hR_pos]
    have hmul : ((k - 1) / (R - 1) ^ 2) * (varU * A ^ 2) <
        (((7 / 2) * R) / (((6810 : ℝ) / 6811 * R) ^ 2)) * (R / oneSub) := by
      have hv_pos : 0 < varU * A ^ 2 := by linarith only [hvarA2_gt, hR_pos]
      have hkm1_pos : 0 < k - 1 := by linarith only [hk_gt]
      exact mul_lt_mul'' hfrac hvarA2_lt (by positivity) hv_pos.le
    have hsimp : (((7 / 2) * R) / (((6810 : ℝ) / 6811 * R) ^ 2)) * (R / oneSub) =
        ((7 / 2) / ((6810 : ℝ) / 6811) ^ 2) / oneSub := by
      field_simp [hR_pos.ne', honeSub_pos.ne']
    rw [hsimp] at hmul
    have hnum : ((7 / 2) / ((6810 : ℝ) / 6811) ^ 2) / oneSub < (351 : ℝ) / 100 := by
      rw [div_lt_iff₀ honeSub_pos]
      nlinarith only [honeSub_gt]
    linarith only [hmul, hnum]

  have hv_pos : 0 < v := by
    have : 0 < v / T ^ 2 := by linarith only [hv_div_T2_gt]
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hT_pos)).mp this

  -- Step 3: Bernstein lower bound pLB > 65 / 100
  have htGap_div_T_gt : (310 : ℝ) / 100 < tGap / T := by
    have hLmu : L * mu = L - 9 / 10 := by
      rw [hmu_def]; field_simp [hL_pos.ne']
    have ht_gt : k * ((9 / 10) / L) < tGap := by
      rw [htGap_def, hmu_def]; nlinarith only [hmu_pos]
    have hratio : (987 : ℝ) / 1000 < (L - 1 + 1 / R) / (L * mu) := by
      rw [hLmu, lt_div_iff₀ (by linarith only [hL_gt])]
      have h1R : 0 < 1 / R := by positivity
      nlinarith only [hL_gt, h1R]
    have hA_eq : A = (L - 1 + 1 / R) / (mu * oneSub) := hA_def
    have hdiv_eq : tGap / T = tGap * A / (R - 1) := by
      rw [hT_def]; field_simp [hA_pos.ne', (show R - 1 ≠ 0 by linarith only [hR_gt])]
    rw [hdiv_eq]
    have h1 : (k * ((9 / 10) / L)) * A < tGap * A :=
      mul_lt_mul_of_pos_right ht_gt hA_pos
    have h2 : (k * ((9 / 10) / L)) * A =
        (k / oneSub) * (9 / 10) * ((L - 1 + 1 / R) / (L * mu)) := by
      rw [hA_eq]; field_simp [hL_pos.ne', hmu_pos.ne', honeSub_pos.ne']
    have h3 : (7 / 2) * (R - 1) < k / oneSub := by
      rw [hR_eq, lt_div_iff₀ honeSub_pos]
      nlinarith only [honeSub_lt, hR_gt]
    have h4 : ((7 / 2) * (R - 1)) * (9 / 10) * ((987 : ℝ) / 1000) <
        (k / oneSub) * (9 / 10) * ((L - 1 + 1 / R) / (L * mu)) := by
      have hR1 : 0 < R - 1 := by linarith only [hR_gt]
      have h3' : ((7 / 2) * (R - 1)) * (9 / 10) < (k / oneSub) * (9 / 10) := by nlinarith only [h3]
      exact mul_lt_mul'' h3' hratio (by positivity) (by positivity)
    have hR1_pos : 0 < R - 1 := by linarith only [hR_gt]
    rw [lt_div_iff₀ hR1_pos]
    nlinarith only [h1, h2, h4, hR1_pos]

  have htGap_pos : 0 < tGap := by
    have : 0 < tGap / T := by linarith only [htGap_div_T_gt]
    exact (div_pos_iff_of_pos_right hT_pos).mp this

  have hbMax_lt_T : bMax < T := by
    rw [hbMax_def]; linarith only [hmu_pos]

  have hbern_expo_gt : (105 : ℝ) / 100 < tGap ^ 2 / (2 * v + (2 / 3) * bMax * tGap) := by
    set x : ℝ := tGap / T with hx_def
    have hx_gt : (310 : ℝ) / 100 < x := htGap_div_T_gt
    have hx_pos : 0 < x := by linarith only [hx_gt]
    have hden_pos : 0 < 2 * v + (2 / 3) * bMax * tGap := by
      -- Even if bMax <= 0? Check bMax > 0: T = (R-1)/A > 6810 / (2*L) > 1 > mu!
      -- Actually let's prove 0 < bMax directly? No, wait: 2*v + (2/3)*bMax*tGap
      -- Let's prove mu < T so 0 < bMax!
      have hA_lt_2L : A < 2 * L := by
        rw [hA_def, div_lt_iff₀ (mul_pos hmu_pos honeSub_pos)]
        have h1R : 1 / R < 1 := by rw [div_lt_one hR_pos]; linarith only [hR_gt]
        have hprod : (8 / 10 : ℝ) < mu * oneSub := by nlinarith only [hmu_gt, honeSub_gt]
        nlinarith only [hprod, hL_gt, h1R]
      have hT_gt_1 : 1 < T := by
        rw [hT_def, one_lt_div hA_pos]
        have h2L : 2 * L < R - 1 := by
          have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
          linarith only [hL_poly, hR_gt, hL_gt, hL2_nn]
        linarith only [hA_lt_2L, h2L]
      have hb_pos : 0 < bMax := by rw [hbMax_def]; linarith only [hT_gt_1, hmu_lt]
      positivity
    rw [lt_div_iff₀ hden_pos]
    have hv_ub : v < (351 : ℝ) / 100 * T ^ 2 := by
      exact (div_lt_iff₀ (sq_pos_of_pos hT_pos)).mp hv_div_T2_lt
    have hbt_ub : bMax * tGap < T * tGap := mul_lt_mul_of_pos_right hbMax_lt_T htGap_pos
    have hxt : tGap = x * T := by rw [hx_def]; field_simp [hT_pos.ne']
    rw [hxt] at hbt_ub ⊢
    have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT_pos
    have hquad : (105 : ℝ) / 100 * (2 * ((351 : ℝ) / 100) + (2 / 3) * x) < x ^ 2 := by
      nlinarith only [hx_gt]
    nlinarith only [hv_ub, hbt_ub, hquad, hT2_pos]

  have hpLB_gt : (65 : ℝ) / 100 < pLB := by
    rw [hpLB_def]
    have hexp : Real.exp (-(tGap ^ 2 / (2 * v + (2 / 3) * bMax * tGap))) <
        Real.exp (-((105 : ℝ) / 100)) := by
      apply Real.exp_lt_exp.mpr
      linarith only [hbern_expo_gt]
    linarith only [hexp, exp_neg_105_div_100_lt]
  have hpLB_pos : 0 < pLB := by linarith only [hpLB_gt]

  -- Step 4: 5-zone Fourier density bounds (I1a + I1b + I2a + I2b + I3 < 294 / 1000)
  have hpi_gt : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_lt : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hpi_pos : 0 < Real.pi := Real.pi_pos

  -- 4a: I1a < 274 / 1000
  have hI1a_lt : I1a < (274 : ℝ) / 1000 := by
    rw [hI1a_def]
    have hc1 : (31 : ℝ) / 100 < c1 := by rw [hc1_def, hx1_def]; exact c1_gt
    have hc1_pos : 0 < c1 := by linarith only [hc1]
    have hv_lb : (343 : ℝ) / 100 * T ^ 2 < v :=
      (lt_div_iff₀ (sq_pos_of_pos hT_pos)).mp hv_div_T2_gt
    have hprod : (31415 : ℝ) / 10000 * ((31 : ℝ) / 100) * ((343 : ℝ) / 100 * T ^ 2) <
        Real.pi * c1 * v := by
      have h1 : (31415 : ℝ) / 10000 * ((31 : ℝ) / 100) < Real.pi * c1 :=
        mul_lt_mul'' hpi_gt hc1 (by positivity) (by positivity)
      exact mul_lt_mul'' h1 hv_lb (by positivity) (by positivity)
    have hden_pos : 0 < 2 * Real.sqrt (Real.pi * c1 * v) := by positivity
    rw [div_lt_iff₀ hden_pos]
    -- Show T < (274 / 1000) * 2 * sqrt(pi * c1 * v), i.e., (T / (548/1000))^2 < pi * c1 * v
    have hsq_lt : (T / ((548 : ℝ) / 1000)) ^ 2 < Real.pi * c1 * v := by
      have hnum : (1 : ℝ) / ((548 : ℝ) / 1000) ^ 2 <
          (31415 : ℝ) / 10000 * ((31 : ℝ) / 100) * ((343 : ℝ) / 100) := by norm_num
      have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT_pos
      have h1 : (T / ((548 : ℝ) / 1000)) ^ 2 = (1 / ((548 : ℝ) / 1000) ^ 2) * T ^ 2 := by ring
      nlinarith only [h1, hnum, hprod, hT2_pos]
    have hsqrt : T / ((548 : ℝ) / 1000) < Real.sqrt (Real.pi * c1 * v) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ T / ((548 : ℝ) / 1000))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith only [hsqrt]

  -- 4b: I1b < 6 / 1000
  have hI1b_lt : I1b < (6 : ℝ) / 1000 := by
    rw [hI1b_def]
    have ha1b_xi1_sq : a1b * xi1 ^ 2 = (98 : ℝ) / 100 * (v / T ^ 2) := by
      rw [ha1b_def, hxi1_def, hx1_def]
      field_simp [hpi_pos.ne', hT_pos.ne']
      ring
    have hexp_arg : (33 : ℝ) / 10 < a1b * xi1 ^ 2 := by
      rw [ha1b_xi1_sq]; linarith only [hv_div_T2_gt]
    have hexp_lt : Real.exp (-(a1b * xi1 ^ 2)) < (37 : ℝ) / 1000 := by
      have h1 : Real.exp (-(a1b * xi1 ^ 2)) < Real.exp (-((33 : ℝ) / 10)) :=
        Real.exp_lt_exp.mpr (by linarith only [hexp_arg])
      linarith only [h1, exp_neg_33_div_10_lt]
    have hpre_eq : (T / Real.pi) * (1 / (2 * a1b * xi1)) = 1 / ((28 : ℝ) / 10 * (v / T ^ 2)) := by
      rw [ha1b_def, hxi1_def, hx1_def]
      field_simp [hpi_pos.ne', hT_pos.ne', hv_pos.ne']
      ring
    have hpre_lt : (T / Real.pi) * (1 / (2 * a1b * xi1)) < (11 : ℝ) / 100 := by
      rw [hpre_eq, div_lt_iff₀ (by positivity)]
      linarith only [hv_div_T2_gt]
    have hpre_pos : 0 < (T / Real.pi) * (1 / (2 * a1b * xi1)) := by
      rw [hpre_eq]; positivity
    nlinarith only [hpre_lt, hexp_lt, hpre_pos, Real.exp_pos (-(a1b * xi1 ^ 2))]

  -- 4c: I2a < 12 / 1000
  have hI2a_lt : I2a < (12 : ℝ) / 1000 := by
    rw [hI2a_def]
    have harg_eq : rate2a * Real.pi / T = (3 * Real.pi / 10) * ((k - 1) / (R - 1)) := by
      rw [hrate2a_def, hT_def]
      have hR1 : R - 1 ≠ 0 := by linarith only [hR_gt]
      field_simp [hA_pos.ne', hR1]
      ring
    have hk_div_R1 : (3499 : ℝ) / 1000 < (k - 1) / (R - 1) := by
      rw [lt_div_iff₀ (by linarith only [hR_gt]), hR_eq]
      linarith only [hR_gt]
    have harg_gt : (329 : ℝ) / 100 < rate2a * Real.pi / T := by
      rw [harg_eq]
      have h1 : (3 * (31415 : ℝ) / 10000 / 10) < 3 * Real.pi / 10 := by linarith only [hpi_gt]
      have h2 := mul_lt_mul'' h1 hk_div_R1 (by positivity) (by positivity)
      linarith only [h2]
    have hexp_lt : Real.exp (-(rate2a * Real.pi / T)) < (373 : ℝ) / 10000 := by
      have h1 : Real.exp (-(rate2a * Real.pi / T)) < Real.exp (-((329 : ℝ) / 100)) :=
        Real.exp_lt_exp.mpr (by linarith only [harg_gt])
      linarith only [h1, exp_neg_329_div_100_lt]
    have hpre_eq : (T / Real.pi) * (1 / rate2a) = 1 / (rate2a * Real.pi / T) := by
      have hkm1_pos : 0 < k - 1 := by linarith only [hk_gt]
      have hr_pos : 0 < rate2a := by rw [hrate2a_def]; positivity
      field_simp [hpi_pos.ne', hT_pos.ne', hr_pos.ne']
    have hpre_lt : (T / Real.pi) * (1 / rate2a) < (31 : ℝ) / 100 := by
      rw [hpre_eq, div_lt_iff₀ (by linarith only [harg_gt])]
      linarith only [harg_gt]
    have hpre_pos : 0 < (T / Real.pi) * (1 / rate2a) := by
      rw [hpre_eq]
      exact div_pos one_pos (by linarith only [harg_gt])
    nlinarith only [hpre_lt, hexp_lt, hpre_pos, Real.exp_pos (-(rate2a * Real.pi / T))]

  -- 4d: I2b < 1 / 2000
  have hI2b_lt : I2b < (1 : ℝ) / 2000 := by
    rw [hI2b_def]
    have hpre_eq : (T / Real.pi) * (4 * A) = 4 * (R - 1) / Real.pi := by
      rw [hT_def]; field_simp [hA_pos.ne', hpi_pos.ne']
    rw [hpre_eq]
    have hx_pos : 0 < (k - 1) / 200 := by linarith only [hk_gt]
    have hexp_lb : ((k - 1) / 200) ^ 5 / 120 ≤ Real.exp ((k - 1) / 200) := by
      have h := Real.sum_le_exp_of_nonneg hx_pos.le 6
      have h5 : ((k - 1) / 200) ^ 5 / ((5 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 6, ((k - 1) / 200) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum
          (f := fun i => ((k - 1) / 200) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by norm_num))
      have hfact : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hfact] at h5
      linarith only [h, h5]
    have hpre_lt : 4 * (R - 1) / Real.pi < (k - 1) := by
      rw [div_lt_iff₀ hpi_pos, hR_eq]
      nlinarith only [hpi_gt, hR_gt]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have hkm1 : (23839 : ℝ) < k - 1 := by linarith only [hk_gt]
    have hx_gt : (119 : ℝ) < (k - 1) / 200 := by linarith only [hkm1]
    have hpow4 : (119 : ℝ) ^ 4 < ((k - 1) / 200) ^ 4 := by gcongr
    have hcub : (k - 1) < (1 : ℝ) / 2000 * (((k - 1) / 200) ^ 5 / 120) := by
      have hsplit : ((k - 1) / 200) ^ 5 = ((k - 1) / 200) * ((k - 1) / 200) ^ 4 := by ring
      rw [hsplit]
      nlinarith only [hpow4, hkm1]
    nlinarith only [hpre_lt, hcub, hexp_lb]

  -- 4e: I3 < 1 / 2000
  have hI3_lt : I3 < (1 : ℝ) / 2000 := by
    rw [hI3_def]
    have hkm2_pos : 0 < k - 2 := by linarith only [hk_gt]
    have hR1_pos : 0 < R - 1 := by linarith only [hR_gt]
    have hpre_eq : (T / Real.pi) * (4 * A / (k - 2)) = (4 * (R - 1)) / (Real.pi * (k - 2)) := by
      rw [hT_def]; field_simp [hA_pos.ne', hpi_pos.ne', hkm2_pos.ne']
    rw [hpre_eq]
    have hpre_lt : (4 * (R - 1)) / (Real.pi * (k - 2)) < 1 := by
      rw [div_lt_one (by positivity), hR_eq]
      nlinarith only [hpi_gt, hR_gt]
    have hbase_pos : 0 < 1 / (2 * oneSub) := by positivity
    have hbase_lt : 1 / (2 * oneSub) < (51 : ℝ) / 100 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [honeSub_gt]
    have hpow_le : (1 / (2 * oneSub)) ^ (k - 1) ≤ ((51 : ℝ) / 100) ^ (12 : ℝ) := by
      have h1 : (1 / (2 * oneSub)) ^ (k - 1) ≤ ((51 : ℝ) / 100) ^ (k - 1) :=
        Real.rpow_le_rpow hbase_pos.le hbase_lt.le (by linarith only [hk_gt])
      have h2 : ((51 : ℝ) / 100) ^ (k - 1) ≤ ((51 : ℝ) / 100) ^ (12 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [hk_gt])
      linarith only [h1, h2]
    have h51_12 : ((51 : ℝ) / 100) ^ (12 : ℝ) < (1 : ℝ) / 2000 := by
      have heq : ((51 : ℝ) / 100) ^ (12 : ℝ) = ((51 : ℝ) / 100) ^ (12 : ℕ) := by
        exact_mod_cast Real.rpow_natCast ((51 : ℝ) / 100) 12
      rw [heq]; norm_num
    have hpow_pos : 0 < (1 / (2 * oneSub)) ^ (k - 1) := Real.rpow_pos_of_pos hbase_pos _
    have hpre_pos : 0 < (4 * (R - 1)) / (Real.pi * (k - 2)) := by positivity
    nlinarith only [hpre_lt, hpow_le, h51_12, hpow_pos, hpre_pos]

  -- Step 5: Combine alpha < 451 / 1000 and conclude (L / (A * oneSub)) * (L - 2 * alpha) > 4m
  have hsum_lt : I1a + I1b + I2a + I2b + I3 < (293 : ℝ) / 1000 := by
    linarith only [hI1a_lt, hI1b_lt, hI2a_lt, hI2b_lt, hI3_lt]
  have halpha_lt : alpha < (451 : ℝ) / 1000 := by
    rw [halpha_def, div_lt_iff₀ hpLB_pos]
    nlinarith only [hsum_lt, hpLB_gt]

  -- Rewrite L / (A * oneSub) = mu * L / (L - 1 + 1 / R)
  have hcoeff_eq : L / (A * oneSub) = mu * L / (L - 1 + 1 / R) := by
    rw [hA_def]
    have hden : L - 1 + 1 / R ≠ 0 := by
      have : 0 < 1 / R := by positivity
      linarith only [hL_gt, this]
    field_simp [hmu_pos.ne', honeSub_pos.ne', hden]
  change 4 * m < (L / (A * oneSub)) * (L - 2 * alpha)
  rw [hcoeff_eq]
  have hden_pos : 0 < L - 1 + 1 / R := by
    have : 0 < 1 / R := by positivity
    linarith only [hL_gt, this]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
  have hmuL : mu * L = L - 9 / 10 := by
    rw [hmu_def]; field_simp [hL_pos.ne']
  rw [hmuL]
  -- We need: 4 * m * (L - 1 + 1 / R) < (L - 9/10) * (L - 2 * alpha).
  -- Since L > 4m + 0.826 and 2 * alpha < 0.902, let d = L - 4m > 0.826.
  -- RHS - LHS >= (L - 0.9) * (L - 0.902) - (L - 0.826) * (L - 1 + 0.0002)
  --           = (L^2 - 1.802 L + 0.8118) - (L^2 - 1.8258 L + 0.82583)
  --           = 0.0238 L - 0.01403 > 0.0238 * 8.826 - 0.01403 = +0.196 > 0 !!
  have h1R_lt : 1 / R < (2 : ℝ) / 10000 := by
    rw [div_lt_iff₀ hR_pos]; linarith only [hR_gt]
  have hL_sub_pos : 0 < L - 9 / 10 := by linarith only [hL_gt]
  have hstep1 : (L - 9 / 10) * (L - (902 : ℝ) / 1000) < (L - 9 / 10) * (L - 2 * alpha) :=
    mul_lt_mul_of_pos_left (by linarith only [halpha_lt]) hL_sub_pos
  have hstep2 : 4 * m * (L - 1 + 1 / R) < (L - 9 / 10) * (L - (902 : ℝ) / 1000) := by
    nlinarith only [hL_gt_4m, hL_gt, h1R_lt, hm]
  linarith only [hstep1, hstep2]

/-! ## Strict domination over `10 * log(4m) * exp(4m)` and unified `MultiPrimeExponentBound` -/

/-- `8 < 10 * log(4m)` for EVERY `m >= 2` (since `log 8 > 2`). -/
theorem eight_lt_ten_log_four_m {m : ℝ} (hm : 2 ≤ m) :
    (8 : ℝ) < 10 * Real.log (4 * m) := by
  have h := two_lt_log_four_m hm
  linarith

/-- Strict improvement of `8 * exp(4m)` over Bernstein `10 * log(4m) * exp(4m)` for all `m >= 2`. -/
theorem linear_exp_beats_bernstein_all_m {m : ℝ} (hm : 2 ≤ m) :
    8 * Real.exp (4 * m) < 10 * Real.log (4 * m) * Real.exp (4 * m) := by
  exact mul_lt_mul_of_pos_right (eight_lt_ten_log_four_m hm) (Real.exp_pos _)

/-- Unified `MultiPrimeExponentBound` witness for EVERY `m >= 1`:
- `m = 1`: `A(1) = 49` (Polymath8b enlarged simplex `k = 50`),
- `m >= 2`: `A(m) = ceil(8 * exp(4m)) - 1 <= 8 * exp(4m)`. -/
noncomputable def multiPrime_linear_exp_witness (m : ℕ) (hm : 1 ≤ m) :
    MultiPrimeExponentBound :=
  if h1 : m = 1 then
    { m := 1
      hm_pos := le_rfl
      exponentBound := fixedTupleExponent
      expUpper := (fixedTupleExponent : ℝ)
      h_bound_le := le_rfl
      h_base_m1 := fun _ => rfl }
  else
    let k := Nat.ceil (8 * Real.exp (4 * (m : ℝ)))
    { m := m
      hm_pos := hm
      exponentBound := k - 1
      expUpper := 8 * Real.exp (4 * (m : ℝ))
      h_bound_le := by
        have hpos : 0 < 8 * Real.exp (4 * (m : ℝ)) := by positivity
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
        rw [hcast]
        have hlt := Nat.ceil_lt_add_one hpos.le
        linarith
      h_base_m1 := fun h => absurd h h1 }

/-- Direct end-to-end instantiation of `MultiPrimeSieveBridge` for ALL `m >= 2`
with the asymptotically optimal linear-exponential bound `k >= 8 * exp(4m)`. -/
theorem multi_prime_frequency_linear_exp_all_m {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {k m : ℕ}
    {N L y c_H c_M eps1 eta eps_r K_cap b P_card : ℝ}
    (hm2 : 2 ≤ m)
    (hk_lin : 8 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ))
    (u : MultiPrimeSieveInputs I ℋ k m N L y c_H c_M eps1 eta eps_r K_cap)
    (T : ι → ℕ)
    (hb : 0 < b)
    (hG_le : ∀ n ∈ I,
      (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card ≤ (T n).choose k)
    (hU : ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) ≤ b * N * (y / L) ^ (k + 1))
    (hlam_hi :
      y / L ≤
        (c_H * c_M * ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap))) /
          (2 * ((k : ℝ) + 1) * b))
    (hP :
      ((I.filter (fun n =>
        T n = k ∧ 1 ≤ (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card)).card : ℝ) - y ≤
        P_card * y) :
    let a := c_H * c_M * ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap))
    4 * (m : ℝ) < maynardFourierLB (k : ℝ) ∧
      0 < a ∧
      (a / 2) * (N / L) * (y / L) ^ (k - 1) - 1 ≤ P_card := by
  intro a
  have hM := linear_exp_mk_gt_4m (by exact_mod_cast hm2 : (2 : ℝ) ≤ (m : ℝ)) hk_lin
  obtain ⟨ha_pos, hfreq⟩ := multi_prime_frequency_of_sieve_and_upper u T hb hG_le hU hlam_hi hP
  exact ⟨hM, ha_pos, hfreq⟩

#print axioms exp_eight_gt
#print axioms log_16_div_7_gt
#print axioms log_poly_lt_exp_div_65
#print axioms linear_exp_mk_gt_4m
#print axioms eight_lt_ten_log_four_m
#print axioms linear_exp_beats_bernstein_all_m
#print axioms multiPrime_linear_exp_witness
#print axioms multi_prime_frequency_linear_exp_all_m

end TwinPrimes.ShortGapFrequency.LinearExpExponents
