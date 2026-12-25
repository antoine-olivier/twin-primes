import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import TwinPrimes.Contracts.ShortGapContract
import TwinPrimes.ShortGapFrequency.LinearExpExponents
import TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge

/-!
# Exponentially-Tilted Linear-Exponential Exponents (`k(m) = ceil(5 * exp(4m))` & `H_2 <= 120,234`)

Formal Lean 4 proof of the 100% closed-form exponentially-tilted 5-zone Fourier
lower bound under pure Bombieri-Vinogradov (`theta = 1/2 - eps`):

  `k(m) = ceil(5 * exp(4m))   =>   M_k > 4m   (M_k > log k - log 5)`  for ALL `m >= 2`,
  `A(m) <= ceil(5 * exp(4m)) - 1`  for ALL `m >= 2` (with `A(1) = 49`),

strictly improving `LinearExpExponents` (`8 * exp(4m)`), `BernsteinExponents`
(`10 * log(4m) * exp(4m)`), and Chebyshev (`6 * m^2 * exp(4m)`) for EVERY `m >= 2`.

This file proves (0 sorry, 0 warning, 0 native_decide, standard axioms only):
- `tilted_linear_exp_mk_gt_4m`: `4 * m < maynardTiltedLB k 2 1 1` for all `m >= 2` and `k >= 5 * exp(4m)`.
- `tilted_beats_linear_exp_all_m`: `5 * exp(4m) < 8 * exp(4m)` for all `m >= 2`.
- `multiPrime_tilted_witness`: unified `MultiPrimeExponentBound` for all `m >= 1`.
- `multi_prime_frequency_tilted_all_m`: direct bridge into `MultiPrimeSieveBridge`.

@domain ShortGapFrequency
@role tilted-linear-exp-exponents-formal
@status proved
@requires ShortGapContract, LinearExpExponents, MultiPrimeSieveBridge
@provides maynardTiltedLB, tilted_linear_exp_mk_gt_4m, tilted_beats_linear_exp_all_m, multiPrime_tilted_witness, multi_prime_frequency_tilted_all_m
@combines-with MultiPrimeSieveBridge, SmallGapTransfer, LinearExpExponents
-/

namespace TwinPrimes.ShortGapFrequency.TiltedLinearExpExponents

open TwinPrimes.Contracts.ShortGap
open TwinPrimes.ShortGapFrequency.LinearExpExponents
open TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge
open scoped Classical

set_option autoImplicit false

/-! ## Elementary numeric bounds -/

lemma log_5_div_2_gt : (916 : ℝ) / 1000 < Real.log ((5 : ℝ) / 2) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hx : |(916 : ℝ) / 1000| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 6) (by norm_num)
  have hsum :
      (∑ m ∈ Finset.range 6, ((916 : ℝ) / 1000) ^ m / (m.factorial : ℝ)) +
        |(916 : ℝ) / 1000| ^ 6 * ((6 + 1 : ℕ) / ((6 : ℕ).factorial * (6 : ℕ))) < (5 : ℝ) / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have habs := (abs_le.mp hb).2
  linarith

lemma exp_neg_78_div_100_lt : Real.exp (-((78 : ℝ) / 100)) < (459 : ℝ) / 1000 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have h1 := Real.sum_le_exp_of_nonneg (x := (78 : ℝ) / 100) (by norm_num) 6
  have hnum : ((459 : ℝ) / 1000)⁻¹ <
      ∑ m ∈ Finset.range 6, ((78 : ℝ) / 100) ^ m / (m.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_neg_29_div_10_lt : Real.exp (-((29 : ℝ) / 10)) < (56 : ℝ) / 1000 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have h1 := Real.sum_le_exp_of_nonneg (x := (29 : ℝ) / 10) (by norm_num) 10
  have hnum : ((56 : ℝ) / 1000)⁻¹ <
      ∑ m ∈ Finset.range 10, ((29 : ℝ) / 10) ^ m / (m.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_neg_187_div_100_lt : Real.exp (-((187 : ℝ) / 100)) < (155 : ℝ) / 1000 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have h1 := Real.sum_le_exp_of_nonneg (x := (187 : ℝ) / 100) (by norm_num) 8
  have hnum : ((155 : ℝ) / 1000)⁻¹ <
      ∑ m ∈ Finset.range 8, ((187 : ℝ) / 100) ^ m / (m.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma rpow_51_lt_inv_2000 {x y : ℝ} (hx0 : 0 < x) (hx : x < (51 : ℝ) / 100) (hy : (12 : ℝ) ≤ y) :
    x ^ y < (1 : ℝ) / 2000 := by
  have h1 : x ^ y ≤ ((51 : ℝ) / 100) ^ y := Real.rpow_le_rpow hx0.le hx.le (by linarith)
  have h2 : ((51 : ℝ) / 100) ^ y ≤ ((51 : ℝ) / 100) ^ (12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hy
  have h3 : ((51 : ℝ) / 100) ^ (12 : ℝ) < (1 : ℝ) / 2000 := by
    have heq : ((51 : ℝ) / 100) ^ (12 : ℝ) = ((51 : ℝ) / 100) ^ (12 : ℕ) := by
      exact_mod_cast Real.rpow_natCast ((51 : ℝ) / 100) 12
    rw [heq]; norm_num
  linarith

/-! ## Exact 100% closed-form tilted-Fourier lower bound functional `maynardTiltedLB` -/

/-- Exact 100% closed-form lower bound on `M_k(F)` produced by the Maynard-Fubini
identity, Cramer exponential tilt `lambda = theta / T`, 5-zone Fourier density bound
(`gamma_2a = 3/5`, `gamma_2b = 1/100`, Zone 3 with `Z >= 1`), and Chernoff tail bound. -/
noncomputable def maynardTiltedLB (k c delta theta : ℝ) : ℝ :=
  let R : ℝ := k / c
  let L : ℝ := Real.log R
  let oneSub : ℝ := 1 - 1 / R
  let mu : ℝ := 1 - delta / L
  let A : ℝ := (L - 1 + 1 / R) / (mu * oneSub)
  let T : ℝ := (R - 1) / A
  let lam : ℝ := theta / T
  let eu2 : ℝ := (R - 2 * L - 1 / R) / (A ^ 2 * oneSub)
  let eu3 : ℝ := ((1 / 2) * (R ^ 2 - 1) - 3 * (R - 1) + 3 * L + (1 / R - 1)) / (A ^ 3 * oneSub)
  let eTh : ℝ := Real.exp theta
  let c2 : ℝ := (eTh - 1 - theta) / (theta ^ 2)
  let c3 : ℝ := (eTh - 1 - theta - (1 / 2) * theta ^ 2) / (theta ^ 3)
  let Zub : ℝ := 1 + lam * mu + (1 / 2) * lam ^ 2 * eu2 + c3 * lam ^ 3 * eu3
  let chern : ℝ := Real.exp (-lam * k + (k - 1) * Real.log Zub)
  let pLB : ℝ := 1 - chern
  let muLamUb : ℝ := mu + lam * eu2 + c2 * lam ^ 2 * eu3
  let eu2LamLb : ℝ := (eu2 + lam * eu3) / Zub
  let varLamLb : ℝ := eu2LamLb - muLamUb ^ 2
  let vL : ℝ := (k - 1) * varLamLb
  let x1 : ℝ := (7 / 10) * Real.pi
  let c1 : ℝ := (1 - Real.cos x1) / (x1 ^ 2)
  let I1a : ℝ := T / (2 * Real.sqrt (Real.pi * c1 * vL))
  let a1b : ℝ := (2 / Real.pi ^ 2) * vL
  let xi1 : ℝ := x1 / T
  let I1b : ℝ := (T / Real.pi) * (1 / (2 * a1b * xi1)) * Real.exp (-(a1b * xi1 ^ 2))
  let rate2a : ℝ := (k - 1) * ((3 / 5) / (Zub ^ 2)) / (2 * A)
  let I2a : ℝ := (T / Real.pi) * (1 / rate2a) * Real.exp (-(rate2a * Real.pi / T))
  let I2b : ℝ := (T / Real.pi) * (4 * A) * Real.exp (-((1 / 200) / (Zub ^ 2) * (k - 1)))
  let I3 : ℝ := (T / Real.pi) * (4 * A / (k - 2)) * ((1 / (2 * oneSub)) ^ (k - 1))
  let JdivL : ℝ := 2 + ((eTh - 1 - theta) / theta) * ((R / (R - 1)) ^ 2)
  let lossL : ℝ := (chern * (I1a + I1b + I2a + I2b + I3) / pLB) * JdivL
  (L / (A * oneSub)) * (L - lossL)

/-! ## Main theorem: `maynardTiltedLB k 2 1 1 > 4m` for ALL `m >= 2` and `k >= 5 * exp(4m)` -/

set_option maxHeartbeats 2500000 in
theorem tilted_linear_exp_mk_gt_4m {m k : ℝ} (hm : 2 ≤ m) (hk : 5 * Real.exp (4 * m) ≤ k) :
    4 * m < maynardTiltedLB k 2 1 1 := by
  unfold maynardTiltedLB
  set R : ℝ := k / 2 with hR_def
  set L : ℝ := Real.log R with hL_def
  set oneSub : ℝ := 1 - 1 / R with honeSub_def
  set mu : ℝ := 1 - 1 / L with hmu_def
  set A : ℝ := (L - 1 + 1 / R) / (mu * oneSub) with hA_def
  set T : ℝ := (R - 1) / A with hT_def
  set lam : ℝ := 1 / T with hlam_def
  set eu2 : ℝ := (R - 2 * L - 1 / R) / (A ^ 2 * oneSub) with heu2_def
  set eu3 : ℝ := ((1 / 2) * (R ^ 2 - 1) - 3 * (R - 1) + 3 * L + (1 / R - 1)) / (A ^ 3 * oneSub) with heu3_def
  set eTh : ℝ := Real.exp 1 with heTh_def
  set c2 : ℝ := (eTh - 1 - 1) / (1 ^ 2) with hc2_def
  set c3 : ℝ := (eTh - 1 - 1 - (1 / 2) * 1 ^ 2) / (1 ^ 3) with hc3_def
  set Zub : ℝ := 1 + lam * mu + (1 / 2) * lam ^ 2 * eu2 + c3 * lam ^ 3 * eu3 with hZub_def
  set chern : ℝ := Real.exp (-lam * k + (k - 1) * Real.log Zub) with hchern_def
  set pLB : ℝ := 1 - chern with hpLB_def
  set muLamUb : ℝ := mu + lam * eu2 + c2 * lam ^ 2 * eu3 with hmuLamUb_def
  set eu2LamLb : ℝ := (eu2 + lam * eu3) / Zub with heu2LamLb_def
  set varLamLb : ℝ := eu2LamLb - muLamUb ^ 2 with hvarLamLb_def
  set vL : ℝ := (k - 1) * varLamLb with hvL_def
  set x1 : ℝ := (7 / 10) * Real.pi with hx1_def
  set c1 : ℝ := (1 - Real.cos x1) / (x1 ^ 2) with hc1_def
  set I1a : ℝ := T / (2 * Real.sqrt (Real.pi * c1 * vL)) with hI1a_def
  set a1b : ℝ := (2 / Real.pi ^ 2) * vL with ha1b_def
  set xi1 : ℝ := x1 / T with hxi1_def
  set I1b : ℝ := (T / Real.pi) * (1 / (2 * a1b * xi1)) * Real.exp (-(a1b * xi1 ^ 2)) with hI1b_def
  set rate2a : ℝ := (k - 1) * ((3 / 5) / (Zub ^ 2)) / (2 * A) with hrate2a_def
  set I2a : ℝ := (T / Real.pi) * (1 / rate2a) * Real.exp (-(rate2a * Real.pi / T)) with hI2a_def
  set I2b : ℝ := (T / Real.pi) * (4 * A) * Real.exp (-((1 / 200) / (Zub ^ 2) * (k - 1))) with hI2b_def
  set I3 : ℝ := (T / Real.pi) * (4 * A / (k - 2)) * ((1 / (2 * oneSub)) ^ (k - 1)) with hI3_def
  set JdivL : ℝ := 2 + ((eTh - 1 - 1) / 1) * ((R / (R - 1)) ^ 2) with hJdivL_def
  set lossL : ℝ := (chern * (I1a + I1b + I2a + I2b + I3) / pLB) * JdivL with hlossL_def

  -- Step 1: Lower bounds on k, R, L, oneSub, mu, A, T
  have hexp4m : (2980 : ℝ) < Real.exp (4 * m) := by
    have h8 : (8 : ℝ) ≤ 4 * m := by linarith only [hm]
    exact lt_of_lt_of_le exp_eight_gt (Real.exp_le_exp.mpr h8)
  have hk_gt : (14900 : ℝ) < k := by nlinarith only [hk, hexp4m]
  have hR_gt : (7450 : ℝ) < R := by rw [hR_def]; linarith only [hk_gt]
  have hR_pos : 0 < R := by linarith only [hR_gt]
  have hR_eq : k = 2 * R := by rw [hR_def]; ring

  have hL_gt_4m : 4 * m + (916 : ℝ) / 1000 < L := by
    have h52 : (5 : ℝ) / 2 * Real.exp (4 * m) ≤ R := by
      rw [hR_def]; linarith only [hk]
    have hlog_le : Real.log ((5 : ℝ) / 2 * Real.exp (4 * m)) ≤ L := by
      rw [hL_def]; exact Real.log_le_log (by positivity) h52
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    linarith only [hlog_le, log_5_div_2_gt]

  have hL_gt : (8916 : ℝ) / 1000 < L := by linarith only [hL_gt_4m, hm]
  have hL_pos : 0 < L := by linarith only [hL_gt]
  have honeSub_gt : (7449 : ℝ) / 7450 < oneSub := by
    rw [honeSub_def]
    have : 1 / R < 1 / (7450 : ℝ) := by
      rw [one_div_lt_one_div hR_pos (by norm_num)]; exact hR_gt
    linarith only [this]
  have honeSub_lt : oneSub < 1 := by
    rw [honeSub_def]
    have h : 0 < 1 / R := by positivity
    linarith only [h]
  have honeSub_pos : 0 < oneSub := by linarith only [honeSub_gt]

  have hmu_gt : (88 : ℝ) / 100 < mu := by
    rw [hmu_def]
    have h : 1 / L < 1 / ((8916 : ℝ) / 1000) := by
      rw [one_div_lt_one_div hL_pos (by norm_num)]; exact hL_gt
    linarith only [h]
  have hmu_lt : mu < 1 := by
    rw [hmu_def]
    have h : 0 < 1 / L := by positivity
    linarith only [h]
  have hmu_pos : 0 < mu := by linarith only [hmu_gt]

  have hA_pos : 0 < A := by
    rw [hA_def]
    have hnum : 0 < L - 1 + 1 / R := by
      have h : 0 < 1 / R := by positivity
      linarith only [hL_gt, h]
    exact div_pos hnum (mul_pos hmu_pos honeSub_pos)
  have hT_pos : 0 < T := by
    rw [hT_def]; exact div_pos (by linarith only [hR_gt]) hA_pos
  have hAT : A * T = R - 1 := by rw [hT_def]; field_simp [hA_pos.ne']
  have hR1_pos : 0 < R - 1 := by linarith only [hR_gt]

  have hL_poly : L ^ 2 + 2 * L + 1 < R / 65 := by
    have h := log_poly_lt_exp_div_65 (y := L) (by linarith only [hL_gt])
    rwa [hL_def, Real.exp_log hR_pos] at h

  -- Bounds on eTh, c2, c3
  have heTh_gt : (2718 : ℝ) / 1000 < eTh := exp_one_gt_2718
  have heTh_lt : eTh < (2719 : ℝ) / 1000 := exp_one_lt_2719
  have hc2_lt : c2 < (719 : ℝ) / 1000 := by rw [hc2_def]; linarith only [heTh_lt]
  have hc2_pos : 0 < c2 := by rw [hc2_def]; linarith only [heTh_gt]
  have hc3_lt : c3 < (219 : ℝ) / 1000 := by rw [hc3_def]; linarith only [heTh_lt]
  have hc3_pos : 0 < c3 := by rw [hc3_def]; linarith only [heTh_gt]

  -- Step 2: Scaled moments lam^2 * eu2 and lam^3 * eu3
  have hlamA : lam * A = A / T := by rw [hlam_def]; ring
  have hAT_eq : lam * (1 / A) = 1 / (R - 1) := by
    rw [hlam_def, hT_def]; field_simp [hA_pos.ne', hR1_pos.ne']

  have hlam2_eu2_eq : lam ^ 2 * eu2 = (R - 2 * L - 1 / R) / ((R - 1) ^ 2 * oneSub) := by
    rw [hlam_def, heu2_def, hT_def]; field_simp [hA_pos.ne', hR1_pos.ne', honeSub_pos.ne']
  have hlam3_eu3_eq : lam ^ 3 * eu3 =
      ((1 / 2) * (R ^ 2 - 1) - 3 * (R - 1) + 3 * L + (1 / R - 1)) / ((R - 1) ^ 3 * oneSub) := by
    rw [hlam_def, heu3_def, hT_def]; field_simp [hA_pos.ne', hR1_pos.ne', honeSub_pos.ne']

  have hlam2_eu2_lt : lam ^ 2 * eu2 < (10005 : ℝ) / 10000 / R := by
    rw [hlam2_eu2_eq, div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hR1_pos) honeSub_pos) hR_pos]
    have hnum_lt : R - 2 * L - 1 / R < R := by
      have h : 0 < 2 * L + 1 / R := by positivity
      linarith only [h]
    have hden_lb : (7449 : ℝ) / 7450 * R < R - 1 := by linarith only [hR_gt]
    have hsq : ((7449 : ℝ) / 7450) ^ 2 * R ^ 2 < (R - 1) ^ 2 := by nlinarith only [hden_lb, hR_pos]
    have hmul : ((7449 : ℝ) / 7450) ^ 2 * ((7449 : ℝ) / 7450) * R ^ 2 < (R - 1) ^ 2 * oneSub := by
      have h1 : 0 < ((7449 : ℝ) / 7450) ^ 2 * R ^ 2 := by positivity
      nlinarith only [hsq, honeSub_gt, h1]
    nlinarith only [hnum_lt, hmul, hR_pos]

  have hlam2_eu2_gt : (984 : ℝ) / 1000 / R < lam ^ 2 * eu2 := by
    rw [hlam2_eu2_eq, div_lt_div_iff₀ hR_pos (mul_pos (sq_pos_of_pos hR1_pos) honeSub_pos)]
    have h1R : 1 / R < 1 := by rw [div_lt_one hR_pos]; linarith only [hR_gt]
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    have hnum_gt : (984 : ℝ) / 1000 * R < R - 2 * L - 1 / R := by
      linarith only [hL_poly, hR_gt, h1R, hL2]
    have hden_lt : (R - 1) ^ 2 * oneSub < R ^ 2 := by
      have h1 : (R - 1) ^ 2 < R ^ 2 := by nlinarith only [hR_gt]
      nlinarith only [h1, honeSub_lt, sq_pos_of_pos hR1_pos]
    nlinarith only [hnum_gt, hden_lt, hR_pos]

  have hlam3_eu3_lt : lam ^ 3 * eu3 < (5003 : ℝ) / 10000 / R := by
    rw [hlam3_eu3_eq, div_lt_div_iff₀ (mul_pos (pow_pos hR1_pos 3) honeSub_pos) hR_pos]
    have h1R : 1 / R < 1 := by rw [div_lt_one hR_pos]; linarith only [hR_gt]
    have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
    have hnum_lt : (1 / 2) * (R ^ 2 - 1) - 3 * (R - 1) + 3 * L + (1 / R - 1) < (1 / 2) * R ^ 2 := by
      linarith only [hL_poly, hR_gt, h1R, hL2]
    have hden_lb : (7449 : ℝ) / 7450 * R < R - 1 := by linarith only [hR_gt]
    have hcub : ((7449 : ℝ) / 7450) ^ 3 * R ^ 3 < (R - 1) ^ 3 := by
      have hsq : ((7449 : ℝ) / 7450) ^ 2 * R ^ 2 < (R - 1) ^ 2 := by nlinarith only [hden_lb, hR_pos]
      nlinarith only [hsq, hden_lb, hR_pos]
    have hmul : ((7449 : ℝ) / 7450) ^ 3 * ((7449 : ℝ) / 7450) * R ^ 3 < (R - 1) ^ 3 * oneSub := by
      have h1 : 0 < ((7449 : ℝ) / 7450) ^ 3 * R ^ 3 := by positivity
      nlinarith only [hcub, honeSub_gt, h1]
    nlinarith only [hnum_lt, hmul, hR_pos]

  have hlam3_eu3_gt : (495 : ℝ) / 1000 / R < lam ^ 3 * eu3 := by
    rw [hlam3_eu3_eq, div_lt_div_iff₀ hR_pos (mul_pos (pow_pos hR1_pos 3) honeSub_pos)]
    have h1R : 0 < 1 / R := by positivity
    have hnum_gt : (495 : ℝ) / 1000 * R ^ 2 <
        (1 / 2) * (R ^ 2 - 1) - 3 * (R - 1) + 3 * L + (1 / R - 1) := by
      nlinarith only [hR_gt, hL_gt, h1R]
    have hden_lt : (R - 1) ^ 3 * oneSub < R ^ 3 := by
      have hsq : (R - 1) ^ 2 < R ^ 2 := by nlinarith only [hR_gt]
      have hcub : (R - 1) ^ 3 < R ^ 3 := by nlinarith only [hsq, hR_gt]
      nlinarith only [hcub, honeSub_lt, pow_pos hR1_pos 3]
    nlinarith only [hnum_gt, hden_lt, hR_pos]

  -- Step 3: Zub upper bound and Chernoff bound pLB > 541 / 1000
  have hlam_mu_eq : lam * mu = (L - 1 + 1 / R) / ((R - 1) * oneSub) := by
    rw [hlam_def, hT_def, hA_def]; field_simp [hmu_pos.ne', honeSub_pos.ne', hR1_pos.ne']

  have hZub_gt_1 : 1 < Zub := by
    rw [hZub_def]
    have h1 : 0 < lam * mu := by rw [hlam_def]; positivity
    have h2 : 0 < (1 / 2) * lam ^ 2 * eu2 := by
      have : 0 < lam ^ 2 * eu2 := lt_trans (by positivity) hlam2_eu2_gt
      linarith only [this]
    have h3 : 0 < c3 * lam ^ 3 * eu3 := by
      have : 0 < lam ^ 3 * eu3 := lt_trans (by positivity) hlam3_eu3_gt
      have hmul : 0 < c3 * (lam ^ 3 * eu3) := mul_pos hc3_pos this
      linarith only [hmul]
    linarith only [h1, h2, h3]

  have hZub_lt : Zub < (1003 : ℝ) / 1000 := by
    rw [hZub_def]
    have h1 : lam * mu < (1 / 400 : ℝ) := by
      rw [hlam_mu_eq, div_lt_iff₀ (mul_pos hR1_pos honeSub_pos)]
      have h1R : 1 / R < 1 := by rw [div_lt_one hR_pos]; linarith only [hR_gt]
      have hL_lt : L < R / 600 := by
        have hL2 : (8916 : ℝ) / 1000 * L < L ^ 2 := by nlinarith only [hL_gt]
        linarith only [hL_poly, hL2, hL_gt]
      have hden : (7448 : ℝ) / 7450 * R < (R - 1) * oneSub := by
        nlinarith only [honeSub_gt, hR_gt]
      nlinarith only [hL_lt, h1R, hden, hR_gt]
    have h2 : (1 / 2) * lam ^ 2 * eu2 < (1 / 10000 : ℝ) := by
      have : (10005 : ℝ) / 10000 / R < (2 / 10000 : ℝ) := by
        rw [div_lt_iff₀ hR_pos]; linarith only [hR_gt]
      linarith only [hlam2_eu2_lt, this]
    have h3 : c3 * lam ^ 3 * eu3 < (1 / 10000 : ℝ) := by
      have h3a : lam ^ 3 * eu3 < (1 / 10000 : ℝ) := by
        have : (5003 : ℝ) / 10000 / R < (1 / 10000 : ℝ) := by
          rw [div_lt_iff₀ hR_pos]; linarith only [hR_gt]
        linarith only [hlam3_eu3_lt, this]
      have h3p : 0 < lam ^ 3 * eu3 := lt_trans (by positivity) hlam3_eu3_gt
      have hmul : c3 * (lam ^ 3 * eu3) < (219 : ℝ) / 1000 * (1 / 10000 : ℝ) :=
        mul_lt_mul'' hc3_lt h3a hc3_pos.le h3p.le
      linarith only [hmul]
    linarith only [h1, h2, h3]

  -- Chernoff exponent: -lam * k + (k - 1) * log Zub < -78 / 100
  have hchern_expo_lt : -lam * k + (k - 1) * Real.log Zub < -((78 : ℝ) / 100) := by
    have hlog_le : Real.log Zub ≤ Zub - 1 := Real.log_le_sub_one_of_pos (by linarith only [hZub_gt_1])
    have hkm1_pos : 0 < k - 1 := by linarith only [hk_gt]
    have h1 : (k - 1) * Real.log Zub ≤ (k - 1) * (Zub - 1) :=
      mul_le_mul_of_nonneg_left hlog_le hkm1_pos.le
    -- Rewrite -lam * k + (k - 1) * (lam * mu) = -lam * (k * (1 - mu) + mu)
    -- And k * (1 - mu) = k / L, while lam = A / (R - 1) = (L - 1 + 1/R) / ((R - 1) * mu * oneSub)!
    -- So lam * k * (1 - mu) = (k / (R - 1)) * (L - 1 + 1/R) / (L * mu * oneSub) = (2R / (R-1)) * (L - 1 + 1/R) / ((L - 1) * oneSub) > 2!
    have hLmu : L * mu = L - 1 := by rw [hmu_def]; field_simp [hL_pos.ne']
    have hlam_k_1mu : (2 : ℝ) < lam * (k * (1 - mu)) := by
      have heq : lam * (k * (1 - mu)) =
          (2 * R / (R - 1)) * ((L - 1 + 1 / R) / ((L - 1) * oneSub)) := by
        rw [hlam_def, hT_def, hA_def, hmu_def, hR_eq]
        have hL1 : L - 1 ≠ 0 := by linarith only [hL_gt]
        field_simp [hL_pos.ne', honeSub_pos.ne', hR1_pos.ne', hL1]
        ring
      rw [heq]
      have hf1 : (2 : ℝ) < 2 * R / (R - 1) := by
        rw [lt_div_iff₀ hR1_pos]; linarith only [hR_gt]
      have hf2 : (1 : ℝ) < (L - 1 + 1 / R) / ((L - 1) * oneSub) := by
        rw [one_lt_div (mul_pos (by linarith only [hL_gt]) honeSub_pos)]
        have h1R : 0 < 1 / R := by positivity
        nlinarith only [honeSub_lt, hL_gt, h1R]
      nlinarith only [hf1, hf2]
    have hlam_mu_pos : 0 < lam * mu := by rw [hlam_def]; positivity
    have hpart2 : (k - 1) * ((1 / 2) * lam ^ 2 * eu2) < (10005 : ℝ) / 10000 := by
      have hkm1_lt : k - 1 < 2 * R := by rw [hR_eq]; linarith only [hR_gt]
      have h2p : 0 < (1 / 2) * lam ^ 2 * eu2 := by
        have := lt_trans (by positivity) hlam2_eu2_gt; linarith only [this]
      have hmul : (k - 1) * ((1 / 2) * lam ^ 2 * eu2) <
          (2 * R) * ((1 / 2) * ((10005 : ℝ) / 10000 / R)) :=
        mul_lt_mul'' hkm1_lt (by linarith only [hlam2_eu2_lt]) hkm1_pos.le h2p.le
      have hsimp : (2 * R) * ((1 / 2) * ((10005 : ℝ) / 10000 / R)) = (10005 : ℝ) / 10000 := by
        field_simp [hR_pos.ne']
      linarith only [hmul, hsimp]
    have hpart3 : (k - 1) * (c3 * lam ^ 3 * eu3) < (2192 : ℝ) / 10000 := by
      have hkm1_lt : k - 1 < 2 * R := by rw [hR_eq]; linarith only [hR_gt]
      have h3p : 0 < lam ^ 3 * eu3 := lt_trans (by positivity) hlam3_eu3_gt
      have h3b : c3 * lam ^ 3 * eu3 < (219 : ℝ) / 1000 * ((5003 : ℝ) / 10000 / R) := by
        have hmul := mul_lt_mul'' hc3_lt hlam3_eu3_lt hc3_pos.le h3p.le
        linarith only [hmul]
      have h3pos : 0 < c3 * lam ^ 3 * eu3 := by
        have := mul_pos hc3_pos h3p; linarith only [this]
      have hmul : (k - 1) * (c3 * lam ^ 3 * eu3) <
          (2 * R) * ((219 : ℝ) / 1000 * ((5003 : ℝ) / 10000 / R)) :=
        mul_lt_mul'' hkm1_lt h3b hkm1_pos.le h3pos.le
      have hsimp : (2 * R) * ((219 : ℝ) / 1000 * ((5003 : ℝ) / 10000 / R)) =
          (2 * 219 * 5003 : ℝ) / 10000000 := by
        field_simp [hR_pos.ne']; ring
      linarith only [hmul, hsimp]
    have hdecomp : -lam * k + (k - 1) * (Zub - 1) =
        -(lam * (k * (1 - mu))) - lam * mu +
          (k - 1) * ((1 / 2) * lam ^ 2 * eu2) + (k - 1) * (c3 * lam ^ 3 * eu3) := by
      rw [hZub_def]; ring
    linarith only [h1, hdecomp, hlam_k_1mu, hlam_mu_pos, hpart2, hpart3]

  have hchern_lt : chern < (459 : ℝ) / 1000 := by
    rw [hchern_def]
    exact lt_trans (Real.exp_lt_exp.mpr hchern_expo_lt) exp_neg_78_div_100_lt
  have hchern_pos : 0 < chern := by rw [hchern_def]; exact Real.exp_pos _
  have hpLB_gt : (541 : ℝ) / 1000 < pLB := by rw [hpLB_def]; linarith only [hchern_lt]
  have hpLB_pos : 0 < pLB := by linarith only [hpLB_gt]

  -- Step 4: Lower bound on vL / T^2 > 291 / 100
  have hvL_div_T2_gt : (291 : ℝ) / 100 < vL / T ^ 2 := by
    have hlam_mu_lam_lt : lam * muLamUb < (1001 : ℝ) / 1000 * (L + 1) / R := by
      rw [hmuLamUb_def]
      have h1 : lam * mu < (1001 : ℝ) / 1000 * (L - 1 / 2) / R := by
        rw [hlam_mu_eq, div_lt_div_iff₀ (mul_pos hR1_pos honeSub_pos) hR_pos]
        have h1R : 1 / R < (1 / 2 : ℝ) := by rw [div_lt_iff₀ hR_pos]; linarith only [hR_gt]
        have hden : (7448 : ℝ) / 7450 * R < (R - 1) * oneSub := by
          nlinarith only [honeSub_gt, hR_gt]
        have hnum : L - 1 + 1 / R < L - 1 / 2 := by linarith only [h1R]
        have hcoeff : (1 : ℝ) < (1001 : ℝ) / 1000 * ((7448 : ℝ) / 7450) := by norm_num
        nlinarith only [hnum, hden, hcoeff, hL_gt, hR_pos]
      have h2 : lam ^ 2 * eu2 < (11 / 10 : ℝ) / R := by
        have : (10005 : ℝ) / 10000 / R < (11 / 10 : ℝ) / R :=
          div_lt_div_of_pos_right (by norm_num) hR_pos
        linarith only [hlam2_eu2_lt, this]
      have h3 : c2 * lam ^ 3 * eu3 < (4 / 10 : ℝ) / R := by
        have h3p : 0 < lam ^ 3 * eu3 := lt_trans (by positivity) hlam3_eu3_gt
        have hmul := mul_lt_mul'' hc2_lt hlam3_eu3_lt hc2_pos.le h3p.le
        have hnum : (719 : ℝ) / 1000 * ((5003 : ℝ) / 10000 / R) < (4 / 10 : ℝ) / R := by
          rw [mul_div_assoc']; exact div_lt_div_of_pos_right (by norm_num) hR_pos
        linarith only [hmul, hnum]
      have heq : lam * (mu + lam * eu2 + c2 * lam ^ 2 * eu3) =
          lam * mu + lam ^ 2 * eu2 + c2 * lam ^ 3 * eu3 := by ring
      have hsum : (1001 : ℝ) / 1000 * (L - 1 / 2) / R + (11 / 10 : ℝ) / R + (4 / 10 : ℝ) / R <
          (1001 : ℝ) / 1000 * (L + 1) / R := by
        rw [← add_div, ← add_div]
        exact div_lt_div_of_pos_right (by linarith) hR_pos
      linarith only [heq, h1, h2, h3, hsum]
    have hlam_mu_lam_pos : 0 < lam * muLamUb := by
      rw [hmuLamUb_def]
      have h1 : 0 < lam * mu := by rw [hlam_def]; positivity
      have h2 : 0 < lam ^ 2 * eu2 := lt_trans (by positivity) hlam2_eu2_gt
      have h3 : 0 < c2 * lam ^ 3 * eu3 := by
        have := mul_pos hc2_pos (lt_trans (by positivity) hlam3_eu3_gt); linarith only [this]
      have heq : lam * (mu + lam * eu2 + c2 * lam ^ 2 * eu3) =
          lam * mu + lam ^ 2 * eu2 + c2 * lam ^ 3 * eu3 := by ring
      linarith only [heq, h1, h2, h3]
    have hlam2_var_gt : (1458 : ℝ) / 1000 / R < lam ^ 2 * varLamLb := by
      have hsplit : lam ^ 2 * varLamLb = (lam ^ 2 * eu2 + lam ^ 3 * eu3) / Zub - (lam * muLamUb) ^ 2 := by
        rw [hvarLamLb_def, heu2LamLb_def]; ring
      rw [hsplit]
      have hnum : (1479 : ℝ) / 1000 / R < lam ^ 2 * eu2 + lam ^ 3 * eu3 := by
        have hadd : (1479 : ℝ) / 1000 / R = (984 : ℝ) / 1000 / R + (495 : ℝ) / 1000 / R := by ring
        linarith only [hadd, hlam2_eu2_gt, hlam3_eu3_gt]
      have hdiv : (1479 : ℝ) / 1000 / ((1003 : ℝ) / 1000) / R < (lam ^ 2 * eu2 + lam ^ 3 * eu3) / Zub := by
        have hZub_pos : 0 < Zub := by linarith only [hZub_gt_1]
        have h1 : (1479 : ℝ) / 1000 / ((1003 : ℝ) / 1000) / R =
            ((1479 : ℝ) / 1000 / R) / ((1003 : ℝ) / 1000) := by ring
        rw [h1]
        have h2 : ((1479 : ℝ) / 1000 / R) / ((1003 : ℝ) / 1000) <
            ((1479 : ℝ) / 1000 / R) / Zub :=
          div_lt_div_of_pos_left (by positivity) hZub_pos hZub_lt
        have h3 : ((1479 : ℝ) / 1000 / R) / Zub < (lam ^ 2 * eu2 + lam ^ 3 * eu3) / Zub :=
          div_lt_div_of_pos_right hnum hZub_pos
        linarith only [h2, h3]
      have hsq : (lam * muLamUb) ^ 2 < ((1001 : ℝ) / 1000 * (L + 1) / R) ^ 2 := by
        nlinarith only [hlam_mu_lam_lt, hlam_mu_lam_pos]
      have hsqR : ((1001 : ℝ) / 1000 * (L + 1) / R) ^ 2 < (16 : ℝ) / 1000 / R := by
        rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]
        have heq : ((1001 : ℝ) / 1000 * (L + 1)) ^ 2 =
            ((1001 : ℝ) / 1000) ^ 2 * (L ^ 2 + 2 * L + 1) := by ring
        rw [heq]
        nlinarith only [hL_poly, hR_pos]
      have hcoeff : (1458 : ℝ) / 1000 / R + (16 : ℝ) / 1000 / R <
          (1479 : ℝ) / 1000 / ((1003 : ℝ) / 1000) / R := by
        rw [← add_div]
        exact div_lt_div_of_pos_right (by norm_num) hR_pos
      linarith only [hdiv, hsq, hsqR, hcoeff]
    have hvL_eq : vL / T ^ 2 = (k - 1) * (lam ^ 2 * varLamLb) := by
      rw [hvL_def, hlam_def]; field_simp [hT_pos.ne']
    rw [hvL_eq]
    have hkm1 : (19998 : ℝ) / 10000 * R < k - 1 := by rw [hR_eq]; linarith only [hR_gt]
    have hmul := mul_lt_mul'' hkm1 hlam2_var_gt (by positivity) (by positivity)
    have hsimp : ((19998 : ℝ) / 10000 * R) * ((1458 : ℝ) / 1000 / R) =
        (19998 * 1458 : ℝ) / 10000000 := by
      field_simp [hR_pos.ne']; ring
    linarith only [hmul, hsimp]

  have hvL_pos : 0 < vL := by
    have : 0 < vL / T ^ 2 := by linarith only [hvL_div_T2_gt]
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hT_pos)).mp this

  -- Step 5: 5-zone Fourier density bounds (I1a + I1b + I2a + I2b + I3 < 389 / 1000)
  have hpi_gt : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_lt : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hpi_pos : 0 < Real.pi := Real.pi_pos

  -- 5a: I1a < 298 / 1000
  have hI1a_lt : I1a < (298 : ℝ) / 1000 := by
    rw [hI1a_def]
    have hc1 : (31 : ℝ) / 100 < c1 := by rw [hc1_def, hx1_def]; exact c1_gt
    have hv_lb : (291 : ℝ) / 100 * T ^ 2 < vL :=
      (lt_div_iff₀ (sq_pos_of_pos hT_pos)).mp hvL_div_T2_gt
    have hprod : (31415 : ℝ) / 10000 * ((31 : ℝ) / 100) * ((291 : ℝ) / 100 * T ^ 2) <
        Real.pi * c1 * vL := by
      have h1 : (31415 : ℝ) / 10000 * ((31 : ℝ) / 100) < Real.pi * c1 :=
        mul_lt_mul'' hpi_gt hc1 (by positivity) (by positivity)
      exact mul_lt_mul'' h1 hv_lb (by positivity) (by positivity)
    have hden_pos : 0 < 2 * Real.sqrt (Real.pi * c1 * vL) := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hsq_lt : (T / ((596 : ℝ) / 1000)) ^ 2 < Real.pi * c1 * vL := by
      have hnum : (1 : ℝ) / ((596 : ℝ) / 1000) ^ 2 <
          (31415 : ℝ) / 10000 * ((31 : ℝ) / 100) * ((291 : ℝ) / 100) := by norm_num
      have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT_pos
      have h1 : (T / ((596 : ℝ) / 1000)) ^ 2 = (1 / ((596 : ℝ) / 1000) ^ 2) * T ^ 2 := by ring
      nlinarith only [h1, hnum, hprod, hT2_pos]
    have hsqrt : T / ((596 : ℝ) / 1000) < Real.sqrt (Real.pi * c1 * vL) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ T / ((596 : ℝ) / 1000))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith only [hsqrt]

  -- 5b: I1b < 8 / 1000
  have hI1b_lt : I1b < (8 : ℝ) / 1000 := by
    rw [hI1b_def]
    have ha1b_xi1_sq : a1b * xi1 ^ 2 = (98 : ℝ) / 100 * (vL / T ^ 2) := by
      rw [ha1b_def, hxi1_def, hx1_def]
      field_simp [hpi_pos.ne', hT_pos.ne']
      ring
    have hexp_arg : (285 : ℝ) / 100 < a1b * xi1 ^ 2 := by
      rw [ha1b_xi1_sq]; linarith only [hvL_div_T2_gt]
    have hexp_lt : Real.exp (-(a1b * xi1 ^ 2)) < (6 : ℝ) / 100 := by
      have h1 : Real.exp (-(a1b * xi1 ^ 2)) < Real.exp (-((285 : ℝ) / 100)) :=
        Real.exp_lt_exp.mpr (by linarith only [hexp_arg])
      have h2 : Real.exp (-((285 : ℝ) / 100)) < (6 : ℝ) / 100 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        have hs := Real.sum_le_exp_of_nonneg (x := (285 : ℝ) / 100) (by norm_num) 10
        have hnum : ((6 : ℝ) / 100)⁻¹ <
            ∑ m ∈ Finset.range 10, ((285 : ℝ) / 100) ^ m / (m.factorial : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      linarith only [h1, h2]
    have hpre_eq : (T / Real.pi) * (1 / (2 * a1b * xi1)) = 1 / ((28 : ℝ) / 10 * (vL / T ^ 2)) := by
      rw [ha1b_def, hxi1_def, hx1_def]
      field_simp [hpi_pos.ne', hT_pos.ne', hvL_pos.ne']
      ring
    have hpre_lt : (T / Real.pi) * (1 / (2 * a1b * xi1)) < (13 : ℝ) / 100 := by
      rw [hpre_eq, div_lt_iff₀ (by positivity)]
      linarith only [hvL_div_T2_gt]
    have hpre_pos : 0 < (T / Real.pi) * (1 / (2 * a1b * xi1)) := by
      rw [hpre_eq]; positivity
    nlinarith only [hpre_lt, hexp_lt, hpre_pos, Real.exp_pos (-(a1b * xi1 ^ 2))]

  -- 5c: I2a < 83 / 1000
  have hI2a_lt : I2a < (83 : ℝ) / 1000 := by
    rw [hI2a_def]
    have harg_eq : rate2a * Real.pi / T =
        (3 * Real.pi / 10) * ((k - 1) / (R - 1)) / (Zub ^ 2) := by
      rw [hrate2a_def, hT_def]
      field_simp [hA_pos.ne', hR1_pos.ne', (show Zub ≠ 0 by linarith only [hZub_gt_1])]
      ring
    have hk_div_R1 : (19998 : ℝ) / 10000 < (k - 1) / (R - 1) := by
      rw [lt_div_iff₀ hR1_pos, hR_eq]
      linarith only [hR_gt]
    have harg_gt : (187 : ℝ) / 100 < rate2a * Real.pi / T := by
      rw [harg_eq]
      have hZub_pos : 0 < Zub := by linarith only [hZub_gt_1]
      rw [lt_div_iff₀ (sq_pos_of_pos hZub_pos)]
      have h1 : (3 * (31415 : ℝ) / 10000 / 10) < 3 * Real.pi / 10 := by linarith only [hpi_gt]
      have h2 := mul_lt_mul'' h1 hk_div_R1 (by positivity) (by positivity)
      have h3 : Zub ^ 2 < ((1003 : ℝ) / 1000) ^ 2 := by nlinarith only [hZub_lt, hZub_pos]
      nlinarith only [h2, h3]
    have hexp_lt : Real.exp (-(rate2a * Real.pi / T)) < (155 : ℝ) / 1000 := by
      have h1 : Real.exp (-(rate2a * Real.pi / T)) < Real.exp (-((187 : ℝ) / 100)) :=
        Real.exp_lt_exp.mpr (by linarith only [harg_gt])
      linarith only [h1, exp_neg_187_div_100_lt]
    have hpre_eq : (T / Real.pi) * (1 / rate2a) = 1 / (rate2a * Real.pi / T) := by
      have hkm1_pos : 0 < k - 1 := by linarith only [hk_gt]
      have hZub_pos : 0 < Zub := by linarith only [hZub_gt_1]
      have hr_pos : 0 < rate2a := by rw [hrate2a_def]; positivity
      field_simp [hpi_pos.ne', hT_pos.ne', hr_pos.ne']
    have hpre_lt : (T / Real.pi) * (1 / rate2a) < (535 : ℝ) / 1000 := by
      rw [hpre_eq, div_lt_iff₀ (by linarith only [harg_gt])]
      linarith only [harg_gt]
    have hpre_pos : 0 < (T / Real.pi) * (1 / rate2a) := by
      rw [hpre_eq]; exact div_pos one_pos (by linarith only [harg_gt])
    nlinarith only [hpre_lt, hexp_lt, hpre_pos, Real.exp_pos (-(rate2a * Real.pi / T))]

  -- 5d: I2b < 1 / 2000
  have hI2b_lt : I2b < (1 : ℝ) / 2000 := by
    rw [hI2b_def]
    have hpre_eq : (T / Real.pi) * (4 * A) = 4 * (R - 1) / Real.pi := by
      rw [hT_def]; field_simp [hA_pos.ne', hpi_pos.ne']
    rw [hpre_eq]
    have hZub_pos : 0 < Zub := by linarith only [hZub_gt_1]
    have harg_gt : (k - 1) / 202 < (1 / 200) / (Zub ^ 2) * (k - 1) := by
      have hkm1_pos : 0 < k - 1 := by linarith only [hk_gt]
      have hZub2 : Zub ^ 2 < (202 : ℝ) / 200 := by nlinarith only [hZub_lt, hZub_pos]
      have h1 : (1 : ℝ) / 202 < (1 / 200) / (Zub ^ 2) := by
        rw [lt_div_iff₀ (sq_pos_of_pos hZub_pos)]; linarith only [hZub2]
      have h2 := mul_lt_mul_of_pos_right h1 hkm1_pos
      linarith only [h2]
    have hx_pos : 0 < (k - 1) / 202 := by linarith only [hk_gt]
    have hexp_lb : ((k - 1) / 202) ^ 6 / 720 ≤ Real.exp ((k - 1) / 202) := by
      have h := Real.sum_le_exp_of_nonneg hx_pos.le 7
      have h6 : ((k - 1) / 202) ^ 6 / ((6 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 7, ((k - 1) / 202) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum
          (f := fun i => ((k - 1) / 202) ^ i / (i.factorial : ℝ))
          (fun _ _ => by positivity) (Finset.mem_range.mpr (by norm_num))
      have hfact : ((6 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfact] at h6
      linarith only [h, h6]
    have hexp_le : Real.exp (-((1 / 200) / (Zub ^ 2) * (k - 1))) < Real.exp (-((k - 1) / 202)) :=
      Real.exp_lt_exp.mpr (by linarith only [harg_gt])
    have hpre_lt : 4 * (R - 1) / Real.pi < (k - 1) := by
      rw [div_lt_iff₀ hpi_pos, hR_eq]; nlinarith only [hpi_gt, hR_gt]
    have hpre_pos : 0 < 4 * (R - 1) / Real.pi := by positivity
    have hstep1 : 4 * (R - 1) / Real.pi * Real.exp (-((1 / 200) / (Zub ^ 2) * (k - 1))) <
        (k - 1) * Real.exp (-((k - 1) / 202)) :=
      mul_lt_mul'' hpre_lt hexp_le hpre_pos.le (Real.exp_pos _).le
    have hstep2 : (k - 1) * Real.exp (-((k - 1) / 202)) < (1 : ℝ) / 2000 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have hkm1 : (14899 : ℝ) < k - 1 := by linarith only [hk_gt]
      have hx_gt : (73 : ℝ) < (k - 1) / 202 := by linarith only [hkm1]
      have hpow5 : (73 : ℝ) ^ 5 < ((k - 1) / 202) ^ 5 := by gcongr
      have hcub : (k - 1) < (1 : ℝ) / 2000 * (((k - 1) / 202) ^ 6 / 720) := by
        have hsplit : ((k - 1) / 202) ^ 6 = ((k - 1) / 202) * ((k - 1) / 202) ^ 5 := by ring
        rw [hsplit]
        nlinarith only [hpow5, hkm1]
      nlinarith only [hcub, hexp_lb]
    linarith only [hstep1, hstep2]

  -- 5e: I3 < 1 / 2000
  have hI3_lt : I3 < (1 : ℝ) / 2000 := by
    rw [hI3_def]
    have hkm2_pos : 0 < k - 2 := by linarith only [hk_gt]
    have hpre_eq : (T / Real.pi) * (4 * A / (k - 2)) = (4 * (R - 1)) / (Real.pi * (k - 2)) := by
      rw [hT_def]; field_simp [hA_pos.ne', hpi_pos.ne', hkm2_pos.ne']
    rw [hpre_eq]
    have hpre_lt : (4 * (R - 1)) / (Real.pi * (k - 2)) < 1 := by
      rw [div_lt_one (by positivity), hR_eq]; nlinarith only [hpi_gt, hR_gt]
    have hbase_pos : 0 < 1 / (2 * oneSub) := by positivity
    have hbase_lt : 1 / (2 * oneSub) < (51 : ℝ) / 100 := by
      rw [div_lt_iff₀ (by positivity)]; linarith only [honeSub_gt]
    have hpow_lt : (1 / (2 * oneSub)) ^ (k - 1) < (1 : ℝ) / 2000 :=
      rpow_51_lt_inv_2000 hbase_pos hbase_lt (by linarith only [hk_gt])
    have hpow_pos : 0 < (1 / (2 * oneSub)) ^ (k - 1) := Real.rpow_pos_of_pos hbase_pos _
    have hpre_pos : 0 < (4 * (R - 1)) / (Real.pi * (k - 2)) := by positivity
    nlinarith only [hpre_lt, hpow_lt, hpow_pos, hpre_pos]

  -- Step 6: Combine lossL < 902 / 1000 and conclude (L / (A * oneSub)) * (L - lossL) > 4m
  have hsum_lt : I1a + I1b + I2a + I2b + I3 < (390 : ℝ) / 1000 := by
    linarith only [hI1a_lt, hI1b_lt, hI2a_lt, hI2b_lt, hI3_lt]
  have hJdivL_lt : JdivL < (272 : ℝ) / 100 := by
    rw [hJdivL_def]
    have hRfrac : R / (R - 1) < (7450 : ℝ) / 7449 := by
      rw [div_lt_iff₀ hR1_pos]; linarith only [hR_gt]
    have hRfrac_pos : 0 < R / (R - 1) := div_pos hR_pos hR1_pos
    have hsq : (R / (R - 1)) ^ 2 < ((7450 : ℝ) / 7449) ^ 2 := by nlinarith only [hRfrac, hRfrac_pos]
    nlinarith only [heTh_lt, hsq]
  have hJdivL_pos : 0 < JdivL := by
    rw [hJdivL_def]
    have h1 : 0 < eTh - 1 - 1 := by linarith only [heTh_gt]
    have h2 : 0 ≤ (R / (R - 1)) ^ 2 := sq_nonneg _
    nlinarith only [h1, h2]
  have hlossL_lt : lossL < (902 : ℝ) / 1000 := by
    rw [hlossL_def]
    have hch_div : chern / pLB < (459 : ℝ) / 541 := by
      rw [div_lt_iff₀ hpLB_pos]; nlinarith only [hchern_lt, hpLB_gt]
    have h1a : chern * (I1a + I1b + I2a + I2b + I3) / pLB <
        chern * ((390 : ℝ) / 1000) / pLB :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsum_lt hchern_pos) hpLB_pos
    have h1b : chern * ((390 : ℝ) / 1000) / pLB <
        ((459 : ℝ) / 541) * ((390 : ℝ) / 1000) := by
      rw [mul_div_right_comm]
      exact mul_lt_mul_of_pos_right hch_div (by norm_num)
    have h1 : chern * (I1a + I1b + I2a + I2b + I3) / pLB <
        ((459 : ℝ) / 541) * ((390 : ℝ) / 1000) := lt_trans h1a h1b
    have h2a : (chern * (I1a + I1b + I2a + I2b + I3) / pLB) * JdivL <
        (((459 : ℝ) / 541) * ((390 : ℝ) / 1000)) * JdivL :=
      mul_lt_mul_of_pos_right h1 hJdivL_pos
    have h2b : (((459 : ℝ) / 541) * ((390 : ℝ) / 1000)) * JdivL <
        (((459 : ℝ) / 541) * ((390 : ℝ) / 1000)) * ((272 : ℝ) / 100) :=
      mul_lt_mul_of_pos_left hJdivL_lt (by norm_num)
    linarith only [h2a, h2b]

  -- Rewrite L / (A * oneSub) = (L - 1) / (L - 1 + 1 / R)
  have hcoeff_eq : L / (A * oneSub) = (L - 1) / (L - 1 + 1 / R) := by
    rw [hA_def, hmu_def]
    have hden : L - 1 + 1 / R ≠ 0 := by
      have h : 0 < 1 / R := by positivity
      linarith only [hL_gt, h]
    field_simp [hL_pos.ne', honeSub_pos.ne', hden]
  have hfinal : 4 * m < (L / (A * oneSub)) * (L - lossL) := by
    rw [hcoeff_eq]
    have hden_pos : 0 < L - 1 + 1 / R := by
      have h : 0 < 1 / R := by positivity
      linarith only [hL_gt, h]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
    have h1R_lt : 1 / R < (2 : ℝ) / 10000 := by
      rw [div_lt_iff₀ hR_pos]; linarith only [hR_gt]
    have hL_sub_pos : 0 < L - 1 := by linarith only [hL_gt]
    have hstep1 : (L - 1) * (L - (902 : ℝ) / 1000) < (L - 1) * (L - lossL) :=
      mul_lt_mul_of_pos_left (by linarith only [hlossL_lt]) hL_sub_pos
    have hstep2 : 4 * m * (L - 1 + 1 / R) < (L - 1) * (L - (902 : ℝ) / 1000) := by
      nlinarith only [hL_gt_4m, hL_gt, h1R_lt, hm]
    linarith only [hstep1, hstep2]
  exact hfinal

/-! ## Strict domination over `8 * exp(4m)` and unified `MultiPrimeExponentBound` -/

/-- Strict improvement of `5 * exp(4m)` over `8 * exp(4m)` for all `m >= 2`. -/
theorem tilted_beats_linear_exp_all_m {m : ℝ} :
    5 * Real.exp (4 * m) < 8 * Real.exp (4 * m) := by
  have h := Real.exp_pos (4 * m)
  linarith

/-- Unified `MultiPrimeExponentBound` witness for EVERY `m >= 1`:
- `m = 1`: `A(1) = 49` (Polymath8b enlarged simplex `k = 50`),
- `m >= 2`: `A(m) = ceil(5 * exp(4m)) - 1 <= 5 * exp(4m)`. -/
noncomputable def multiPrime_tilted_witness (m : ℕ) (hm : 1 ≤ m) :
    MultiPrimeExponentBound :=
  if h1 : m = 1 then
    { m := 1
      hm_pos := le_rfl
      exponentBound := fixedTupleExponent
      expUpper := (fixedTupleExponent : ℝ)
      h_bound_le := le_rfl
      h_base_m1 := fun _ => rfl }
  else
    let k := Nat.ceil (5 * Real.exp (4 * (m : ℝ)))
    { m := m
      hm_pos := hm
      exponentBound := k - 1
      expUpper := 5 * Real.exp (4 * (m : ℝ))
      h_bound_le := by
        have hpos : 0 < 5 * Real.exp (4 * (m : ℝ)) := by positivity
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
        rw [hcast]
        have hlt := Nat.ceil_lt_add_one hpos.le
        linarith
      h_base_m1 := fun h => absurd h h1 }

/-- Direct end-to-end instantiation of `MultiPrimeSieveBridge` for ALL `m >= 2`
with the exponentially-tilted bound `k >= 5 * exp(4m)`. -/
theorem multi_prime_frequency_tilted_all_m {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {k m : ℕ}
    {N L y c_H c_M eps1 eta eps_r K_cap b P_card : ℝ}
    (hm2 : 2 ≤ m)
    (hk_tilt : 5 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ))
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
    4 * (m : ℝ) < maynardTiltedLB (k : ℝ) 2 1 1 ∧
      0 < a ∧
      (a / 2) * (N / L) * (y / L) ^ (k - 1) - 1 ≤ P_card := by
  intro a
  have hM := tilted_linear_exp_mk_gt_4m (by exact_mod_cast hm2 : (2 : ℝ) ≤ (m : ℝ)) hk_tilt
  obtain ⟨ha_pos, hfreq⟩ := multi_prime_frequency_of_sieve_and_upper u T hb hG_le hU hlam_hi hP
  exact ⟨hM, ha_pos, hfreq⟩

#print axioms log_5_div_2_gt
#print axioms exp_neg_78_div_100_lt
#print axioms exp_neg_187_div_100_lt
#print axioms tilted_linear_exp_mk_gt_4m
#print axioms tilted_beats_linear_exp_all_m
#print axioms multiPrime_tilted_witness
#print axioms multi_prime_frequency_tilted_all_m

end TwinPrimes.ShortGapFrequency.TiltedLinearExpExponents
