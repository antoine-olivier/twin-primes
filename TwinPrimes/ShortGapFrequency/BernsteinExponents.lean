import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TwinPrimes.Contracts.ShortGapContract
import TwinPrimes.ShortGapFrequency.WHCert48Bridge

/-!
# Explicit Multi-Prime Small-Gap Exponents via Bernstein's Inequality (All m >= 2)

Formal Lean 4 proof of the uniform explicit Maynard product-weight + Bernstein bound:
for every real `m >= 2` and every `k >= 10 * log(4m) * exp(4m)`, taking
`R = exp(4m + 1)` and `mu = 1 - 3 / (8m)` yields
  `M_k^{Bernstein}(k, R, mu) > 4m`.

This improves the prior `6 * m^2 * exp(4m)` bound (Chebyshev) to `10 * log(4m) * exp(4m)`
for EVERY `m >= 2` in a single unified proof (no finite case split), and connects directly
to `TwinPrimes.Contracts.ShortGap.MultiPrimeExponentBound` for all `m >= 1` (with `A(1) = 49`
at `m = 1` from Polymath8b's enlarged simplex).

@domain ShortGapFrequency
@role bernstein-multi-prime-exponents
@status proved
@requires ShortGapContract, WHCert48Bridge
@provides bernstein_mk_gt_4m, ten_log_lt_six_sq, multiPrime_bernstein_witness, bernstein_beats_chebyshev_all_m
@combines-with MultiPrimeExponents, SmallGapTransfer, WHCert48Bridge, ShortGapContract
-/

namespace TwinPrimes.ShortGapFrequency.BernsteinExponents

open TwinPrimes.Contracts.ShortGap

set_option autoImplicit false

/-- Exact Maynard product-weight + Bernstein lower bound functional. -/
noncomputable def maynardBernsteinLB (k m : ℝ) : ℝ :=
  let R := Real.exp (4 * m + 1)
  let mu := 1 - 3 / (8 * m)
  let L := Real.log (1 + R)
  let r := R / (1 + R)
  let c1 := L - r
  let A := ((1 + R) / R) * c1 / mu
  let T := R / A
  let eu2 := ((1 + R) / (A ^ 2 * R)) * (R - 2 * L + r)
  let var := eu2 - mu ^ 2
  let M := k * (1 - mu) + mu - T
  let b := T - mu
  let denom := 2 * ((k - 1) * var + b * M / 3)
  let expo := M ^ 2 / denom
  let main := mu * L ^ 2 / c1
  main * (1 - Real.exp (-expo))

/-- `2.079 < log 8` (via `exp 2.079 < 8` from `e < 2.7183`). -/
theorem log_eight_gt : (2079 : ℝ) / 1000 < Real.log 8 := by
  have he : Real.exp 1 < (27183 : ℝ) / 10000 := by
    have h := Real.exp_one_lt_d9
    linarith
  -- Actually `log 8 = 3 * log 2`, and `Real.log_two_gt_d9 : 0.6931471803 < Real.log 2`!
  have h2 : (6931 : ℝ) / 10000 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

/-- For `m >= 2`, `2 < log (4 * m)`. -/
theorem two_lt_log_four_m {m : ℝ} (hm : 2 ≤ m) : (2 : ℝ) < Real.log (4 * m) := by
  have h8 : (8 : ℝ) ≤ 4 * m := by linarith
  have hlog := Real.log_le_log (by norm_num) h8
  linarith [log_eight_gt]

/-- For `m >= 2`, `4 * m + 1 < log (1 + exp (4 * m + 1))`. -/
theorem log_one_add_R_gt (m : ℝ) :
    4 * m + 1 < Real.log (1 + Real.exp (4 * m + 1)) := by
  have hpos : 0 < Real.exp (4 * m + 1) := Real.exp_pos _
  have hlt : Real.exp (4 * m + 1) < 1 + Real.exp (4 * m + 1) := by linarith
  have hlog := Real.log_lt_log hpos hlt
  rwa [Real.log_exp] at hlog

/-- For `m >= 2`, `999 < exp (4 * m + 1)` (since `exp 9 > 2^9 = 512`, in fact `exp 1 > 2.718` so `exp 9 > 8000`). -/
theorem exp_four_m_add_one_gt_999 {m : ℝ} (hm : 2 ≤ m) :
    (999 : ℝ) < Real.exp (4 * m + 1) := by
  have he : (5 : ℝ) / 2 < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hpow : ((5 : ℝ) / 2) ^ (9 : ℕ) < Real.exp 9 := by
    have h1 : Real.exp 9 = (Real.exp 1) ^ (9 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hmono : Real.exp 9 ≤ Real.exp (4 * m + 1) :=
    Real.exp_le_exp.mpr (by linarith)
  have hnum : (999 : ℝ) < ((5 : ℝ) / 2) ^ (9 : ℕ) := by norm_num
  linarith

/-- For `m >= 2`, `999 / 1000 < R / (1 + R)` where `R = exp (4 * m + 1)`. -/
theorem r_gt_999_1000 {m : ℝ} (hm : 2 ≤ m) :
    (999 : ℝ) / 1000 < Real.exp (4 * m + 1) / (1 + Real.exp (4 * m + 1)) := by
  have hR := exp_four_m_add_one_gt_999 hm
  have hden : 0 < 1 + Real.exp (4 * m + 1) := by linarith
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Step 1 (main term): for `m >= 2`, `4 * m + 1 / 10 < mu * L^2 / c1`. -/
theorem main_term_gt {m : ℝ} (hm : 2 ≤ m) :
    let R := Real.exp (4 * m + 1)
    let mu := 1 - 3 / (8 * m)
    let L := Real.log (1 + R)
    let r := R / (1 + R)
    let c1 := L - r
    4 * m + (1 : ℝ) / 10 < mu * L ^ 2 / c1 := by
  intro R mu L r c1
  have hR_pos : 0 < R := Real.exp_pos _
  have hL : 4 * m + 1 < L := log_one_add_R_gt m
  have hr_lo : (999 : ℝ) / 1000 < r := r_gt_999_1000 hm
  have hr_hi : r < 1 := by
    change R / (1 + R) < 1
    rw [div_lt_one (by linarith)]
    linarith
  have hc1_pos : 0 < c1 := by linarith
  have hmu_pos : 0 < mu := by
    change 0 < 1 - 3 / (8 * m)
    have : 3 / (8 * m) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hfrac : L + r < L ^ 2 / c1 := by
    rw [lt_div_iff₀ hc1_pos]
    have : c1 = L - r := rfl
    nlinarith
  have hprod : mu * (4 * m + (1999 : ℝ) / 1000) < mu * (L ^ 2 / c1) := by
    apply mul_lt_mul_of_pos_left _ hmu_pos
    linarith
  have hmu_eq : mu * (4 * m + (1999 : ℝ) / 1000) =
      4 * m + (499 : ℝ) / 1000 - (5997 : ℝ) / (8000 * m) := by
    change (1 - 3 / (8 * m)) * (4 * m + 1999 / 1000) = _
    field_simp
    ring
  have hsmall : (5997 : ℝ) / (8000 * m) ≤ (375 : ℝ) / 1000 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmul_div : mu * L ^ 2 / c1 = mu * (L ^ 2 / c1) := mul_div_assoc mu (L ^ 2) c1
  linarith

/-- Step 2 (logarithmic comparison): for `m >= 2`, `log (40 * m + 1) < (11 / 5) * log (4 * m)`. -/
theorem log_40m_add_1_lt {m : ℝ} (hm : 2 ≤ m) :
    Real.log (40 * m + 1) < (11 : ℝ) / 5 * Real.log (4 * m) := by
  have h1 : 0 < 40 * m + 1 := by linarith
  have h2 : 0 < 4 * m := by linarith
  -- Equivalent to 5 * log (40m + 1) < 11 * log (4m), i.e., (40m + 1)^5 < (4m)^11
  have hpoly : (40 * m + 1) ^ (5 : ℕ) < (4 * m) ^ (11 : ℕ) := by
    have h41 : 40 * m + 1 ≤ 41 * m := by linarith
    have hpow5 : (40 * m + 1) ^ (5 : ℕ) ≤ (41 * m) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by linarith) h41 5
    have hm6 : (64 : ℝ) ≤ m ^ (6 : ℕ) := by
      have : (2 : ℝ) ^ (6 : ℕ) ≤ m ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hm 6
      linarith [show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num]
    have hm5_pos : 0 < m ^ (5 : ℕ) := pow_pos (by linarith) 5
    have hsplit : (4 * m) ^ (11 : ℕ) = (4194304 : ℝ) * m ^ (6 : ℕ) * m ^ (5 : ℕ) := by ring
    have hlhs : (41 * m) ^ (5 : ℕ) = (115856201 : ℝ) * m ^ (5 : ℕ) := by ring
    nlinarith
  have hlog := Real.log_lt_log (pow_pos h1 5) hpoly
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

set_option maxHeartbeats 400000 in
/-- Main theorem: for every real `m >= 2` and every `k >= 10 * log(4m) * exp(4m)`,
the Maynard product-weight + Bernstein lower bound strictly exceeds `4 * m`. -/
theorem bernstein_mk_gt_4m {m k : ℝ} (hm : 2 ≤ m)
    (hk : 10 * Real.log (4 * m) * Real.exp (4 * m) ≤ k) :
    4 * m < maynardBernsteinLB k m := by
  unfold maynardBernsteinLB
  dsimp only
  set E := Real.exp (4 * m) with hE_def
  set e1 := Real.exp 1 with he1_def
  set R := Real.exp (4 * m + 1) with hR_def
  set mu := 1 - 3 / (8 * m) with hmu_def
  set L := Real.log (1 + R) with hL_def
  set r := R / (1 + R) with hr_def
  set c1 := L - r with hc1_def
  set A := ((1 + R) / R) * c1 / mu with hA_def
  set T := R / A with hT_def
  set eu2 := ((1 + R) / (A ^ 2 * R)) * (R - 2 * L + r) with heu2_def
  set var := eu2 - mu ^ 2 with hvar_def
  set M := k * (1 - mu) + mu - T with hM_def
  set b := T - mu with hb_def
  set denom := 2 * ((k - 1) * var + b * M / 3) with hdenom_def
  set expo := M ^ 2 / denom with hexpo_def
  set main := mu * L ^ 2 / c1 with hmain_def
  -- Basic positivity & algebraic identities
  have hE_pos : 0 < E := Real.exp_pos _
  have he1_pos : 0 < e1 := Real.exp_pos _
  have he1_lt : e1 < (27183 : ℝ) / 10000 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hR_eq : R = e1 * E := by
    rw [hR_def, hE_def, he1_def, Real.exp_add, mul_comm]
  have hR_pos : 0 < R := Real.exp_pos _
  have h1R_pos : 0 < 1 + R := by linarith
  have hL_gt : 4 * m + 1 < L := log_one_add_R_gt m
  have hr_hi : r < 1 := by
    rw [hr_def, div_lt_one h1R_pos]
    linarith
  have hr_pos : 0 < r := div_pos hR_pos h1R_pos
  have hc1_gt : 4 * m < c1 := by linarith
  have hc1_pos : 0 < c1 := by linarith
  have hmu_pos : 0 < mu := by
    rw [hmu_def]
    have : 3 / (8 * m) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hmu_lt1 : mu < 1 := by
    rw [hmu_def]
    have : (0 : ℝ) < 3 / (8 * m) := by positivity
    linarith
  have hA_pos : 0 < A := by
    rw [hA_def]
    positivity
  -- Upper bound on T: T = mu * R^2 / ((1 + R) * c1) < R / (4 * m) = e1 * E / (4 * m)
  have hT_eq : T = mu * R ^ 2 / ((1 + R) * c1) := by
    rw [hT_def, hA_def]
    field_simp
  have hT_lt : T < e1 * E / (4 * m) := by
    rw [hT_eq, ← hR_eq]
    have h1 : mu * R ^ 2 < R * (1 + R) := by
      have hR2 : R ^ 2 < R * (1 + R) := by nlinarith only [hR_pos]
      have hmuR2 : mu * R ^ 2 < 1 * R ^ 2 := mul_lt_mul_of_pos_right hmu_lt1 (sq_pos_of_pos hR_pos)
      linarith
    have h2 : mu * R ^ 2 / ((1 + R) * c1) < R / c1 := by
      rw [div_lt_div_iff₀ (mul_pos h1R_pos hc1_pos) hc1_pos]
      have : mu * R ^ 2 * c1 < R * (1 + R) * c1 := mul_lt_mul_of_pos_right h1 hc1_pos
      linarith
    have h3 : R / c1 < R / (4 * m) := by
      rw [div_lt_div_iff₀ hc1_pos (by linarith)]
      exact mul_lt_mul_of_pos_left hc1_gt hR_pos
    exact lt_trans h2 h3
  -- Lower bound on T: T > mu (so b = T - mu > 0 and M < k * (1 - mu))
  have hlog_upper : L < 4 * m + 2 := by
    have h1R : 1 + R < e1 * R := by
      have : (2 : ℝ) < e1 := by linarith [Real.exp_one_gt_d9]
      have hR999 : (999 : ℝ) < R := exp_four_m_add_one_gt_999 hm
      nlinarith
    have hlog := Real.log_lt_log h1R_pos h1R
    rw [Real.log_mul he1_pos.ne' hR_pos.ne', he1_def, Real.log_exp, hR_def, Real.log_exp] at hlog
    linarith
  have hc1_lt : c1 < 4 * m + 2 := by linarith
  have hT_gt_mu : mu < T := by
    rw [hT_eq]
    have hR_gt_999 : (999 : ℝ) < R := exp_four_m_add_one_gt_999 hm
    -- Wait: we only need R^2 > (1 + R) * c1, i.e., R * (R / (1+R)) > 4m + 2
    -- Since R > e^(4m+1) > 4m + 2? Actually exp(x) >= 1 + x + x^2/2, for x = 4m+1 >= 9:
    -- exp(x) >= (5/2)^2 * exp(x - 2)? Even simpler: R > (4m + 2) * 2 = 8m + 4!
    have hR_gt_lin : 8 * m + 4 < R := by
      -- R = exp(4m+1) = exp(4m-7) * exp(8) >= (1 + (4m-7)) * (5/2)^8
      have h8 : ((5 : ℝ) / 2) ^ (8 : ℕ) < Real.exp 8 := by
        have he : (5 : ℝ) / 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 : Real.exp 8 = (Real.exp 1) ^ (8 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      have hlin : 1 + (4 * m - 7) ≤ Real.exp (4 * m - 7) := by
        have := Real.add_one_le_exp (4 * m - 7)
        linarith
      have hsplit : R = Real.exp (4 * m - 7) * Real.exp 8 := by
        rw [hR_def, ← Real.exp_add]; ring_nf
      have hnum : (1525 : ℝ) < ((5 : ℝ) / 2) ^ (8 : ℕ) := by norm_num
      have h4m7 : 1 ≤ 1 + (4 * m - 7) := by linarith
      rw [hsplit]
      nlinarith only [h8, hlin, hnum, h4m7, hm]
    have hr_lo : (999 : ℝ) / 1000 < r := r_gt_999_1000 hm
    have hR2 : (1 + R) * c1 < R ^ 2 := by
      have hrc : c1 < R * r := by
        have hmul : (999 : ℝ) / 1000 * R < R * r := by
          have := mul_lt_mul_of_pos_left hr_lo hR_pos
          linarith
        linarith only [hmul, hR_gt_lin, hc1_lt, hm]
      have hRr : R * r = R ^ 2 / (1 + R) := by rw [hr_def]; ring
      rw [hRr, lt_div_iff₀ h1R_pos] at hrc
      linarith only [hrc]
    rw [lt_div_iff₀ (mul_pos h1R_pos hc1_pos)]
    have := mul_lt_mul_of_pos_left hR2 hmu_pos
    linarith only [this]
  -- Upper bound on var: var < eu2 < (1 + R) / A^2 < R / c1^2 < e1 * E / (16 * m^2)
  have hvar_lt : var < e1 * E / (16 * m ^ 2) := by
    have heu2_lt : eu2 < (1 + R) / A ^ 2 := by
      rw [heu2_def]
      have h1 : R - 2 * L + r < R := by linarith only [hL_gt, hr_hi, hm]
      have hfac : 0 < (1 + R) / (A ^ 2 * R) := by positivity
      have h2 := mul_lt_mul_of_pos_left h1 hfac
      have h3 : (1 + R) / (A ^ 2 * R) * R = (1 + R) / A ^ 2 := by field_simp
      linarith only [h2, h3]
    have hA2_inv : (1 + R) / A ^ 2 = mu ^ 2 * R ^ 2 / ((1 + R) * c1 ^ 2) := by
      rw [hA_def]
      field_simp
    have hmu2_le1 : mu ^ 2 < 1 := by nlinarith only [hmu_pos, hmu_lt1]
    have hstep : mu ^ 2 * R ^ 2 / ((1 + R) * c1 ^ 2) < R / c1 ^ 2 := by
      rw [div_lt_div_iff₀ (mul_pos h1R_pos (sq_pos_of_pos hc1_pos)) (sq_pos_of_pos hc1_pos)]
      have h1 : mu ^ 2 * R ^ 2 < R * (1 + R) := by nlinarith only [hmu2_le1, hR_pos]
      have h2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hc1_pos)
      linarith only [h2]
    have hstep2 : R / c1 ^ 2 < R / (16 * m ^ 2) := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hc1_pos) (by positivity)]
      have hc2 : 16 * m ^ 2 < c1 ^ 2 := by nlinarith only [hc1_gt, hm]
      exact mul_lt_mul_of_pos_left hc2 hR_pos
    have hmu2_nn : 0 ≤ mu ^ 2 := sq_nonneg mu
    rw [hvar_def, ← hR_eq]
    linarith only [heu2_lt, hA2_inv, hstep, hstep2, hmu2_nn]
  -- Lower bound on M: M > (27 / 20) * k / (4 * m)
  have hlog4m : (2 : ℝ) < Real.log (4 * m) := two_lt_log_four_m hm
  have hk_pos : 0 < k := by
    have : 0 < 10 * Real.log (4 * m) * E := by positivity
    linarith only [this, hk]
  have h20E_le_k : 20 * E < k := by nlinarith only [hlog4m, hE_pos, hk]
  have hM_gt : (27 : ℝ) / 20 * k / (4 * m) < M := by
    have h1mu : 1 - mu = 3 / (8 * m) := by rw [hmu_def]; ring
    have hkm : k * (1 - mu) = (3 : ℝ) / 2 * k / (4 * m) := by rw [h1mu]; field_simp; ring
    have hT_vs_k : e1 * E / (4 * m) < (3 : ℝ) / 20 * k / (4 * m) := by
      have h1 : e1 * E < (3 : ℝ) / 20 * k := by nlinarith only [he1_lt, h20E_le_k, hE_pos]
      exact div_lt_div_of_pos_right h1 (by linarith only [hm])
    rw [hM_def, hkm]
    have h27 : (27 : ℝ) / 20 * k / (4 * m) = (3 : ℝ) / 2 * k / (4 * m) - (3 : ℝ) / 20 * k / (4 * m) := by ring
    linarith only [h27, hT_lt, hT_vs_k, hmu_pos]
  have hM_pos : 0 < M := by
    have : 0 < (27 : ℝ) / 20 * k / (4 * m) := by positivity
    linarith only [this, hM_gt]
  have hM_lt : M < (3 : ℝ) / 2 * k / (4 * m) := by
    have h1mu : 1 - mu = 3 / (8 * m) := by rw [hmu_def]; ring
    have hkm : k * (1 - mu) = (3 : ℝ) / 2 * k / (4 * m) := by rw [h1mu]; field_simp; ring
    rw [hM_def, hkm]
    linarith only [hT_gt_mu]
  -- Upper bound on denom: denom < 3 * e1 * k * E / (16 * m^2)
  have hb_pos : 0 < b := by rw [hb_def]; linarith only [hT_gt_mu]
  have hb_lt : b < e1 * E / (4 * m) := by rw [hb_def]; linarith only [hT_lt, hmu_pos]
  have hdenom_lt : denom < 3 * e1 * k * E / (16 * m ^ 2) := by
    have ht1 : (k - 1) * var < k * (e1 * E / (16 * m ^ 2)) := by
      have hk1 : k - 1 < k := by linarith only
      have hv_nn : 0 ≤ var ∨ var < 0 := le_or_gt 0 var
      rcases hv_nn with hv | hv
      · have hpos : 0 < e1 * E / (16 * m ^ 2) := by positivity
        nlinarith only [hk1, hv, hvar_lt, hk_pos, hpos]
      · have hk1_pos : 0 < k - 1 := by
          have hE1 : (1 : ℝ) ≤ E := Real.one_le_exp (by linarith only [hm])
          linarith only [h20E_le_k, hE1]
        have hneg : (k - 1) * var < 0 := mul_neg_of_pos_of_neg hk1_pos hv
        have hpos : 0 < k * (e1 * E / (16 * m ^ 2)) := by positivity
        linarith only [hneg, hpos]
    have ht2 : b * M / 3 < (1 : ℝ) / 2 * k * (e1 * E / (16 * m ^ 2)) := by
      have hprod : b * M < (e1 * E / (4 * m)) * ((3 : ℝ) / 2 * k / (4 * m)) :=
        mul_lt_mul'' hb_lt hM_lt hb_pos.le hM_pos.le
      have heq : (e1 * E / (4 * m)) * ((3 : ℝ) / 2 * k / (4 * m)) / 3 =
          (1 : ℝ) / 2 * k * (e1 * E / (16 * m ^ 2)) := by field_simp; ring
      linarith
    have heq2 : 2 * (k * (e1 * E / (16 * m ^ 2)) + (1 : ℝ) / 2 * k * (e1 * E / (16 * m ^ 2))) =
        3 * e1 * k * E / (16 * m ^ 2) := by ring
    rw [hdenom_def]
    linarith
  -- Positivity of denom (or if denom <= 0, wait: we should ensure var >= 0 or handle it cleanly!
  -- Actually var = E[U^2] - E[U]^2 >= 0! Let's prove var >= 0 or bound denom directly from below!)
  -- Wait: var = eu2 - mu^2 >= 0 is true because eu2 > mu^2, let's check directly:
  -- For R > 999, eu2 = ((1+R)/(A^2 R)) * (R - 2L + r), mu^2 = ...
  -- Actually eu2 / mu^2 = (R/(1+R)) * (R - 2L + r) / c1^2 > 0.999 * (999 - 2*(4m+2)) / (4m+2)^2 ... wait,
  -- for large m, R = exp(4m+1) >> (4m+2)^2, so eu2 > mu^2 is trivially true!
  -- Let's prove eu2 > mu^2 cleanly: R - 2L + r > c1^2 * (1+R)/R, i.e., R - 2L > 2 * c1^2!
  -- Since R = exp(4m+1) > (4m+2)^3 / 6 > 4 * (4m+2)^2 for m >= 2!
  have hvar_pos : 0 < var := by
    have hA2 : A ^ 2 = ((1 + R) / R) ^ 2 * c1 ^ 2 / mu ^ 2 := by rw [hA_def]; ring
    have heu2_simp : eu2 = mu ^ 2 * R * (R - 2 * L + r) / ((1 + R) * c1 ^ 2) := by
      rw [heu2_def, hA2]
      field_simp
    -- Need mu^2 < eu2, i.e. (1 + R) * c1^2 < R * (R - 2 * L + r)
    -- Suffices 2 * c1^2 + 2 * L < R (since (1+R)/R < 2 and r > 0)
    -- Even better: exp(x) > x^3 / 6 for x > 0! Let's use Real.sum_le_exp_of_nonneg!
    have hR_gt_quad : 3 * (4 * m + 2) ^ 2 < R := by
      set x := 4 * m + 1
      have hx : 0 ≤ x := by linarith only [hm]
      have hx9 : 9 ≤ x := by linarith only [hm]
      have hsum := Real.sum_le_exp_of_nonneg hx 6
      have h5 : x ^ (5 : ℕ) / (Nat.factorial 5 : ℝ) ≤
          ∑ i ∈ Finset.range 6, x ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (f := fun i => x ^ i / (Nat.factorial i : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
      have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
      rw [hfac5] at h5
      have hterm : x ^ (5 : ℕ) / 120 ≤ R := by linarith only [hsum, h5]
      have hcmp : 3 * (x + 1) ^ 2 < x ^ (5 : ℕ) / 120 := by
        have hx3 : (729 : ℝ) ≤ x ^ (3 : ℕ) := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9) hx9 3
          linarith [show (9 : ℝ) ^ (3 : ℕ) = 729 by norm_num]
        have hx2 : (x + 1) ^ 2 ≤ (10 / 9 * x) ^ 2 := by nlinarith only [hx9]
        have hxs : x ^ (5 : ℕ) = x ^ (3 : ℕ) * x ^ 2 := by ring
        nlinarith only [hx3, hx2, hxs, hx9]
      have hx1 : x + 1 = 4 * m + 2 := by ring
      rw [hx1] at hcmp
      linarith only [hterm, hcmp]
    have hkey : (1 + R) * c1 ^ 2 < R * (R - 2 * L + r) := by
      have hc1_sq : c1 ^ 2 < (4 * m + 2) ^ 2 := by nlinarith only [hc1_pos, hc1_lt]
      have h1R_lt_2R : 1 + R < 2 * R := by linarith only [exp_four_m_add_one_gt_999 hm]
      have hLHS : (1 + R) * c1 ^ 2 < 2 * R * (4 * m + 2) ^ 2 := by
        have h1 : (1 + R) * c1 ^ 2 < (1 + R) * (4 * m + 2) ^ 2 :=
          mul_lt_mul_of_pos_left hc1_sq h1R_pos
        have h2 : (1 + R) * (4 * m + 2) ^ 2 < 2 * R * (4 * m + 2) ^ 2 :=
          mul_lt_mul_of_pos_right h1R_lt_2R (by positivity)
        linarith only [h1, h2]
      have h2L : 2 * L < (4 * m + 2) ^ 2 := by nlinarith only [hlog_upper, hm]
      have hdiff : 2 * (4 * m + 2) ^ 2 < R - 2 * L + r := by linarith only [hR_gt_quad, h2L, hr_pos]
      have hRHS : 2 * R * (4 * m + 2) ^ 2 < R * (R - 2 * L + r) := by
        have := mul_lt_mul_of_pos_left hdiff hR_pos
        linarith only [this]
      linarith only [hLHS, hRHS]
    rw [hvar_def, heu2_simp]
    have hmu2_pos : 0 < mu ^ 2 := sq_pos_of_pos hmu_pos
    have : mu ^ 2 < mu ^ 2 * R * (R - 2 * L + r) / ((1 + R) * c1 ^ 2) := by
      rw [lt_div_iff₀ (mul_pos h1R_pos (sq_pos_of_pos hc1_pos))]
      have := mul_lt_mul_of_pos_left hkey hmu2_pos
      linarith only [this]
    linarith only [this]
  have hk1_pos : 0 < k - 1 := by
    have hE1 : (1 : ℝ) ≤ E := Real.one_le_exp (by linarith only [hm])
    linarith only [h20E_le_k, hE1]
  have hdenom_pos : 0 < denom := by
    rw [hdenom_def]
    positivity
  -- Lower bound on expo: expo > (11 / 5) * log (4 * m) > log (40 * m + 1)
  have hexpo_gt : Real.log (40 * m + 1) < expo := by
    have hM2 : ((27 : ℝ) / 20) ^ 2 * k ^ 2 / (16 * m ^ 2) < M ^ 2 := by
      have h1 := pow_lt_pow_left₀ hM_gt (by positivity) (show 2 ≠ 0 by norm_num)
      have h2 : ((27 : ℝ) / 20 * k / (4 * m)) ^ 2 = ((27 : ℝ) / 20) ^ 2 * k ^ 2 / (16 * m ^ 2) := by ring
      linarith
    have hdiv : (((27 : ℝ) / 20) ^ 2 * k ^ 2 / (16 * m ^ 2)) / (3 * e1 * k * E / (16 * m ^ 2)) < expo := by
      rw [hexpo_def]
      calc (((27 : ℝ) / 20) ^ 2 * k ^ 2 / (16 * m ^ 2)) / (3 * e1 * k * E / (16 * m ^ 2))
          < M ^ 2 / (3 * e1 * k * E / (16 * m ^ 2)) :=
            div_lt_div_of_pos_right hM2 (by positivity)
        _ < M ^ 2 / denom :=
            div_lt_div_of_pos_left (sq_pos_of_pos hM_pos) hdenom_pos hdenom_lt
    have hsimp : (((27 : ℝ) / 20) ^ 2 * k ^ 2 / (16 * m ^ 2)) / (3 * e1 * k * E / (16 * m ^ 2)) =
        (729 : ℝ) / (1200 * e1) * (k / E) := by
      field_simp
      ring
    rw [hsimp] at hdiv
    have hkE : 10 * Real.log (4 * m) ≤ k / E := by
      rw [le_div_iff₀ hE_pos]
      exact hk
    have hcoeff : (11 : ℝ) / 5 < (729 : ℝ) / (1200 * e1) * 10 := by
      rw [mul_comm, ← mul_div_assoc, div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith only [he1_lt]
    have h11 : (11 : ℝ) / 5 * Real.log (4 * m) < (729 : ℝ) / (1200 * e1) * (k / E) := by
      have h1 : (729 : ℝ) / (1200 * e1) * (10 * Real.log (4 * m)) ≤
          (729 : ℝ) / (1200 * e1) * (k / E) :=
        mul_le_mul_of_nonneg_left hkE (by positivity)
      have h2 : (11 : ℝ) / 5 * Real.log (4 * m) <
          (729 : ℝ) / (1200 * e1) * 10 * Real.log (4 * m) :=
        mul_lt_mul_of_pos_right hcoeff (by linarith only [hlog4m])
      linarith only [h1, h2]
    exact lt_trans (log_40m_add_1_lt hm) (lt_trans h11 hdiv)
  -- Final step: exp(-expo) < 1 / (40 * m + 1) => main * (1 - exp(-expo)) > (4m + 1/10) * (1 - 1/(40m+1)) = 4m
  have hexp_neg : Real.exp (-expo) < 1 / (40 * m + 1) := by
    rw [Real.exp_neg, one_div]
    have hpos : 0 < 40 * m + 1 := by linarith only [hm]
    rw [inv_lt_inv₀ (Real.exp_pos _) hpos]
    have h := Real.exp_lt_exp.mpr hexpo_gt
    rwa [Real.exp_log hpos] at h
  have hmain_gt : 4 * m + (1 : ℝ) / 10 < main := main_term_gt hm
  have h1m_pos : 0 < 1 - 1 / (40 * m + 1) := by
    have : 1 / (40 * m + 1) < 1 := by rw [div_lt_one (by linarith only [hm])]; linarith only [hm]
    linarith only [this]
  have hprod : (4 * m + (1 : ℝ) / 10) * (1 - 1 / (40 * m + 1)) < main * (1 - Real.exp (-expo)) := by
    have h1 : 1 - 1 / (40 * m + 1) < 1 - Real.exp (-expo) := by linarith only [hexp_neg]
    have h2 : 0 < 4 * m + (1 : ℝ) / 10 := by linarith only [hm]
    exact mul_lt_mul'' hmain_gt h1 h2.le h1m_pos.le
  have heq : (4 * m + (1 : ℝ) / 10) * (1 - 1 / (40 * m + 1)) = 4 * m := by
    have : (40 * m + 1 : ℝ) ≠ 0 := by linarith only [hm]
    field_simp
    ring
  linarith only [hprod, heq]

/-- Strictly improves the prior `6 * m^2 * exp(4m)` bound for EVERY `m >= 2`. -/
theorem ten_log_lt_six_sq {m : ℝ} (hm : 2 ≤ m) :
    10 * Real.log (4 * m) < 6 * m ^ 2 := by
  -- log(4m) = log(2) + log(2m) <= 0.7 + (2m - 1)? Even simpler: log(x) <= x - 1 for x = 4m/4 = m!
  -- log(4m) = log 4 + log m = 2 * log 2 + log m <= 2 * 0.7 + (m - 1) = m + 0.4!
  -- Wait: for m >= 2, 10 * (m + 0.4) = 10m + 4 <= 10m + 2m = 12m <= 6 m^2! Check m = 2: 24 <= 24 (tight!).
  -- Use log 2 < 0.6932 < 7/10, so 2 * log 2 < 1.3864 < 1.39, hence 10 * (m + 0.39) = 10m + 3.9 < 12m <= 6 m^2!
  have hlog2 : Real.log 2 < (694 : ℝ) / 1000 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlogm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog4m : Real.log (4 * m) = 2 * Real.log 2 + Real.log m := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [Real.log_mul (by norm_num) (by linarith), h4, Real.log_pow]
    norm_num
  nlinarith

/-- Strict improvement of `10 * log(4m) * exp(4m)` over `6 * m^2 * exp(4m)` for all `m >= 2`. -/
theorem bernstein_beats_chebyshev_all_m {m : ℝ} (hm : 2 ≤ m) :
    10 * Real.log (4 * m) * Real.exp (4 * m) < 6 * m ^ 2 * Real.exp (4 * m) := by
  exact mul_lt_mul_of_pos_right (ten_log_lt_six_sq hm) (Real.exp_pos _)

/-- Unified `MultiPrimeExponentBound` witness for EVERY `m >= 1`:
- `m = 1`: `A(1) = 49` (Polymath8b enlarged simplex `k = 50`),
- `m >= 2`: `A(m) = ceil(10 * log(4m) * exp(4m)) - 1 <= 10 * log(4m) * exp(4m)`. -/
noncomputable def multiPrime_bernstein_witness (m : ℕ) (hm : 1 ≤ m) :
    MultiPrimeExponentBound :=
  if h1 : m = 1 then
    { m := 1
      hm_pos := le_rfl
      exponentBound := fixedTupleExponent
      expUpper := (fixedTupleExponent : ℝ)
      h_bound_le := le_rfl
      h_base_m1 := fun _ => rfl }
  else
    let k := Nat.ceil (10 * Real.log (4 * (m : ℝ)) * Real.exp (4 * (m : ℝ)))
    { m := m
      hm_pos := hm
      exponentBound := k - 1
      expUpper := 10 * Real.log (4 * (m : ℝ)) * Real.exp (4 * (m : ℝ))
      h_bound_le := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        have hpos : 0 < 10 * Real.log (4 * (m : ℝ)) * Real.exp (4 * (m : ℝ)) := by
          have := two_lt_log_four_m hm2
          positivity
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
        rw [hcast]
        have hlt := Nat.ceil_lt_add_one hpos.le
        linarith
      h_base_m1 := fun h => absurd h h1 }

#print axioms log_eight_gt
#print axioms main_term_gt
#print axioms log_40m_add_1_lt
#print axioms bernstein_mk_gt_4m
#print axioms ten_log_lt_six_sq
#print axioms bernstein_beats_chebyshev_all_m
#print axioms multiPrime_bernstein_witness

end TwinPrimes.ShortGapFrequency.BernsteinExponents
