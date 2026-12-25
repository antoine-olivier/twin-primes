import Mathlib.Tactic
import TwinPrimes.ParityBarriers.Rank4ThresholdCert

/-!
# J1 Unilateral Threshold `> 1.40` and Continuum Cauchy–Schwarz Floor

Formalizes in Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only):

1. **Rational reduction of the J1 unilateral ramp threshold `> 1.40`**
   (parameters from `2026-12-25-j1-onesided-split.tsv`):
   - `j1_unilateral_threshold_gt_140`: with `base = 1 - 688241 / 240000000`,
     `cost ≤ 4584145 / 10^9`, and `H = 703625903 / 10^9`, proves the exact lower bound
     `1418618732965268041 / 1013221300320000000 ≤ (base - cost) ^ 2 / H`,
     which is strictly above `1400107491 / 10^9 > 7 / 5 = 1.40`, with certified gain
     `> 2577 / 10^5` over the previous threshold `1374337 / 10^6`.
   - `j1_unilateral_dyadic_cert_bounds` & `j1_unilateral_threshold_unrounded_dyadic`:
     certifies the TSV dyadic fraction `394095223753927 / 281474976710656 > 7 / 5`
     (and gain `> 2577 / 10^5` over `1374337 / 10^6`), proves it follows from the
     unrounded cost bound `cost ≤ 45841447 / 10^10`, and witnesses in
     `j1_unilateral_rounded_cost_gap` that the rounded ceiling `cost = 4584145 / 10^9`
     gives `1.40010749134... < 1.40010749218... = 394095223753927 / 281474976710656`.
2. **Analytic continuum Cauchy–Schwarz floor (`K = 3..7`)**:
   - `log_two_lt_69315`: proves `Real.log 2 < 69315 / 100000` by applying
     `Rank4ThresholdCert.log_le_atanh7` to `2 = (4 / 3) * (3 / 2)`.
   - `j1_cs_floor_gt_140` & `j1_cs_floor_normalized_gt_140`: for every `K : ℕ` with
     `3 ≤ K ≤ 7`, proves `(7 : ℝ) / 5 < 1 / ((1 + Real.log 2) / 2 - 1 / K)` and the
     normalized variant with `(997545 / 1000000) ^ 2` (both `> 7 / 5` and
     `> 1374337 / 1000000`).
   - `j1_cs_algebraic_floor` & `j1_cs_continuum_floor`: algebraic Cauchy–Schwarz
     implication `S_p = -1 ∧ 0 < H_p + H_c ∧ S_p ^ 2 ≤ N_r * (H_p + H_c) → 1 / (H_p + H_c) ≤ N_r`
     and combined continuum floor `7 / 5 < N_r`.

All analytic sieve and distribution estimates (Bombieri–Vinogradov, bilinear Type II
transfer, and radial quadrature bounds in `j1_onesided_split.py`) remain external
hypotheses.

@domain ParityBarriers
@role reduction
@status verified
@requires Mathlib.Tactic, TwinPrimes.ParityBarriers.Rank4ThresholdCert
@provides j1_unilateral_threshold_gt_140, j1_unilateral_dyadic_cert_bounds, j1_unilateral_threshold_unrounded_dyadic, j1_unilateral_rounded_cost_gap, log_two_lt_69315, j1_cs_denom_bounds, j1_cs_floor_gt_140, j1_cs_floor_normalized_gt_140, j1_cs_algebraic_floor, j1_cs_continuum_floor
@combines-with TwinPrimes.ParityBarriers.ParityObstruction, TwinPrimes.ParityBarriers.Rank4ThresholdCert, TwinPrimes.ParityBarriers.Rank4DivisorTest
-/

namespace TwinPrimes.ParityBarriers.J1Unilateral140

/-! ### 1. Rational reduction of the J1 unilateral threshold `> 1.40` -/

/-- Exact rational reduction of the J1 unilateral ramp threshold
(`2026-12-25-j1-onesided-split.tsv`): from `base = 1 - 688241 / 240000000`,
`cost ≤ 4584145 / 10^9`, and `H = 703625903 / 10^9`, the threshold `(base - cost)^2 / H`
is bounded below by `1418618732965268041 / 1013221300320000000 > 1.400107491 > 7/5`,
with gain strictly above `2577 / 10^5` over the previous threshold `1374337 / 10^6`. -/
theorem j1_unilateral_threshold_gt_140 (cost : ℝ)
    (hcost : cost ≤ (4584145 : ℝ) / 1000000000) :
    let base : ℝ := 1 - (688241 : ℝ) / 240000000
    let H : ℝ := (703625903 : ℝ) / 1000000000
    (1418618732965268041 : ℝ) / 1013221300320000000 ≤ (base - cost) ^ 2 / H ∧
    (1400107491 : ℝ) / 1000000000 < (1418618732965268041 : ℝ) / 1013221300320000000 ∧
    (7 : ℝ) / 5 < (1418618732965268041 : ℝ) / 1013221300320000000 ∧
    (2577 : ℝ) / 100000 <
      (1418618732965268041 : ℝ) / 1013221300320000000 - (1374337 : ℝ) / 1000000 := by
  intro base H
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have hH_pos : (0 : ℝ) < H := by dsimp [H]; norm_num
  have hmin : (1191057821 : ℝ) / 1200000000 ≤ base - cost := by
    dsimp [base]
    linarith
  have hsq : ((1191057821 : ℝ) / 1200000000) ^ 2 ≤ (base - cost) ^ 2 := by
    have hprod : 0 ≤ ((base - cost) - (1191057821 : ℝ) / 1200000000) *
        ((base - cost) + (1191057821 : ℝ) / 1200000000) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : (base - cost) ^ 2 - ((1191057821 : ℝ) / 1200000000) ^ 2 =
        ((base - cost) - (1191057821 : ℝ) / 1200000000) *
        ((base - cost) + (1191057821 : ℝ) / 1200000000) := by ring
    linarith
  have heq : (1418618732965268041 : ℝ) / 1013221300320000000 =
      ((1191057821 : ℝ) / 1200000000) ^ 2 / H := by
    dsimp [H]
    norm_num
  rw [heq, div_le_div_iff₀ hH_pos hH_pos]
  exact mul_le_mul_of_nonneg_right hsq (le_of_lt hH_pos)

/-- Exact comparisons for the dyadic threshold `394095223753927 / 281474976710656`
(`best_threshold_exact_fraction` in `2026-12-25-j1-onesided-split.tsv`):
strictly above `7 / 5 = 1.40` and `1400107 / 10^6`, with gain `> 2577 / 10^5`
over `1374337 / 10^6`. -/
theorem j1_unilateral_dyadic_cert_bounds :
    (7 : ℝ) / 5 < (394095223753927 : ℝ) / 281474976710656 ∧
    (1400107 : ℝ) / 1000000 < (394095223753927 : ℝ) / 281474976710656 ∧
    (2577 : ℝ) / 100000 <
      (394095223753927 : ℝ) / 281474976710656 - (1374337 : ℝ) / 1000000 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Under the unrounded cost ceiling `cost ≤ 45841447 / 10^10`, `(base - cost)^2 / H`
dominates the exact dyadic fraction `394095223753927 / 281474976710656`. -/
theorem j1_unilateral_threshold_unrounded_dyadic (cost : ℝ)
    (hcost : cost ≤ (45841447 : ℝ) / 10000000000) :
    let base : ℝ := 1 - (688241 : ℝ) / 240000000
    let H : ℝ := (703625903 : ℝ) / 1000000000
    (394095223753927 : ℝ) / 281474976710656 ≤ (base - cost) ^ 2 / H := by
  intro base H
  have hH_pos : (0 : ℝ) < H := by dsimp [H]; norm_num
  have hmin : (14888222767 : ℝ) / 15000000000 ≤ base - cost := by
    dsimp [base]
    linarith
  have hsq : ((14888222767 : ℝ) / 15000000000) ^ 2 ≤ (base - cost) ^ 2 := by
    have hprod : 0 ≤ ((base - cost) - (14888222767 : ℝ) / 15000000000) *
        ((base - cost) + (14888222767 : ℝ) / 15000000000) :=
      mul_nonneg (by linarith) (by linarith)
    have hid : (base - cost) ^ 2 - ((14888222767 : ℝ) / 15000000000) ^ 2 =
        ((base - cost) - (14888222767 : ℝ) / 15000000000) *
        ((base - cost) + (14888222767 : ℝ) / 15000000000) := by ring
    linarith
  have hnum : (394095223753927 : ℝ) / 281474976710656 ≤
      ((14888222767 : ℝ) / 15000000000) ^ 2 / H := by
    dsimp [H]
    norm_num
  have hdiv : ((14888222767 : ℝ) / 15000000000) ^ 2 / H ≤ (base - cost) ^ 2 / H := by
    rw [div_le_div_iff₀ hH_pos hH_pos]
    exact mul_le_mul_of_nonneg_right hsq (le_of_lt hH_pos)
  exact le_trans hnum hdiv

/-- Exact witness that the `10^-9`-rounded ceiling `cost_hi = 4584145 / 10^9` printed
in `2026-12-25-j1-onesided-split.tsv` yields a ratio strictly below the unrounded
dyadic fraction `394095223753927 / 281474976710656` (by `~8.39 × 10^-10`). -/
theorem j1_unilateral_rounded_cost_gap :
    let base : ℝ := 1 - (688241 : ℝ) / 240000000
    let cost_hi : ℝ := (4584145 : ℝ) / 1000000000
    let H : ℝ := (703625903 : ℝ) / 1000000000
    (base - cost_hi) ^ 2 / H < (394095223753927 : ℝ) / 281474976710656 := by
  dsimp only
  norm_num

/-! ### 2. Analytic continuum Cauchy–Schwarz floor (`K = 3..7`) -/

/-- Certified rational upper bound `Real.log 2 < 69315 / 100000`, proved via
`Rank4ThresholdCert.log_le_atanh7` applied to `2 = (4 / 3) * (3 / 2)`
(direct `log_le_atanh7` at `r = 2, z = 1 / 3` gives `23581 / 34020 > 69315 / 100000`,
whereas splitting `2 = (4 / 3) * (3 / 2)` gives `< 693149 / 1000000 < 69315 / 100000`). -/
theorem log_two_lt_69315 : Real.log 2 < (69315 : ℝ) / 100000 := by
  have h1 := Rank4ThresholdCert.log_le_atanh7 (r := (4 : ℝ) / 3) (by norm_num)
  have h2 := Rank4ThresholdCert.log_le_atanh7 (r := (3 : ℝ) / 2) (by norm_num)
  dsimp only at h1 h2
  have h1' : Real.log ((4 : ℝ) / 3) < (287683 : ℝ) / 1000000 :=
    lt_of_le_of_lt h1 (by norm_num)
  have h2' : Real.log ((3 : ℝ) / 2) < (405466 : ℝ) / 1000000 :=
    lt_of_le_of_lt h2 (by norm_num)
  have hmul : Real.log (2 : ℝ) = Real.log ((4 : ℝ) / 3) + Real.log ((3 : ℝ) / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    norm_num
  linarith

/-- For every integer `K` with `3 ≤ K ≤ 7`, the continuum Cauchy–Schwarz denominator
`(1 + Real.log 2) / 2 - 1 / K` is strictly positive and strictly below `985205 / 1400000`. -/
theorem j1_cs_denom_bounds (K : ℕ) (hK3 : 3 ≤ K) (hK7 : K ≤ 7) :
    0 < (1 + Real.log 2) / 2 - 1 / (K : ℝ) ∧
    (1 + Real.log 2) / 2 - 1 / (K : ℝ) < (985205 : ℝ) / 1400000 := by
  have hK3R : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  have hK7R : (K : ℝ) ≤ 7 := by exact_mod_cast hK7
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hinv_hi : (1 : ℝ) / (K : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hinv_lo : (1 : ℝ) / 7 ≤ 1 / (K : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 7) hKpos]
    linarith
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_hi : Real.log 2 < (69315 : ℝ) / 100000 := log_two_lt_69315
  constructor <;> linarith

/-- General continuum Cauchy–Schwarz floor for `K ∈ {3, 4, 5, 6, 7}`:
`1 / ((1 + Real.log 2) / 2 - 1 / K) > 7 / 5 = 1.40`, and with normalization factor
`0.997545^2` it remains strictly above the previous threshold `1374337 / 10^6`. -/
theorem j1_cs_floor_gt_140 (K : ℕ) (hK : 3 ≤ K ∧ K ≤ 7) :
    (7 : ℝ) / 5 < 1 / ((1 + Real.log 2) / 2 - 1 / (K : ℝ)) ∧
    (1374337 : ℝ) / 1000000 <
      ((997545 : ℝ) / 1000000) ^ 2 / ((1 + Real.log 2) / 2 - 1 / (K : ℝ)) := by
  obtain ⟨hden_pos, hden_lt⟩ := j1_cs_denom_bounds K hK.1 hK.2
  constructor
  · rw [lt_div_iff₀ hden_pos]
    linarith
  · rw [lt_div_iff₀ hden_pos]
    have h1 : (1374337 : ℝ) / 1000000 * ((1 + Real.log 2) / 2 - 1 / (K : ℝ)) <
        (1374337 : ℝ) / 1000000 * ((985205 : ℝ) / 1400000) := by
      linarith
    have h2 : (1374337 : ℝ) / 1000000 * ((985205 : ℝ) / 1400000) <
        ((997545 : ℝ) / 1000000) ^ 2 := by
      norm_num
    exact lt_trans h1 h2

/-- Sharper normalized continuum Cauchy–Schwarz floor: for every `K ∈ {3, 4, 5, 6, 7}`,
even after multiplying by `0.997545^2`, the floor still strictly exceeds `7 / 5 = 1.40`. -/
theorem j1_cs_floor_normalized_gt_140 (K : ℕ) (hK : 3 ≤ K ∧ K ≤ 7) :
    (7 : ℝ) / 5 <
      ((997545 : ℝ) / 1000000) ^ 2 / ((1 + Real.log 2) / 2 - 1 / (K : ℝ)) := by
  obtain ⟨hden_pos, hden_lt⟩ := j1_cs_denom_bounds K hK.1 hK.2
  rw [lt_div_iff₀ hden_pos]
  have h1 : (7 : ℝ) / 5 * ((1 + Real.log 2) / 2 - 1 / (K : ℝ)) <
      (7 : ℝ) / 5 * ((985205 : ℝ) / 1400000) := by
    linarith
  have h2 : (7 : ℝ) / 5 * ((985205 : ℝ) / 1400000) <
      ((997545 : ℝ) / 1000000) ^ 2 := by
    norm_num
  exact lt_trans h1 h2

/-- Algebraic Cauchy–Schwarz lemma underlying the continuum J1 floor:
under the Bombieri–Vinogradov prime-mass constraint `S_p = -1`, if `H_p + H_c > 0`
and `N_r * (H_p + H_c) ≥ S_p ^ 2`, then `1 / (H_p + H_c) ≤ N_r`. -/
theorem j1_cs_algebraic_floor (S_p H_p H_c N_r : ℝ)
    (hSp : S_p = -1)
    (hH_pos : 0 < H_p + H_c)
    (hCS : S_p ^ 2 ≤ N_r * (H_p + H_c)) :
    1 / (H_p + H_c) ≤ N_r := by
  rw [div_le_iff₀ hH_pos]
  have h1 : (1 : ℝ) = S_p ^ 2 := by rw [hSp]; norm_num
  linarith

/-- Combined continuum Cauchy–Schwarz lower bound: for any rank cutoff `3 ≤ K ≤ 7`,
if `S_p = -1`, `0 < H_p + H_c ≤ (1 + Real.log 2) / 2 - 1 / K`, and
`S_p ^ 2 ≤ N_r * (H_p + H_c)`, then `7 / 5 < N_r`. -/
theorem j1_cs_continuum_floor (K : ℕ) (S_p H_p H_c N_r : ℝ)
    (hK : 3 ≤ K ∧ K ≤ 7)
    (hSp : S_p = -1)
    (hH_pos : 0 < H_p + H_c)
    (hH_le : H_p + H_c ≤ (1 + Real.log 2) / 2 - 1 / (K : ℝ))
    (hCS : S_p ^ 2 ≤ N_r * (H_p + H_c)) :
    (7 : ℝ) / 5 < N_r := by
  have hfloor : 1 / (H_p + H_c) ≤ N_r :=
    j1_cs_algebraic_floor S_p H_p H_c N_r hSp hH_pos hCS
  have hden_pos : 0 < (1 + Real.log 2) / 2 - 1 / (K : ℝ) :=
    (j1_cs_denom_bounds K hK.1 hK.2).1
  have hmono : 1 / ((1 + Real.log 2) / 2 - 1 / (K : ℝ)) ≤ 1 / (H_p + H_c) := by
    rw [div_le_div_iff₀ hden_pos hH_pos]
    linarith
  have h140 : (7 : ℝ) / 5 < 1 / ((1 + Real.log 2) / 2 - 1 / (K : ℝ)) :=
    (j1_cs_floor_gt_140 K hK).1
  linarith

#print axioms j1_unilateral_threshold_gt_140
#print axioms j1_unilateral_dyadic_cert_bounds
#print axioms j1_unilateral_threshold_unrounded_dyadic
#print axioms j1_unilateral_rounded_cost_gap
#print axioms log_two_lt_69315
#print axioms j1_cs_denom_bounds
#print axioms j1_cs_floor_gt_140
#print axioms j1_cs_floor_normalized_gt_140
#print axioms j1_cs_algebraic_floor
#print axioms j1_cs_continuum_floor

end TwinPrimes.ParityBarriers.J1Unilateral140
