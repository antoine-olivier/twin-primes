import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Negative-square clipping inequality and rational margin certificates

Formalizes two exact components of the refined negative-square clipping margin improvements:

1. **Negative-square clipping bound `L_c`**: for any vectors `f, g` in a real inner
   product space with `‖f‖^2 ≤ A` and `‖g‖^2 ≤ B` and scalar `b ≥ 0`,
   `2 * b * ⟪f, g⟫_ℝ - ‖g‖^2 ≤ L_c(b, A, B)` where
   `L_c(b, A, B) = b^2 * A` if `B ≥ b^2 * A`, and `2 * b * √(A * B) - B` otherwise.
2. **Exact rational margin comparisons**: verified over `ℚ` comparing the clipping
   margins (`107482718905 / 10^15 ≈ 10.05×` and `480569365253 / 10^15 ≈ 44.9×`)
   against the K=11 signed-sum baseline (`10694708536 / 10^15`), together with the Cauchy
   square ceilings, the 19-term (degree-18) Taylor rank-constant check `M = 3.24`, and the
   refined kernel threshold table.

Scope: exact algebraic and rational certificates; analytic sieve and profile
integral estimates are external.

@domain BoundedGapSieve
@role negative-square-clipping-margin
@status proved
@requires none
@provides Lc, clipping_scalar_le, clipping_inner_le, baselineMargin, clipMargin1, clipMargin2, g94x_margin2_ratio_vs_baseline, rank_taylor_M324
@combines-with K11DoubleInversion, K11ProjectionCauchy, BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.K11ClippingMargin

open scoped BigOperators RealInnerProductSpace

/-- Clipping ceiling `L_c(b, A, B)` for `max_{0 ≤ u ≤ √B} (2 * b * √A * u - u^2)`. -/
noncomputable def Lc (b A B : ℝ) : ℝ :=
  if B ≥ b ^ 2 * A then b ^ 2 * A else 2 * b * Real.sqrt (A * B) - B

theorem Lc_le_sq {b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Lc b A B ≤ b ^ 2 * A := by
  unfold Lc
  split_ifs with h
  · exact le_rfl
  · have h2 : 0 ≤ (b * Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
    have hmul : Real.sqrt (A * B) = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
    rw [hmul]
    nlinarith

/-- Scalar negative-square clipping inequality:
for `0 ≤ u` with `u^2 ≤ B` and `b, A, B ≥ 0`, `2 * b * √A * u - u^2 ≤ L_c(b, A, B)`. -/
theorem clipping_scalar_le {b A B u : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (huB : u ^ 2 ≤ B) :
    2 * b * Real.sqrt A * u - u ^ 2 ≤ Lc b A B := by
  unfold Lc
  split_ifs with h
  · have hsq : 0 ≤ (b * Real.sqrt A - u) ^ 2 := sq_nonneg _
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    nlinarith
  · have hlt : B < b ^ 2 * A := lt_of_not_ge h
    have hu_le : u ≤ Real.sqrt B := Real.le_sqrt_of_sq_le huB
    have hsqrtB_lt : Real.sqrt B ≤ b * Real.sqrt A := by
      have : Real.sqrt B ^ 2 ≤ (b * Real.sqrt A) ^ 2 := by
        rw [Real.sq_sqrt hB, mul_pow, Real.sq_sqrt hA]
        exact le_of_lt hlt
      exact le_of_sq_le_sq this (by positivity)
    have hdiff : b * Real.sqrt A - Real.sqrt B ≤ b * Real.sqrt A - u := by linarith
    have hnn : 0 ≤ b * Real.sqrt A - Real.sqrt B := by linarith
    have hsq_le : (b * Real.sqrt A - Real.sqrt B) ^ 2 ≤ (b * Real.sqrt A - u) ^ 2 :=
      sq_le_sq' (by linarith) hdiff
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
    rw [Real.sqrt_mul hA B]
    nlinarith

lemma Lc_nonneg {b A B : ℝ} (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ Lc b A B := by
  have h := clipping_scalar_le (u := 0) hb hA hB (by simpa using hB)
  simpa using h

/-- Hilbert-space form of the negative-square clipping bound:
if `‖f‖^2 ≤ A` and `‖g‖^2 ≤ B` and `0 ≤ b`, then `2 * b * inner ℝ f g - ‖g‖^2 ≤ L_c(b, A, B)`. -/
theorem clipping_inner_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : H) {b A B : ℝ} (hb : 0 ≤ b) (hf : ‖f‖ ^ 2 ≤ A) (hg : ‖g‖ ^ 2 ≤ B) :
    2 * b * inner ℝ f g - ‖g‖ ^ 2 ≤ Lc b A B := by
  have hA : 0 ≤ A := le_trans (sq_nonneg _) hf
  have hB : 0 ≤ B := le_trans (sq_nonneg _) hg
  have hcs : inner ℝ f g ≤ Real.sqrt A * ‖g‖ := by
    calc inner ℝ f g ≤ |inner ℝ f g| := le_abs_self _
      _ ≤ ‖f‖ * ‖g‖ := abs_real_inner_le_norm f g
      _ ≤ Real.sqrt A * ‖g‖ := by
        gcongr
        exact Real.le_sqrt_of_sq_le hf
  have h1 : 2 * b * inner ℝ f g - ‖g‖ ^ 2 ≤ 2 * b * Real.sqrt A * ‖g‖ - ‖g‖ ^ 2 := by
    have h2 : 2 * b * inner ℝ f g ≤ 2 * b * (Real.sqrt A * ‖g‖) := by gcongr
    linarith
  exact le_trans h1 (clipping_scalar_le hb hA hB hg)

/-! ## Exact rational margin certificates -/

/-- K=11 signed-sum baseline margin: `10694708536 / 10^15`. -/
def baselineMargin : ℚ := 10694708536 / 10 ^ 15

/-- First refined clipping margin: `107482718905 / 10^15`. -/
def clipMargin1 : ℚ := 107482718905 / 10 ^ 15

/-- Second refined clipping margin (whole + right rank cuts): `480569365253 / 10^15`. -/
def clipMargin2 : ℚ := 480569365253 / 10 ^ 15

/-- Refined clipping threshold margin at ceiling `0.598193`: `170865407 / 10^15`. -/
def theta598193Margin : ℚ := 170865407 / 10 ^ 15

/-- Refined clipping second-kernel threshold margin at ceiling `0.5978625`: `14409927 / 10^15`. -/
def theta5978625Margin : ℚ := 14409927 / 10 ^ 15

theorem g94k_baseline_budget :
    baselineMargin < (10985406679 : ℚ) / 10 ^ 15 - (290698142 : ℚ) / 10 ^ 15 - 2 / 10 ^ 26 := by
  unfold baselineMargin
  norm_num

theorem g94x_initial_budget_ge :
    (1678958528695 : ℚ) / 10 ^ 15 ≤
      (600 / 599 : ℚ) * (218422655295126661 / 533250000000000000000) +
      (1 - 19116116268 / 10 ^ 15) / 599 - 1 / 10 ^ 30 -
      226852972539 / 10 ^ 15 - 173605265896 / 10 ^ 15 -
      290698142 / 10 ^ 15 - 1 / 10 ^ 26 := by
  norm_num

theorem g94x_cauchy_ceiling_1 :
    ((324 / 325 : ℚ) * 685527356708 + 796885127862) *
      (685527356708 + 982736463450) ≤ (1571475809790 : ℚ) ^ 2 ∧
    (1678958528695 : ℚ) / 10 ^ 15 - 1571475809790 / 10 ^ 15 = clipMargin1 := by
  unfold clipMargin1
  constructor <;> norm_num

theorem g94x_margin1_ratio_vs_baseline :
    (1005 / 100 : ℚ) * baselineMargin < clipMargin1 ∧
    clipMargin1 < (1006 / 100 : ℚ) * baselineMargin ∧
    clipMargin1 - baselineMargin = 96788010369 / 10 ^ 15 := by
  unfold baselineMargin clipMargin1
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem g94x_result2_base_cuts :
    (2079416767130 : ℚ) / 10 ^ 15 - 162839569554 / 10 ^ 15 - 72055086735 / 10 ^ 15 =
      1844522110841 / 10 ^ 15 := by
  norm_num

theorem g94x_cauchy_ceiling_2 :
    ((450497899414 : ℚ) + 796885127862) * (508679606446 + 982736463450) ≤
      (1363952745588 : ℚ) ^ 2 ∧
    (1844522110841 : ℚ) / 10 ^ 15 - 1363952745588 / 10 ^ 15 = clipMargin2 := by
  unfold clipMargin2
  constructor <;> norm_num

theorem g94x_margin2_ratio_vs_baseline :
    (449 / 10 : ℚ) * baselineMargin < clipMargin2 ∧
    clipMargin2 < (450 / 10 : ℚ) * baselineMargin ∧
    (447 / 100 : ℚ) * clipMargin1 < clipMargin2 ∧
    clipMargin2 < (448 / 100 : ℚ) * clipMargin1 := by
  unfold baselineMargin clipMargin1 clipMargin2
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem g94x_theta598193_certificate :
    (1678958528695 : ℚ) / 10 ^ 15 - 1678787633090 / 10 ^ 15 - 30198 / 10 ^ 15 =
      theta598193Margin := by
  unfold theta598193Margin
  norm_num

theorem g94x_theta5978625_certificate :
    ((450497899414 : ℚ) + 1365130093368) * (508679606446 + 1365130093368) ≤
      (1844522110841 - 30198 - 18217200 - 14409927 : ℚ) ^ 2 ∧
    (1844522110841 : ℚ) / 10 ^ 15 -
      (1844522110841 - 30198 - 18217200 - 14409927 : ℚ) / 10 ^ 15 -
      30198 / 10 ^ 15 - 18217200 / 10 ^ 15 = theta5978625Margin := by
  unfold theta5978625Margin
  constructor <;> norm_num

/-- 19-term (degree-18) Taylor rank-constant check justifying `M = 3.24` for `n ∈ [13, 22]`. -/
theorem rank_taylor_M324 :
    ∀ n ∈ Finset.Icc (13 : ℕ) 22,
      (n : ℚ) < ∑ k ∈ Finset.range 19,
        ((324 / 100 : ℚ) * ((n : ℚ) - 1) / (n : ℚ)) ^ k / (Nat.factorial k : ℚ) := by
  intro n hn
  fin_cases hn <;> norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms Lc_nonneg
#print axioms Lc_le_sq
#print axioms clipping_scalar_le
#print axioms clipping_inner_le
#print axioms g94k_baseline_budget
#print axioms g94x_initial_budget_ge
#print axioms g94x_cauchy_ceiling_1
#print axioms g94x_margin1_ratio_vs_baseline
#print axioms g94x_result2_base_cuts
#print axioms g94x_cauchy_ceiling_2
#print axioms g94x_margin2_ratio_vs_baseline
#print axioms g94x_theta598193_certificate
#print axioms g94x_theta5978625_certificate
#print axioms rank_taylor_M324

end TwinPrimes.BoundedGapSieve.K11ClippingMargin
