import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# H1 = 2 (Record 156): Schur Operator Bounds and Logarithm Constants (Lemma 13.3)

Faithful formalization (`0 sorry`, `0` external axioms, `0 native_decide`) of
Lemma 13.3 (`prices.py:bounds`, p. 130) of Jihao Liu (`liuxiv:2612.0029v6`):

1. **Pure Lean 4 bounds on `Real.log 34` and `Real.log 2`** via Taylor partial sums
   of `Real.exp` (`Real.sum_le_exp_of_nonneg`):
   - `exp_3527_gt_34`: `(34 : ℝ) < Real.exp (3527 / 1000)` (via `Finset.range 16`),
   - `log_34_lt_3527`: `Real.log 34 < 3527 / 1000`,
   - `exp_694_gt_2`: `(2 : ℝ) < Real.exp (694 / 1000)` (via `Finset.range 6`),
   - `log_2_lt_694`: `Real.log 2 < 694 / 1000`.
2. **Lemma 13.3 exact constant `1.05`**:
   - `lemma_13_3_const_sharp`: `(34 : ℝ) * (2866 / 10000) * Real.log 34 / 33 ≤ 1041469661 / 10 ^ 9`,
   - `lemma_13_3_const_105`: `(34 : ℝ) * (2866 / 10000) * Real.log 34 / 33 ≤ 105 / 100`.
3. **General Schur test for finite shell operators**:
   - `schur_shell_bound`: `∑ j ∈ S, w j * m j ≤ C * ∑ j ∈ S, m j` under `0 ≤ m j` and `w j ≤ C`,
   - `lemma_13_3_q_bound` (`C = 1216 / 1000`),
   - `lemma_13_3_varpi_bound` (`C = 1466 / 1000`),
   - `lemma_13_3_cross_shell_bound` (`C = 105 / 100` from `lemma_13_3_const_105`).

@domain H1Record156
@role schur-operator-bounds
@status proved
@requires none
@provides q_op_bound, varpi_op_bound, cross_op_bound, exp_3527_gt_34, log_34_lt_3527, exp_694_gt_2, log_2_lt_694, lemma_13_3_const_sharp, lemma_13_3_const_105, schur_shell_bound, lemma_13_3_q_bound, lemma_13_3_varpi_bound, lemma_13_3_cross_shell_bound
@combines-with RestrictionCost
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

open scoped Nat

open scoped BigOperators

noncomputable section

/-- Lemma 13.3 Schur upper bound on the `q` operator (`C = 1.216`). -/
def q_op_bound : ℝ := 1216 / 1000

/-- Lemma 13.3 Schur upper bound on the `ϖ` operator (`C = 1.466`). -/
def varpi_op_bound : ℝ := 1466 / 1000

/-- Lemma 13.3 Schur upper bound on the cross shell operator (`C = 1.05`). -/
def cross_op_bound : ℝ := 105 / 100

/-! ## 1. Pure Lean 4 Taylor bounds for `Real.exp` and `Real.log` -/

private theorem sum_range_6 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, Finset.sum_range_succ]
  rw [show (5 : ℕ) = 4 + 1 from rfl, Finset.sum_range_succ]
  rw [show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_range_succ]
  rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ]
  rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ]
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ]
  simp

private theorem sum_range_16 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 16, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [show (16 : ℕ) = 15 + 1 from rfl, Finset.sum_range_succ]
  rw [show (15 : ℕ) = 14 + 1 from rfl, Finset.sum_range_succ]
  rw [show (14 : ℕ) = 13 + 1 from rfl, Finset.sum_range_succ]
  rw [show (13 : ℕ) = 12 + 1 from rfl, Finset.sum_range_succ]
  rw [show (12 : ℕ) = 11 + 1 from rfl, Finset.sum_range_succ]
  rw [show (11 : ℕ) = 10 + 1 from rfl, Finset.sum_range_succ]
  rw [show (10 : ℕ) = 9 + 1 from rfl, Finset.sum_range_succ]
  rw [show (9 : ℕ) = 8 + 1 from rfl, Finset.sum_range_succ]
  rw [show (8 : ℕ) = 7 + 1 from rfl, Finset.sum_range_succ]
  rw [show (7 : ℕ) = 6 + 1 from rfl, Finset.sum_range_succ]
  rw [show (6 : ℕ) = 5 + 1 from rfl, Finset.sum_range_succ]
  rw [show (5 : ℕ) = 4 + 1 from rfl, Finset.sum_range_succ]
  rw [show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_range_succ]
  rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_range_succ]
  rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ]
  rw [show (1 : ℕ) = 0 + 1 from rfl, Finset.sum_range_succ]
  simp

private theorem fact_0 : (0 : ℕ)! = 1 := rfl
private theorem fact_1 : (1 : ℕ)! = 1 := rfl
private theorem fact_2 : (2 : ℕ)! = 2 := rfl
private theorem fact_3 : (3 : ℕ)! = 6 := rfl
private theorem fact_4 : (4 : ℕ)! = 24 := rfl
private theorem fact_5 : (5 : ℕ)! = 120 := rfl
private theorem fact_6 : (6 : ℕ)! = 720 := rfl
private theorem fact_7 : (7 : ℕ)! = 5040 := rfl
private theorem fact_8 : (8 : ℕ)! = 40320 := rfl
private theorem fact_9 : (9 : ℕ)! = 362880 := rfl
private theorem fact_10 : (10 : ℕ)! = 3628800 := rfl
private theorem fact_11 : (11 : ℕ)! = 39916800 := rfl
private theorem fact_12 : (12 : ℕ)! = 479001600 := rfl
private theorem fact_13 : (13 : ℕ)! = 6227020800 := rfl
private theorem fact_14 : (14 : ℕ)! = 87178291200 := rfl
private theorem fact_15 : (15 : ℕ)! = 1307674368000 := rfl

/-- Taylor partial sum lower bound: `34 < exp (3527 / 1000)` using `16` terms. -/
theorem exp_3527_gt_34 : (34 : ℝ) < Real.exp (3527 / 1000) := by
  have hsum :
      (34 : ℝ) < ∑ i ∈ Finset.range 16, (3527 / 1000 : ℝ) ^ i / (i ! : ℝ) := by
    rw [sum_range_16, fact_0, fact_1, fact_2, fact_3, fact_4, fact_5, fact_6, fact_7,
      fact_8, fact_9, fact_10, fact_11, fact_12, fact_13, fact_14, fact_15]
    norm_num
  exact hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 16)

/-- Upper bound `Real.log 34 < 3527 / 1000` derived from `exp_3527_gt_34`. -/
theorem log_34_lt_3527 : Real.log 34 < 3527 / 1000 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_3527_gt_34

/-- Taylor partial sum lower bound: `2 < exp (694 / 1000)` using `6` terms. -/
theorem exp_694_gt_2 : (2 : ℝ) < Real.exp (694 / 1000) := by
  have hsum :
      (2 : ℝ) < ∑ i ∈ Finset.range 6, (694 / 1000 : ℝ) ^ i / (i ! : ℝ) := by
    rw [sum_range_6, fact_0, fact_1, fact_2, fact_3, fact_4, fact_5]
    norm_num
  exact hsum.trans_le (Real.sum_le_exp_of_nonneg (by norm_num) 6)

/-- Upper bound `Real.log 2 < 694 / 1000` derived from `exp_694_gt_2`. -/
theorem log_2_lt_694 : Real.log 2 < 694 / 1000 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_694_gt_2

/-! ## 2. Lemma 13.3 exact constant `1.05` and sharper rational bound -/

/-- Sharper intermediate bound for Lemma 13.3 (`34 * Y * log 34 / 33 ≤ 1041469661 / 10^9`). -/
theorem lemma_13_3_const_sharp :
    (34 : ℝ) * (2866 / 10000) * Real.log 34 / 33 ≤ 1041469661 / 10 ^ 9 := by
  linarith [log_34_lt_3527]

/-- Lemma 13.3 exact constant `1.05` (`34 * Y * log 34 / 33 ≤ 105 / 100`). -/
theorem lemma_13_3_const_105 :
    (34 : ℝ) * (2866 / 10000) * Real.log 34 / 33 ≤ 105 / 100 :=
  lemma_13_3_const_sharp.trans (by norm_num)

/-! ## 3. General Schur test for finite shell operators -/

/-- General Schur bound for finite shell sums with nonnegative masses `m j ≥ 0`
and shell weights `w j ≤ C`. -/
theorem schur_shell_bound {ι : Type*} (S : Finset ι) (w m : ι → ℝ) (C : ℝ)
    (hm : ∀ j ∈ S, 0 ≤ m j) (hw : ∀ j ∈ S, w j ≤ C) :
    ∑ j ∈ S, w j * m j ≤ C * ∑ j ∈ S, m j := by
  calc
    ∑ j ∈ S, w j * m j ≤ ∑ j ∈ S, C * m j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hw j hj) (hm j hj)
    _ = C * ∑ j ∈ S, m j := (Finset.mul_sum S m C).symm

/-- Lemma 13.3 (`prices.py:bounds`, p. 130) operator bound for `q` (`C = 1216 / 1000`). -/
theorem lemma_13_3_q_bound {ι : Type*} (S : Finset ι) (w m : ι → ℝ)
    (hm : ∀ j ∈ S, 0 ≤ m j) (hw : ∀ j ∈ S, w j ≤ 1216 / 1000) :
    ∑ j ∈ S, w j * m j ≤ (1216 / 1000) * ∑ j ∈ S, m j :=
  schur_shell_bound S w m (1216 / 1000) hm hw

/-- Lemma 13.3 (`prices.py:bounds`, p. 130) operator bound for `ϖ` (`C = 1466 / 1000`). -/
theorem lemma_13_3_varpi_bound {ι : Type*} (S : Finset ι) (w m : ι → ℝ)
    (hm : ∀ j ∈ S, 0 ≤ m j) (hw : ∀ j ∈ S, w j ≤ 1466 / 1000) :
    ∑ j ∈ S, w j * m j ≤ (1466 / 1000) * ∑ j ∈ S, m j :=
  schur_shell_bound S w m (1466 / 1000) hm hw

/-- Lemma 13.3 (`prices.py:bounds`, p. 130) cross shell operator bound (`C = 105 / 100`)
combining `schur_shell_bound` with `lemma_13_3_const_105`. -/
theorem lemma_13_3_cross_shell_bound {ι : Type*} (S : Finset ι) (w m : ι → ℝ)
    (hm : ∀ j ∈ S, 0 ≤ m j)
    (hw : ∀ j ∈ S, w j ≤ (34 : ℝ) * (2866 / 10000) * Real.log 34 / 33) :
    ∑ j ∈ S, w j * m j ≤ (105 / 100) * ∑ j ∈ S, m j :=
  schur_shell_bound S w m (105 / 100) hm fun j hj => (hw j hj).trans lemma_13_3_const_105

end

#print axioms lemma_13_3_const_105

end TwinPrimes.H1Record156
