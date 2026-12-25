import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Rational Certificate for `H₁ ≤ 156` (`verify156` / Proposition 12.6 & Equation (16.8))

Pure Lean 4 verification (`0 sorry`, `0` external axioms, `0 native_decide`) of the exact
integer and rational endpoint arithmetic in `verify156/checktotals.py`, using the recorded
dyadic/decimal endpoints from `combined192.json` and `combined256.json` (scale `10^18`):

1. **Proposition 12.6 exact enclosure**:
   `2094547830320567923 - 4050047471091288 - 1134989787143306791 = 955507995706169844`
   in `ℤ` and `ℝ / 10^18`, yielding `prop_12_6_PFU_lower`.
2. **Equation (16.8) exact margin (`R = 192` frequencies)**:
   First-choice surplus `206915651483952 / 10^18 > 206915 / 10^9`,
   second-choice surplus `71394337692673 / 10^18 > 71393 / 10^9 > 0`.
3. **Equation (16.8) exact margin (`R = 256` frequencies)**:
   `D0_256_upper_int ≤ 954975308724000000`,
   first-choice surplus `210120332144815 / 10^18 > 210120 / 10^9`,
   second-choice surplus `74599018353536 / 10^18 > 74598 / 10^9 > 0`.

@domain H1Record156
@role exact-rational-certificate
@status proved
@requires Mathlib.Data.Real.Basic, Mathlib.Tactic.Linarith, Mathlib.Tactic.NormNum
@provides PFU_lower_int, restr_upper_int, loss_upper_int, D0_192_upper_int, D0_256_upper_int, del_upper_int, prop_12_6_exact_int, prop_12_6_exact_real, prop_12_6_PFU_lower, first_choice_192_exact, second_choice_192_exact, first_choice_192_gt_206915, second_choice_192_gt_71393, second_choice_192_real_pos, first_choice_256_exact, second_choice_256_exact, first_choice_256_gt_210120, second_choice_256_gt_74598, second_choice_256_real_pos, D0_256_upper_le
@combines-with none
-/

namespace TwinPrimes.H1Record156

/-! ## 1. Proposition 12.6 exact enclosure verification -/

/-- Exact integer enclosure identity for Proposition 12.6 (in units of `10^(-18)`). -/
theorem prop_12_6_exact_int :
    (2094547830320567923 : ℤ) - 4050047471091288 - 1134989787143306791 =
      955507995706169844 := by
  norm_num

/-- Exact real enclosure identity for Proposition 12.6 scaled by `10^18`. -/
theorem prop_12_6_exact_real :
    (2094547830320567923 : ℝ) / 10 ^ 18 - (4050047471091288 : ℝ) / 10 ^ 18 -
        (1134989787143306791 : ℝ) / 10 ^ 18 =
      (955507995706169844 : ℝ) / 10 ^ 18 := by
  norm_num

/-- Proposition 12.6 lower bound on `2 * cross - qNormSq - vNormSq` from certified endpoints. -/
theorem prop_12_6_PFU_lower (cross qNormSq vNormSq : ℝ)
    (hcross : 2 * cross ≥ (2094547830320567923 : ℝ) / 10 ^ 18)
    (hq : qNormSq ≤ (4050047471091288 : ℝ) / 10 ^ 18)
    (hv : vNormSq ≤ (1134989787143306791 : ℝ) / 10 ^ 18) :
    2 * cross - qNormSq - vNormSq ≥ (955507995706169844 : ℝ) / 10 ^ 18 := by
  have hexact :
      (2094547830320567923 : ℝ) / 10 ^ 18 - (4050047471091288 : ℝ) / 10 ^ 18 -
          (1134989787143306791 : ℝ) / 10 ^ 18 =
        (955507995706169844 : ℝ) / 10 ^ 18 :=
    prop_12_6_exact_real
  linarith

/-! ## 2. Recorded integer endpoints (`verify156`, scale `10^18`) -/

/-- Certified lower endpoint for `prime_unrestricted_lower` in units of `10^(-18)`. -/
def PFU_lower_int : ℤ := 955507995706169844

/-- Certified upper endpoint for `prime_deletion_upper` in units of `10^(-18)`. -/
def restr_upper_int : ℤ := 19679649802718

/-- Certified upper endpoint for the second-choice loss term in units of `10^(-18)`. -/
def loss_upper_int : ℤ := 135521313791279

/-- Certified upper endpoint for `D0_upper` at `R = 192` frequencies in units of `10^(-18)`. -/
def D0_192_upper_int : ℤ := 954978513403983774

/-- Certified upper endpoint for `D0_upper` at `R = 256` frequencies in units of `10^(-18)`. -/
def D0_256_upper_int : ℤ := 954975308723322911

/-- Certified upper endpoint for `ordinary_deletion_upper` in units of `10^(-18)`. -/
def del_upper_int : ℤ := 302887000899400

/-! ## 3. Equation (16.8) exact margin (`192` frequencies) -/

/-- Exact integer excess for the first choice at `R = 192` frequencies. -/
theorem first_choice_192_exact :
    PFU_lower_int - restr_upper_int - D0_192_upper_int - del_upper_int = 206915651483952 := by
  unfold PFU_lower_int restr_upper_int D0_192_upper_int del_upper_int
  norm_num

/-- Exact integer excess for the second choice at `R = 192` frequencies. -/
theorem second_choice_192_exact :
    PFU_lower_int - restr_upper_int - loss_upper_int - D0_192_upper_int - del_upper_int =
      71394337692673 := by
  unfold PFU_lower_int restr_upper_int loss_upper_int D0_192_upper_int del_upper_int
  norm_num

/-- Rational lower bound `> 206915 / 10^9` for the first-choice surplus at `R = 192`. -/
theorem first_choice_192_gt_206915 :
    (206915 : ℚ) / 10 ^ 9 < (206915651483952 : ℚ) / 10 ^ 18 := by
  norm_num

/-- Rational lower bound `> 71393 / 10^9` for the second-choice surplus at `R = 192`. -/
theorem second_choice_192_gt_71393 :
    (71393 : ℚ) / 10 ^ 9 < (71394337692673 : ℚ) / 10 ^ 18 := by
  norm_num

/-- Strict positivity in `ℝ` of the second-choice surplus at `R = 192`. -/
theorem second_choice_192_real_pos :
    (0 : ℝ) < (71394337692673 : ℝ) / 10 ^ 18 := by
  norm_num

/-- Upper check `D0_192_upper ≤ 954978513404000000` from `checktotals.py`. -/
theorem D0_192_upper_le :
    D0_192_upper_int ≤ 954978513404000000 := by
  unfold D0_192_upper_int
  norm_num

/-- Equation (16.8) real second-choice positivity from `R = 192` endpoint bounds. -/
theorem eq_16_8_second_choice_192_pos (pfu restr loss d0 del : ℝ)
    (hpfu : (PFU_lower_int : ℝ) / 10 ^ 18 ≤ pfu)
    (hrestr : restr ≤ (restr_upper_int : ℝ) / 10 ^ 18)
    (hloss : loss ≤ (loss_upper_int : ℝ) / 10 ^ 18)
    (hd0 : d0 ≤ (D0_192_upper_int : ℝ) / 10 ^ 18)
    (hdel : del ≤ (del_upper_int : ℝ) / 10 ^ 18) :
    (0 : ℝ) < pfu - restr - loss - d0 - del := by
  have hexact :
      (PFU_lower_int : ℝ) / 10 ^ 18 - (restr_upper_int : ℝ) / 10 ^ 18 -
          (loss_upper_int : ℝ) / 10 ^ 18 - (D0_192_upper_int : ℝ) / 10 ^ 18 -
          (del_upper_int : ℝ) / 10 ^ 18 =
        (71394337692673 : ℝ) / 10 ^ 18 := by
    unfold PFU_lower_int restr_upper_int loss_upper_int D0_192_upper_int del_upper_int
    norm_num
  have hpos : (0 : ℝ) < (71394337692673 : ℝ) / 10 ^ 18 := second_choice_192_real_pos
  linarith

/-! ## 4. `256`-frequency exact certificate (`combined256.json`) -/

/-- Upper check `D0_256_upper ≤ 954975308724000000` from `checktotals.py`. -/
theorem D0_256_upper_le :
    D0_256_upper_int ≤ 954975308724000000 := by
  unfold D0_256_upper_int
  norm_num

/-- Scaled rational upper check `D0_256_upper / 10^18 ≤ 954975308724000000 / 10^18`. -/
theorem D0_256_upper_rat_le :
    (D0_256_upper_int : ℚ) / 10 ^ 18 ≤ (954975308724000000 : ℚ) / 10 ^ 18 := by
  unfold D0_256_upper_int
  norm_num

/-- Exact integer excess for the first choice at `R = 256` frequencies. -/
theorem first_choice_256_exact :
    PFU_lower_int - restr_upper_int - D0_256_upper_int - del_upper_int = 210120332144815 := by
  unfold PFU_lower_int restr_upper_int D0_256_upper_int del_upper_int
  norm_num

/-- Exact integer excess for the second choice at `R = 256` frequencies. -/
theorem second_choice_256_exact :
    PFU_lower_int - restr_upper_int - loss_upper_int - D0_256_upper_int - del_upper_int =
      74599018353536 := by
  unfold PFU_lower_int restr_upper_int loss_upper_int D0_256_upper_int del_upper_int
  norm_num

/-- Rational lower bound `> 210120 / 10^9` for the first-choice surplus at `R = 256`. -/
theorem first_choice_256_gt_210120 :
    (210120 : ℚ) / 10 ^ 9 < (210120332144815 : ℚ) / 10 ^ 18 := by
  norm_num

/-- Rational lower bound `> 74598 / 10^9` for the second-choice surplus at `R = 256`. -/
theorem second_choice_256_gt_74598 :
    (74598 : ℚ) / 10 ^ 9 < (74599018353536 : ℚ) / 10 ^ 18 := by
  norm_num

/-- Strict positivity in `ℝ` of the second-choice surplus at `R = 256`. -/
theorem second_choice_256_real_pos :
    (0 : ℝ) < (74599018353536 : ℝ) / 10 ^ 18 := by
  norm_num

/-- Equation (16.8) real second-choice positivity from `R = 256` endpoint bounds. -/
theorem eq_16_8_second_choice_256_pos (pfu restr loss d0 del : ℝ)
    (hpfu : (PFU_lower_int : ℝ) / 10 ^ 18 ≤ pfu)
    (hrestr : restr ≤ (restr_upper_int : ℝ) / 10 ^ 18)
    (hloss : loss ≤ (loss_upper_int : ℝ) / 10 ^ 18)
    (hd0 : d0 ≤ (D0_256_upper_int : ℝ) / 10 ^ 18)
    (hdel : del ≤ (del_upper_int : ℝ) / 10 ^ 18) :
    (0 : ℝ) < pfu - restr - loss - d0 - del := by
  have hexact :
      (PFU_lower_int : ℝ) / 10 ^ 18 - (restr_upper_int : ℝ) / 10 ^ 18 -
          (loss_upper_int : ℝ) / 10 ^ 18 - (D0_256_upper_int : ℝ) / 10 ^ 18 -
          (del_upper_int : ℝ) / 10 ^ 18 =
        (74599018353536 : ℝ) / 10 ^ 18 := by
    unfold PFU_lower_int restr_upper_int loss_upper_int D0_256_upper_int del_upper_int
    norm_num
  have hpos : (0 : ℝ) < (74599018353536 : ℝ) / 10 ^ 18 := second_choice_256_real_pos
  linarith

#print axioms prop_12_6_PFU_lower
#print axioms first_choice_192_exact
#print axioms second_choice_192_exact
#print axioms first_choice_192_gt_206915
#print axioms second_choice_192_gt_71393
#print axioms second_choice_192_real_pos
#print axioms D0_256_upper_le
#print axioms first_choice_256_exact
#print axioms second_choice_256_exact
#print axioms first_choice_256_gt_210120
#print axioms second_choice_256_gt_74598
#print axioms second_choice_256_real_pos

end TwinPrimes.H1Record156
