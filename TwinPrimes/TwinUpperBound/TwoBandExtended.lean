import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
@domain: TwinUpperBound
@role: theorem
@status: unconditional
@requires: Mathlib.Data.Real.Basic
@provides: direction, correction, discard, recover, caps, strata, strict_gain, relaxed
@combines-with: TwoBandCore, UpperSieveContract, UpperTarget

# Two-Band Sieve Extended Dual Caps and Relaxed Transfer

Extended identities, dual cap inequalities on `Ω ≤ 3`, strict gain bound,
and relaxed cut transfer for the two-band sieve upper bound.
-/

namespace TwinPrimes.TwinUpperBound.TwoBandExtended

theorem direction : ∀ (A M U E : ℝ), M < U → A - U / 2 + E < A - M / 2 + E := by
  intro A M U E h
  linarith

theorem correction : ∀ (a b : ℝ), max 0 (1 - a - b) = 1 - a - b + max 0 (a + b - 1) := by
  intro a b
  rcases le_total (a + b) 1 with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

theorem discard : ∀ (a m e n y : ℝ), n ≤ a - m / 2 + e - y / 2 → 0 ≤ y → n ≤ a - m / 2 + e := by
  intro a m e n y h hy
  linarith

/-- Input counts on Ω ≤ 3 split by k = 0,1,2. The support restriction is external. -/
theorem recover (z s d : ℝ) :
    z = (z + s + d) - (s + 2 * d) + d ∧ s = (s + 2 * d) - 2 * d := by
  constructor <;> ring

/-- Exact dual tests for the three caps. -/
theorem caps (i j : ℕ) (hne : 1 ≤ i + j) :
    let k := (i : ℝ) + (j : ℝ)
    let e := max 0 (k / 2 - 1)
    k / 2 ≤ 1 + e ∧
    (i : ℝ) + j / 2 ≤ 1 + 4 * e + (if i = 2 ∧ j = 0 then (1 : ℝ) else 0)
                              + (if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0) ∧
    k ≤ 1 + 4 * e + (if i + j = 2 then (1 : ℝ) else 0) := by
  dsimp only
  by_cases h : 3 ≤ i + j
  · have hh : (3 : ℝ) ≤ (i : ℝ) + (j : ℝ) := by exact_mod_cast h
    have hj : 0 ≤ (j : ℝ) := by positivity
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ ((i : ℝ) + j) / 2 - 1)]
    split_ifs <;> constructor <;> try constructor
    all_goals linarith
  · have hi : i ≤ 2 := by omega
    have hj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> norm_num at *

/-- On the stratum Ω ≤ 3 the number k of distinct marks is at most two.
The two assertions concern the zero and singleton indicators. -/
theorem strata (k : ℕ) (hk : k ≤ 2) :
    (if k = 0 then (1 : ℝ) else 0) = 1 - (k : ℝ) + (if k = 2 then (1 : ℝ) else 0) ∧
    (if k = 1 then (1 : ℝ) else 0) = (k : ℝ) - 2 * (if k = 2 then (1 : ℝ) else 0) := by
  interval_cases k <;> norm_num

/-- Finite version of the strict bound. z counts all zero marks, s and d
count single and double marks on Ω ≤ 3. h are omitted singletons. -/
theorem strict_gain (z s d h u v w : ℝ)
    (hh : 0 ≤ h) (hbase : z + (s + h) / 2 ≤ u - v / 2 + w)
    (hgain : (s + 2 * d) - 2 * d > 2 * (u - v / 2 + w - 63 / 20)) :
    z < 63 / 20 := by
  linarith

/-- Transfer a relaxed cut. L lower-bounds the relaxed count, J upper-bounds
the part with one further marked prime, V and Y are on Ω ≤ 3. -/
theorem relaxed (L J R D V Y : ℝ)
    (hl : L ≤ R) (hj : D ≤ J) (hs : R - D ≤ V - 2 * Y)
    (h : J < L - 2 * ((790727435540934846182222349 : ℝ) / 250000000000000000000000000 - 63 / 20)) :
    V - 2 * Y > 3227435540934846182222349 / 125000000000000000000000000 := by
  have delta : 2 * ((790727435540934846182222349 : ℝ) / 250000000000000000000000000 - 63 / 20) = 3227435540934846182222349 / 125000000000000000000000000 := by norm_num
  linarith

#print axioms direction
#print axioms correction
#print axioms discard
#print axioms recover
#print axioms caps
#print axioms strata
#print axioms strict_gain
#print axioms relaxed

end TwinPrimes.TwinUpperBound.TwoBandExtended
