import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# H1 ≤ 156: The 81 `S`-Row Parameters and Terminal Constant (`2.70018`)

Faithful formalization (`0 sorry`, `0` external axioms, `0 native_decide`) of the
81 `S`-row parameters `sRowInts`, rational increments `sRowT`, `sRowOmega`, and
`sRowCostJ`, and the exact terminal constant `2.70018` from Jihao Liu
(`liuxiv:2612.0029v6`, Definition 2.5, Lemma 10.6, Proposition 10.9) and
`verify156/main/full/prices.py` (`terms()`).

Verified results:
1. `sRowInts : List ℕ` (the 81 exact `S`-row integer parameters), with `decide` proofs:
   - `sRowInts_length : sRowInts.length = 81`,
   - `sRowInts_strictly_increasing : sRowInts.Pairwise (· < ·)`,
   - `sRowInts_bounds : ∀ s ∈ sRowInts, 400000 < s ∧ s ≤ 428231`.
2. Rational increment `sRowT` and `prices.py:terms()` formulas `sRowOmega`, `sRowCostJ`:
   - `sRowOmega_pos : 0 ≤ tPrev → tPrev < tCurr → 0 < sRowOmega tPrev tCurr`,
   - `sRowCostJ_pos : 0 < t → t < 1 / 10 → 0 < sRowCostJ t`,
   - `sRowOmega_telescope`: telescoping sum identity for `sRowOmega`.
3. Exact terminal mixture weights `v0, v1, v2, v3` and moments `m1, m2` from
   `mixture.json` (`3` leading weights and total weight sum `999999999998` over all
   `338` entries) and `norm_num` bounds:
   - `terminal_const_le_270018 : (m1 - m2) / m1 ^ 2 ≤ 270018 / 100000`,
   - `terminal_const_exact_ceil : (m1 - m2) / m1 ^ 2 ≤ 2700172048053611395 / 10 ^ 18`.

@domain H1Record156
@role s-row-parameters-81-and-terminal-constant
@status proved
@requires none
@provides sRowInts, sRowInts_length, sRowInts_strictly_increasing, sRowInts_bounds, sRowT, sRowOmega, sRowCostJ, sRowOmega_pos, sRowCostJ_pos, sRowOmega_telescope, mixtureWeightSum, v0, v1, v2, v3, m1, m2, terminal_const_le_270018, terminal_const_exact_ceil, terminal_const_exact_floor
@combines-with ParametersAndRows
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

open scoped BigOperators

/-! ## 1. The 81 `S`-row integer parameters (`prices.py:13-22`) -/

/-- Exact list of the `81` integer `S`-row parameters `S` from `prices.py`. -/
def sRowInts : List ℕ :=
  [400074, 400406, 400734, 401062, 401394, 401722, 402054, 402382, 402714,
   403042, 403370, 403702, 404030, 404362, 404690, 405022, 405350, 405691,
   406052, 406408, 406768, 407124, 407484, 407840, 408196, 408556, 408912,
   409272, 409628, 409989, 410344, 410700, 411061, 411417, 411777, 412133,
   412493, 412849, 413205, 413565, 413921, 414281, 414637, 414997, 415353,
   415709, 416069, 416425, 416786, 417142, 417502, 417858, 418214, 418574,
   418930, 419290, 419646, 420006, 420362, 420718, 421078, 421434, 421794,
   422150, 422511, 422867, 423222, 423583, 423939, 424299, 424655, 425015,
   425371, 425727, 426087, 426443, 426803, 427159, 427519, 427875, 428231]

theorem sRowInts_length : sRowInts.length = 81 := by
  decide

theorem sRowInts_strictly_increasing : sRowInts.Pairwise (· < ·) := by
  decide

theorem sRowInts_bounds : ∀ s ∈ sRowInts, 400000 < s ∧ s ≤ 428231 := by
  decide

/-! ## 2. Rational increments and `prices.py:terms()` formulas -/

/-- Rational increment `t(s) = (s - 400000) / 10^6` (`prices.py:29`). -/
def sRowT (s : ℕ) : ℚ :=
  ((s : ℚ) - 400000) / 10 ^ 6

/-- Annular weight increment `A(tPrev, tCurr) = (3300 * 625 / 720) * (tCurr^4 - tPrev^4)`
(`prices.py:31`). -/
def sRowOmega (tPrev tCurr : ℚ) : ℚ :=
  (3300 * 625 / 720) * (tCurr ^ 4 - tPrev ^ 4)

/-- `S`-row cost denominator `J(t)` (`prices.py:32-33`). -/
def sRowCostJ (t : ℚ) : ℚ :=
  let base := (1230 - 1100 * min t (264 / 10000)) * t ^ 2
  if t ≤ 264 / 10000 then base
  else base * (628 / 617) * ((1472 / 10000) / (1 / 5 - 2 * t)) ^ 2

theorem sRowOmega_pos (tPrev tCurr : ℚ) (h0 : 0 ≤ tPrev) (hlt : tPrev < tCurr) :
    0 < sRowOmega tPrev tCurr := by
  unfold sRowOmega
  have hfact :
      tCurr ^ 4 - tPrev ^ 4 =
        (tCurr - tPrev) * (tCurr + tPrev) * (tCurr ^ 2 + tPrev ^ 2) := by
    ring
  have h1 : 0 < tCurr - tPrev := by linarith
  have h2 : 0 < tCurr + tPrev := by linarith
  have h3 : 0 < tCurr ^ 2 + tPrev ^ 2 := by
    have hcurr : 0 < tCurr := lt_of_le_of_lt h0 hlt
    positivity
  rw [hfact]
  positivity

theorem sRowCostJ_pos (t : ℚ) (ht0 : 0 < t) (ht1 : t < 1 / 10) :
    0 < sRowCostJ t := by
  unfold sRowCostJ
  dsimp only
  have hmin : min t (264 / 10000) ≤ 264 / 10000 := min_le_right _ _
  have hlin : 0 < 1230 - 1100 * min t (264 / 10000) := by linarith
  have hbase : 0 < (1230 - 1100 * min t (264 / 10000)) * t ^ 2 := by positivity
  split_ifs with hle
  · exact hbase
  · have hden : 0 < 1 / 5 - 2 * t := by linarith
    positivity

theorem sRowOmega_telescope (f : ℕ → ℚ) (n : ℕ) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.range n, sRowOmega (f k) (f (k + 1)) = (3300 * 625 / 720) * (f n) ^ 4 := by
  induction n with
  | zero =>
      simp [hf0]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold sRowOmega
      ring

/-! ## 3. Exact terminal constant `2.70018` (`prices.py:33-37` and `mixture.json`) -/

/-- Exact sum of all `338` integer weights in `mixture.json`. -/
def mixtureWeightSum : ℕ := 999999999998

/-- Leading mixture weight `v₀` corresponding to `["small", 1000002]` (`s₀ = 999 / 10000`). -/
def v0 : ℚ := (124 * 1000002 : ℚ) / (125 * (mixtureWeightSum : ℚ))

/-- Second mixture weight `v₁` corresponding to `["r2199", 543023126]` (`s₁ = 2199 / 10000`). -/
def v1 : ℚ := (124 * 543023126 : ℚ) / (125 * (mixtureWeightSum : ℚ))

/-- Third mixture weight `v₂` corresponding to `["r2760", 977463153106]` (`s₂ = 2760 / 10000`). -/
def v2 : ℚ := (124 * 977463153106 : ℚ) / (125 * (mixtureWeightSum : ℚ))

/-- Residual mixture weight `v₃ = 1 / 125` (`s₃ = 699 / 10000`). -/
def v3 : ℚ := 1 / 125

/-- First moment `m₁ = ∑ i, vᵢ * (sᵢ / 10000)` (`prices.py:35`). -/
def m1 : ℚ :=
  v0 * (999 / 10000) + v1 * (2199 / 10000) + v2 * (2760 / 10000) + v3 * (699 / 10000)

/-- Second moment `m₂ = ∑ i, vᵢ * (sᵢ / 10000)^2` (`prices.py:35`). -/
def m2 : ℚ :=
  v0 * (999 / 10000) ^ 2 + v1 * (2199 / 10000) ^ 2 +
    v2 * (2760 / 10000) ^ 2 + v3 * (699 / 10000) ^ 2

/-- Upper bound `(m1 - m2) / m1 ^ 2 ≤ 2.70018` (`prices.py:37-38`). -/
theorem terminal_const_le_270018 :
    (m1 - m2) / m1 ^ 2 ≤ 270018 / 100000 := by
  unfold m1 m2 v0 v1 v2 v3 mixtureWeightSum
  norm_num

/-- Exact `10^18` ceiling certificate `(m1 - m2) / m1 ^ 2 ≤ 2700172048053611395 / 10 ^ 18`
(`prices.py:37`). -/
theorem terminal_const_exact_ceil :
    (m1 - m2) / m1 ^ 2 ≤ 2700172048053611395 / 10 ^ 18 := by
  unfold m1 m2 v0 v1 v2 v3 mixtureWeightSum
  norm_num

/-- Matching strict `10^18` lower bound confirming `ceil(terminal * 10^18) = 2700172048053611395`. -/
theorem terminal_const_exact_floor :
    (2700172048053611394 : ℚ) / 10 ^ 18 < (m1 - m2) / m1 ^ 2 := by
  unfold m1 m2 v0 v1 v2 v3 mixtureWeightSum
  norm_num

#print axioms sRowInts_length
#print axioms sRowInts_strictly_increasing
#print axioms sRowInts_bounds
#print axioms sRowOmega_pos
#print axioms sRowCostJ_pos
#print axioms sRowOmega_telescope
#print axioms terminal_const_le_270018
#print axioms terminal_const_exact_ceil
#print axioms terminal_const_exact_floor

end TwinPrimes.H1Record156
