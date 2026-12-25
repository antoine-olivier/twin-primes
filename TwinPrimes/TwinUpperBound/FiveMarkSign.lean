import Std

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Std
@provides: after_five, after_four, small_lower, combine, small_signed, majorant, marked_upper
@combines-with: SignedMajorant, PascadiPlacement, DoubledWeightCredit

# Upper Sieve Signed Weight Identities

Finite checks for the signed weight. All variables are integers.
A doubled weight is indicated by the suffix `2`. In (20) the quantity
`J` may be a half-integer. The proof uses `j2 = 2 * J`. In the exact
least-factor decomposition below the letters `T` and `E` denote counts,
not sieve coefficients. Compare Part II (16), (20), (21), (30)
and Part IV (3), (6). The inputs include each counting identity
and each pointwise sieve bound, not a prime-distribution assertion.
-/

namespace TwinPrimes.TwinUpperBound.FiveMarkSign

-- T3 is split into the retained portion G3 and a discarded portion B3.
-- The target may be a sum of cofactor indicators over all first marks.
theorem after_five (target E1 E2 E3 E4 T2 G3 B3 T4 T5 : Int)
    (one : target = E1 - T2) (two : T2 = E2 - (G3 + B3))
    (three : G3 = E3 - T4) (four : T4 = E4 - T5)
    (omitted : 0 ≤ B3)
    (L1 U2 L3 U4 L5 : Int)
    (h1 : L1 ≤ E1) (h2 : E2 ≤ U2) (h3 : L3 ≤ E3)
    (h4 : E4 ≤ U4) (h5 : L5 ≤ T5) :
    -target ≤ -L1 + U2 - L3 + U4 - L5 := by
  omega

-- Leaving T4 as a terminal count gives the four-stage variant.
theorem after_four (target E1 E2 E3 T2 G3 B3 T4 : Int)
    (one : target = E1 - T2) (two : T2 = E2 - (G3 + B3))
    (three : G3 = E3 - T4) (omitted : 0 ≤ B3)
    (L1 U2 L3 U4 : Int)
    (h1 : L1 ≤ E1) (h2 : E2 ≤ U2) (h3 : L3 ≤ E3)
    (h4 : T4 ≤ U4) :
    -target ≤ -L1 + U2 - L3 + U4 := by
  omega

-- Part IV, Lemma 2. A lower weight need not be nonnegative.
theorem small_lower (L U i j : Int)
    (lo : L ≤ i) (hi : i ≤ U) (low : j ≤ 1) :
    U * j - (U - L) ≤ i * j := by
  have h := Int.mul_nonneg (Int.sub_nonneg.mpr hi) (Int.sub_nonneg.mpr low)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one] at h
  omega

-- The two sums of Part II, Section 9, are bounded separately.
theorem combine (i k j0 neg : Int)
    (a : i ≤ j0) (b : -(k * i) ≤ neg) :
    (2 - k) * i ≤ 2 * j0 + neg := by
  rw [Int.sub_mul]
  omega

-- For 0 <= k <= 6, 2J >= -4. The small-prime error in 2F*
-- compensates for using U in place of the exact small-prime indicator.
theorem small_signed (L U i j2 : Int)
    (lo : L ≤ i) (hi : i ≤ U) (floor : -4 ≤ j2) :
    i * j2 ≤ U * j2 + 4 * (U - L) := by
  have h := Int.mul_nonneg (Int.sub_nonneg.mpr hi)
    (show (0 : Int) ≤ j2 + 4 by omega)
  simp only [Int.sub_mul, Int.mul_add, Int.mul_comm U 4, Int.mul_comm i 4] at h
  omega

-- Off the support of R_b the exceptional weight is still needed.
-- On its support both indicators equal one and no mark is present.
theorem majorant (L U i0 i k j2 rb : Int)
    (lo : L ≤ i0) (hi : i0 ≤ U)
    (small : i0 = 0 ∨ i0 = 1) (medium : i = 0 ∨ i = 1)
    (marks : k ≤ 6) (bound : (2 - k) * i ≤ j2)
    (support : rb = 0 ∨ (rb = 1 ∧ i0 = 1 ∧ i = 1 ∧ k = 0)) :
    2 * rb ≤ U * j2 + 4 * (U - L) + i0 * i * max (k - 2) 0 := by
  have floor : -4 ≤ j2 := by
    rcases medium with h | h <;> rw [h] at bound <;> simp at bound <;> omega
  have cover := small_signed L U i0 j2 lo hi floor
  rcases small with a | a <;> rcases medium with b | b <;>
    subst i0 <;> subst i <;> simp at * <;> omega

-- Here t is k times the medium indicator and total is the sum of
-- the upper weights on the marked cofactors.
theorem marked_upper (U i0 t total : Int)
    (nonneg : 0 ≤ i0) (hi : i0 ≤ U)
    (positive : 0 ≤ t) (pointwise : t ≤ total) :
    i0 * t ≤ U * total := by
  have h1 := Int.mul_nonneg (Int.sub_nonneg.mpr hi) positive
  have h2 := Int.mul_nonneg (show (0 : Int) ≤ U by omega) (Int.sub_nonneg.mpr pointwise)
  rw [Int.sub_mul] at h1
  rw [Int.mul_sub] at h2
  omega

#print axioms after_five
#print axioms after_four
#print axioms small_lower
#print axioms combine
#print axioms small_signed
#print axioms majorant
#print axioms marked_upper

end TwinPrimes.TwinUpperBound.FiveMarkSign
