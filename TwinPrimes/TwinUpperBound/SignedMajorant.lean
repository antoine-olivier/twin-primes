import Std

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Std
@provides: signed_majorant, omitted_group, old_ceiling, new_level, inner_cell, clip, first_estimate, second_estimate, numerator_fits
@combines-with: PascadiPlacement, FiveMarkSign, AffineCellCover

# Upper Sieve Coordinate Bounds (Part IV, Proposition 6)

Small exact checks for Part IV, Proposition 6.
The coordinate arguments are homogeneous integer inequalities. For a
rational point scale all coordinates by `4 * n * g` with `n = 2000` and a
common positive denominator `g`. Lower cell indices `u,v,c,s` and the
auxiliary integers `p,q,b` have already been multiplied by `g`. Thus
`q` represents `2 * n * g` times the proposed level, and the level in the
coordinate units is `2 * q`. The arguments below concern the finite
comparisons only. No analytic limit or quadrature total is assumed
to have been proved in Lean.
-/

namespace TwinPrimes.TwinUpperBound.SignedMajorant

-- Part IV (3), multiplied by two on a rough row.
theorem signed_majorant (k prime : Int)
    (h : prime = 0 ∨ (prime = 1 ∧ k = 0)) :
    2 * prime ≤ 2 - k + max (k - 2) 0 := by
  omega

-- When t1 >= 1/5, omitting t1 cannot improve the singleton.
-- The variables here have one common scale N, representing one.
theorem omitted_group (N t x H : Int)
    (ht : N ≤ 5 * t) (hfit : x + 2 * t ≤ H) (hinc : 2 * H ≤ N + x) :
    2 * H ≤ N + t := by
  omega

-- U,V,C are the first, fifth and fourth exponents. A group
-- containing U and any other old mark has sum at least U+C.
theorem old_ceiling (g u c U C p H : Int)
    (hu : 4 * u ≤ U) (hu' : U ≤ 4 * (u + g)) (hc : 4 * c ≤ C)
    (hp : 2000 * g + u + g ≤ p) (hp' : 4000 * g - 3 * (u + c) ≤ p)
    (cases : 2 * H ≤ 8000 * g + U ∨ 2 * H ≤ 16000 * g - 3 * (U + C)) :
    H ≤ 2 * p := by
  omega

theorem new_level (g u v U V q : Int)
    (hu : 4 * u ≤ U) (hu' : U ≤ 4 * (u + g))
    (hv : 4 * v ≤ V) (hv' : V ≤ 4 * (v + g))
    (ha : q ≤ 2000 * g + u + v) (hb : q ≤ 4000 * g - 3 * (u + v + 2 * g)) :
    4 * q ≤ 8000 * g + U + V ∧ 4 * q ≤ 16000 * g - 3 * (U + V) := by
  omega

-- T2 + T3 represents S and 2D represents the difference T2 - T3.
-- The conjunction records the order, the old third test and all
-- three insertions for the new pair, including the boundary of the
-- last test. It is strict in the interior of a cell.
theorem inner_cell (g u v c s U V C T2 T3 D q : Int)
    (hu : U ≤ 4 * (u + g)) (hv : V ≤ 4 * (v + g)) (hc : C ≤ 4 * (c + g))
    (hs : 4 * s ≤ T2 + T3) (hs' : T2 + T3 ≤ 4 * (s + g))
    (hd : T2 - T3 = 2 * D)
    (l1 : 0 < D)
    (l2 : 2 * u + 2 * g + 4 * (s + g) - (2000 * g + u) < D)
    (l3 : 4 * (u + v + 2 * g) + 6 * (s + g) - 2 * q < D)
    (r1 : D < 1280 * g - 2 * (s + g))
    (r2 : D < 2 * s - 4 * (c + g))
    (r3 : D < q - 2 * (u + v + s + 3 * g))
    (h5 : 2 * (u + v + s + 2 * c + 5 * g) ≤ q) :
    T2 > T3 ∧ T2 < 1280 * g ∧ T3 > C ∧
    U + T2 + 3 * T3 < 2 * (2000 * g + u) ∧
    U + V + 2 * T2 < 2 * q ∧ U + V + T2 + 2 * T3 < 2 * q ∧
    U + V + T2 + T3 + 2 * C ≤ 2 * q := by
  omega

-- The two occurrences of the fifth mark account for two of the
-- six widths beyond the four lower endpoints.
theorem clip (g u v c s U V C S b : Int)
    (hu : U ≤ 4 * (u + g)) (hv : V ≤ 4 * (v + g))
    (hc : C ≤ 4 * (c + g)) (hs : S ≤ 4 * (s + g))
    (hb : 2 * (u + v + c + s + 2 * v + 6 * g) ≤ b) :
    U + V + C + S + 2 * V ≤ 2 * b := by
  omega

-- At scale 10^23 the inputs below are exactly the printed decimals
-- and the directed sums. The two calculations use different debits.
def gross : Nat := 313401889225 * 10 ^ 12 + 325455144846 * 25870556642
def common : Nat := 4447105062412 + 1588135996875 + 2 * 366224437212
def debitA : Nat :=
  (common + 651084292546 + 2 * 8651052598 + 91250516565 +
   2 * 19196572611 + 169946718697) * 500000000
def debitB : Nat :=
  (common + 422249437251 + 2 * 450343827530) * 500000000

theorem first_estimate :
    gross = 4 * 79488440407050064341783 + debitA ∧
    gross < 317954 * 10 ^ 18 + debitA := by decide

theorem second_estimate :
    gross = 4 * 79444070367789439341783 + debitB ∧
    gross < 3177763 * 10 ^ 17 + debitB := by decide

theorem numerator_fits :
    600000000000 * 1280 * 10000 < (2 : Nat) ^ 63 := by decide

#print axioms signed_majorant
#print axioms omitted_group
#print axioms old_ceiling
#print axioms new_level
#print axioms inner_cell
#print axioms clip
#print axioms first_estimate
#print axioms second_estimate
#print axioms numerator_fits

end TwinPrimes.TwinUpperBound.SignedMajorant
