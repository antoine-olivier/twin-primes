import TwinPrimes.BoundedGapSieve.ConeSubdivision

/-!
# Certified exponent gate levels and boundary witnesses

Exact depth-31/33 cone subdivision certificates and matching boundary words for
the cleared-denominator vertex form `2(F - f)` at the junction and levels
`0.53615`, `0.537`, and `0.538`.

Scope: discrete integer cone certificates; passage to the closed real convex hull is external.

@domain BoundedGapSieve
@role exponent-gate-cone-certificate
@status proved
@requires ConeSubdivision
@provides I, J, K, Lower, EqualAt, junctionLower, junctionWitness, level53615Lower
@combines-with ConeSubdivision, BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.ExponentGate

open TwinPrimes.BoundedGapSieve.ConeSubdivision

def I (x y u v : Int) : Int := (8 * x - 4 * y) * v - 2 * u * y
def J (x y u v : Int) : Int := (9 * x - 5 * y) * v - 2 * u * y
def K (x y u v : Int) : Int := (15 * x - 8 * y) * v - 2 * u * y

def Lower (x y u v : Int) : Prop := Valid (I x y u v) (J x y u v) (K x y u v)
def EqualAt (x y u v : Int) : Prop := Touch (I x y u v) (J x y u v) (K x y u v)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem junctionLower : Lower 1459062641 2726362181 0 1 := by
  unfold Lower
  apply safeSound (n := 31)
  decide

theorem junctionWitness : EqualAt 5965664147 11147267196 0 1 := by
  unfold EqualAt
  apply testSound (w := [
    true, false, true, true, true, false, true, true, true,
    false, true, false, true, true, false, true, false, true,
    false, true, true, false, true, true, true, false, true,
    false, true, true])
  decide

theorem level53615Lower : Lower 10723 20000 677781445089 107230599010000 := by
  unfold Lower
  apply safeSound (n := 33)
  decide

theorem level53615Witness : EqualAt 10723 20000 203645735339 32218430210000 := by
  unfold EqualAt
  apply testSound (w := [
    true, false, true, true, true, false, false, true, false,
    true, true, true, true, true, false, true, true, false,
    true, false, true, false, true, false, true, true, true,
    true, true, true, false, true])
  decide

theorem level537Lower : Lower 537 1000 24240482689 2066494871000 := by
  unfold Lower
  apply safeSound (n := 33)
  decide

theorem level537Witness : EqualAt 537 1000 14232763691 1213339418400 := by
  unfold EqualAt
  apply testSound (w := [
    true, false, true, false, true, false, true, true, true,
    true, true, true, false, true, true, true, true, true,
    false, true, false, true, true, true, true, true, false,
    true, false, true, true, false])
  decide

theorem level538Lower : Lower 538 1000 207230992661 11461758193750 := by
  unfold Lower
  apply safeSound (n := 33)
  decide

theorem level538Witness : EqualAt 538 1000 41852476829 2314822522750 := by
  unfold EqualAt
  apply testSound (w := [
    true, false, true, false, true, false, true, false, true,
    true, false, false, true, false, true, true, true, true,
    false, true, false, true, true, false, true, true, true,
    false, true, false, true, false])
  decide

#print axioms junctionLower
#print axioms junctionWitness
#print axioms level53615Lower
#print axioms level53615Witness
#print axioms level537Lower
#print axioms level537Witness
#print axioms level538Lower
#print axioms level538Witness

end TwinPrimes.BoundedGapSieve.ExponentGate
