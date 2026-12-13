import Std

/-!
# Overlap price transition and repair budget

Homogeneous integer inequalities for the overlap-price transition (`k = 2`, price `5`,
scaled by `66`): `ceiling`, `peak`, the 8-branch `transition` into `Fits` or `Repair`,
and the budget substitution `insertion`.

Scope: homogeneous integer/rational algebra; densities and prime counts are external.
-/

namespace TwinPrimes.Sieve.OverlapPrice

def Bound (u v cost : Int) : Prop :=
  (v ≤ u ∧ (30 * v ≤ cost ∨ 66 * (u - v) ≤ cost)) ∨
  (u ≤ v ∧ (55 * (v - u) ≤ cost ∨ 33 * (2 * u - v) ≤ cost))

theorem ceiling {u v cost : Int} (h : 165 * u ≤ 8 * cost) :
    Bound u v cost := by
  unfold Bound
  omega

theorem peak {cost : Int} (h : Bound 16 11 cost) : 330 ≤ cost := by
  unfold Bound at h
  omega

def Fits (u v cost : Int) : Prop :=
  0 ≤ v ∧ v ≤ 2 * u ∧ Bound u v cost

def Repair (c d p s cost : Int) : Prop :=
  0 < s ∧ s ≤ c ∧ 0 < p - d ∧ p - d ≤ c ∧
  (66 * (p - d) ≤ cost ∨ 330 * s ≤ cost)

theorem transition {u v c d p cost : Int}
    (hu : 3 * p ≤ u + c + d) (hc : c < p) (hd : d < p)
    (hp : 0 < p) (hv : 0 ≤ v) (hv' : v ≤ 2 * u) (hf : Bound u v cost) :
    Fits (u - p) v cost ∨ Fits (u - p) (v - p) cost ∨ Fits (u - p) (v - 2 * p) cost ∨
    Repair c d p (v - 2 * (u - p)) cost ∨ Repair c d p (v - p - 2 * (u - p)) cost := by
  unfold Bound at hf
  by_cases side : v ≤ u
  · by_cases lo : v ≤ u - p
    · left
      unfold Fits Bound
      omega
    by_cases hi : u - v ≤ u - p
    · right
      left
      unfold Fits Bound
      omega
    by_cases room : v ≤ 2 * (u - p)
    · left
      unfold Fits Bound
      omega
    right
    right
    right
    left
    unfold Repair
    omega
  · by_cases lo : v - u ≤ u - p
    · right
      left
      unfold Fits Bound
      omega
    by_cases hi : 2 * u - v ≤ u - p
    · right
      right
      left
      unfold Fits Bound
      omega
    by_cases room : 2 * u - v ≤ 2 * (u - p)
    · right
      right
      left
      unfold Fits Bound
      omega
    right
    right
    right
    right
    unfold Repair
    omega

theorem insertion {w a b z eps sig gap moved : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (hm : gap - sig - moved ≤ w + b) :
    20 * (w + 3 * eps - a) + 10 * (sig + w + a) + 47 * eps - 10 * b - 5 * z +
       2 * (gap - sig + a) + 3 * (gap - sig + a - moved) ≤
      33 * w + 107 * eps + 2 * (gap + 4 * sig) := by
  omega

theorem exampleBound {cost : Int} (h : Bound 841986 919960 cost) :
    66 * (5 * 919960 - 5 * 841986) ≤ 6 * cost := by
  unfold Bound at h
  omega

#print axioms ceiling
#print axioms peak
#print axioms transition
#print axioms insertion
#print axioms exampleBound

end TwinPrimes.Sieve.OverlapPrice
