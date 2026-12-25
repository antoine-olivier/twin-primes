import Std

/-!
# Overlap price transition and repair budget (v1.1)

Homogeneous integer inequalities for the overlap-price transition (`k = 2`, price `5`,
scaled by `66`): `ceiling`, `peak`, the 8-branch `transition` into `Fits` or `Repair`
(enforcing `p - d ≤ u - p`, i.e., `b ≤ ℓ`), the ×4-scaled shifted Type II budget
substitution `insertion` (`33/2 W + 217/4 ε`), `exampleBound`, and strict negativity
`threshold_delta1e7` at `(θ, γ₀, δ) = (0.53365, 0.439137, 10⁻⁷)`.

Scope: homogeneous integer/rational algebra; greedy execution, densities, and prime counts are external.

@domain BoundedGapSieve
@role overlap-price-transition
@status proved
@requires none
@provides Bound, ceiling, peak, Fits, Repair, transition, insertion, exampleBound
@combines-with BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.OverlapPrice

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

def Repair (u c d p s cost : Int) : Prop :=
  0 < s ∧ s ≤ c ∧ 0 < p - d ∧ p - d ≤ c ∧ p - d ≤ u - p ∧
  (66 * (p - d) ≤ cost ∨ 330 * s ≤ cost)

theorem transition {u v c d p cost : Int}
    (hu : 3 * p ≤ u + c + d) (hc : c < p) (hd : d < p)
    (hp : 0 < p) (hv : 0 ≤ v) (hv' : v ≤ 2 * u) (hf : Bound u v cost) :
    Fits (u - p) v cost ∨ Fits (u - p) (v - p) cost ∨ Fits (u - p) (v - 2 * p) cost ∨
    Repair u c d p (v - 2 * (u - p)) cost ∨ Repair u c d p (v - p - 2 * (u - p)) cost := by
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
    40 * (w + 3 * eps - a) + 20 * (sig + w + a) + 94 * eps - 20 * b - 10 * z +
       4 * (gap - sig + a) + 6 * (gap - sig + a - moved) + 3 * eps ≤
      66 * w + 217 * eps + 4 * (gap + 4 * sig) := by
  omega

theorem exampleBound {cost : Int} (h : Bound 841986 919960 cost) :
    66 * (5 * 919960 - 5 * 841986) ≤ 6 * cost := by
  unfold Bound at h
  omega

/-- Theorem 1.4 criterion at `(θ, γ₀, δ) = (0.53365, 0.439137, 10⁻⁷)`, `W = 2δ`
    (scaled by `10¹⁰`, `Bound` scaled by `66`). -/
theorem threshold_delta1e7 :
    ∃ cost : Int,
      Bound 945132006 1217260000 cost ∧
      66 * (20 * 5336500000 - 5 * 4391370000 - 85000000000 + 35120) + cost < 0 := by
  refine ⟨55 * (1217260000 - 945132006), ?_, ?_⟩
  · unfold Bound
    omega
  · omega

#print axioms ceiling
#print axioms peak
#print axioms transition
#print axioms insertion
#print axioms exampleBound
#print axioms threshold_delta1e7

end TwinPrimes.BoundedGapSieve.OverlapPrice
