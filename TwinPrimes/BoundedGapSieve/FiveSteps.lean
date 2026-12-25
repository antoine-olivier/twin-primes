import Std

/-!
# Five-step Type II dispersion budget ceiling

Homogeneous integer inequalities for the 5-step Type II (`D_4/D_5`) dispersion
ceiling (`upperMatrix`, `obstruction`, positive-part `loss`, monotonicity `decrease`,
and `frontier` at `P_0 ≤ 0.70077`).

Scope: homogeneous integer inequalities; complex operators, prime supplies, and
analytic dispersion estimates are external.

@domain BoundedGapSieve
@role five-step-dispersion-ceiling
@status proved
@requires none
@provides upperMatrix, obstruction, PositivePart, Budget, loss, decrease, frontier
@combines-with BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.FiveSteps

theorem upperMatrix {C r h Q K : Int}
    (hc : 0 < C) (hr : C ≤ 3 * r ∧ 2 * r ≤ C) (hh : C < h)
    (ht : 4 * h ≤ 5 * C + r) (hq : 2 * Q + 3 * h = 5 * C + r)
    (hk : (K = C ∧ 3 * h ≤ 4 * C) ∨ (4 * K = 3 * h ∧ 4 * C ≤ 3 * h)) :
    let a := Q + 3 * h - 4 * K
    let b := 4 * K - 2 * h - Q
    0 ≤ a ∧ a ≤ Q ∧ 0 ≤ b ∧ b ≤ Q ∧ a + b = h ∧
    0 ≤ 2 * h - 2 * K ∧ 0 ≤ Q - r ∧ 0 ≤ K - b ∧ 0 ≤ 3 * K - 2 * h ∧
    Q - r + a = 5 * C - 4 * K ∧ 5 * C - 4 * K ≤ K ∧ K - b + (3 * K - 2 * h) = Q ∧
    (2 * h - 2 * K) + (3 * K - 2 * h) = K := by
  dsimp only
  omega

theorem obstruction {C r h Q U d : Int}
    (hc : 0 < C ∧ C ≤ U) (hr : 2 * r ≤ C ∧ C ≤ 3 * r)
    (ht : 4 * h ≤ 5 * C + r) (hq : 2 * Q + 3 * h = 5 * C + r)
    (hu : 4 * U < 3 * h) (hd : h - Q ≤ d) :
    2 * U + r < 2 * h ∧ 7 * U < 12 * d ∧ r < d ∧ 3 * U - 2 * h < d ∧
    3 * U - 2 * h < Q ∧ 2 * U - h < Q ∧ 4 * U - 2 * h - d < Q ∧
    3 * U - 2 * h ≤ U - h + Q ∧ r < 2 * (h - U) := by
  omega

def PositivePart (x y : Int) : Prop :=
  (x ≤ 0 ∧ y = 0) ∨ (0 ≤ x ∧ y = x)

def Budget (M s D : Int) : Prop :=
  D ≤ M ∧ 8 * s + 8 * D ≤ M ∧ 10 * s + 8 * D ≤ M

set_option maxHeartbeats 1500000 in
theorem loss {a b c d e f x y z v w s D M : Int}
    (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (ht : a + b + c + d + e + f ≤ D) (hm : Budget M s D)
    (hx : PositivePart (s + c + d + e + f) x)
    (hy : PositivePart (s + b + d + e + f) y)
    (hz : PositivePart (s + b + c + e + f) z)
    (hv : PositivePart (s + b + c + d + f) v)
    (hw : PositivePart (s + b + c + d + e) w) :
    a + 2 * (x + y + z + v + w) ≤ M := by
  unfold Budget at hm
  unfold PositivePart at hx hy hz hv hw
  omega

theorem decrease {M s D l m w : Int}
    (hl : 0 ≤ l) (hc : 0 ≤ m) (hw : 0 ≤ w)
    (hb : Budget M s D) :
    Budget (M + 160 * l + 80 * m + 32 * w) (s + 3 * l + m) (D + w) := by
  unfold Budget at hb ⊢
  omega

set_option maxHeartbeats 1500000 in
theorem frontier {u p d r k : Int}
    (hd : 0 ≤ d)
    (hk : (0 ≤ p ∧ 40 * k = 3 * u) ∨ (p ≤ 0 ∧ 40 * k = 3 * u + 15 * p))
    (hr : (40 * r = u + 5 * p ∧ 100 * u + 3000 * p - 1000 * k + 1387 * d ≤ 1000 * r) ∨
          (1000 * r = 100 * u + 3000 * p - 1000 * k + 1387 * d ∧ u + 5 * p ≤ 40 * r))
    (hA : 157000 * p + 563357 * d < 25 * u)
    (hB : 139875 * p + 553648 * d < 25 * u)
    (hC : 134875 * p + 545624 * d < 25 * u) :
    Budget (1000 * r - 160000 * p - 561744 * d - 1)
      (1000 * r + 1000 * k - 100 * u - 3000 * p - 4012 * d) (3000 * d) := by
  unfold Budget
  omega

#print axioms upperMatrix
#print axioms obstruction
#print axioms loss
#print axioms decrease
#print axioms frontier

end TwinPrimes.BoundedGapSieve.FiveSteps
