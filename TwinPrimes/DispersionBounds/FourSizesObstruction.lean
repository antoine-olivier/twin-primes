import Std

/-!
# Four-size factor assignment obstruction

Kernel-checked exhaustive finite obstruction (`4^4 = 256` assignments across tags
`0, 1, 2, 3` for `r, T, Z, P`) at levels `5924362` and `5924444` (scaled by `1 / unitSize`),
plus the affine `criticalSlack` inequality.

Scope: finite integer endpoint checks (each gap is affine in the perturbation); real
interpolation and analytic dispersion bounds are external.

@domain DispersionBounds
@role four-size-assignment-obstruction
@status proved
@requires none
@provides unitSize, y, s, big, cap, l, b, a
@combines-with none
-/

namespace TwinPrimes.DispersionBounds.FourSizesObstruction

def unitSize : Int := 6 * 47 * 7 * 21330000 * 1000
def y : Int := unitSize / 7
def s (num : Int) : Int := num * (unitSize / 21330000)
def big (num : Int) : Int := 1133 * s num / 1000
def cap (num : Int) : Int := (28 * unitSize - 20 * y - 4 * big num) / 47
def l (num : Int) : Int := 4 * cap num + y - 2 * unitSize
def b (num : Int) : Int := 2 * (big num - l num) / 3
def a (num : Int) : Int := cap num - 2 * l num - b num
def eps : Int := unitSize / 100000

def budgets (k : Int) : Bool :=
  decide (7 * y = unitSize ∧ 100000 * eps = unitSize ∧
          21330000 * s k = k * unitSize ∧ 1000 * big k = 1133 * s k ∧
          47 * cap k = 28 * unitSize - 20 * y - 4 * big k ∧
          2 * a k = 7 * cap k + 4 * y - 4 * unitSize ∧
          0 < eps ∧ 0 < a k ∧ a k + 11 * eps < b k - eps ∧ b k < l k ∧
          3 * l k < 2 * s k ∧ 2 * l k + 3 * (a k + 11 * eps) < 2 * s k ∧
          s k < big k ∧ 2 * l k + 3 * b k = 2 * big k)

def part (k d : Int) (i j m n tag : Nat) : Int :=
  (if i = tag then l k else 0) +
  (if j = tag then l k else 0) +
  (if m = tag then a k + 11 * d else 0) +
  (if n = tag then b k - d else 0)

def test (k : Int) (i j m n : Nat) : Bool :=
  let check := fun (f : Int → Int → Int → Int → Int) =>
    let g := fun d : Int =>
      f (cap k + 10 * d) (part k d i j m n 0)
          (part k d i j m n 1) (part k d i j m n 2)
    decide (g 0 ≤ 0 ∧ g eps < 0)
  let common := check fun x r t _ => r - t - 4 * x - y + 2 * unitSize
  let short := check fun x r t _ => 2 * unitSize - 3 * x - 2 * y - r + t
  let tooLong := decide (part k 0 i j m n 1 > y ∧ part k eps i j m n 1 > y)
  let radius := check fun x r _ _ => 2 * unitSize - 3 * x - y - r
  let sumGap := check fun x r t z => 4 * unitSize - 6 * x - 4 * y - r + t - z
  let old := check fun x r t z => 8 * unitSize - 13 * x - 8 * y - 2 * r + 3 * t + z
  let col := check fun x r t z => 8 * unitSize - 14 * x - 6 * y - r + 2 * t + 2 * z
  let periods := check fun x r t _ => 8 * unitSize - 12 * x - 8 * y - 3 * r + 2 * t
  common || (short && (tooLong || radius || sumGap || (old && (col || periods))))

def allCases (k : Int) : Bool :=
  let tags : List Nat := [0, 1, 2, 3]
  tags.all (fun i => tags.all (fun j => tags.all (fun m => tags.all (test k i j m))))

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem prefixChecks : budgets 5924362 = true ∧ budgets 5924444 = true := by
  decide +kernel

theorem obstructionFirst : allCases 5924362 = true := by
  decide +kernel

theorem obstructionSecond : allCases 5924444 = true := by
  decide +kernel

theorem criticalSlack (w u v t x h e : Int)
    (firstBound : x ≤ 4 * w + v - 2 * u + e)
    (small : 3 * t ≥ 3 * w - 4 * x - 2 * h)
    (capBound : 47 * w + 11 * e ≤ 28 * u - 20 * v - 4 * h) :
    w - 2 * t + e ≤ 4 * u - 6 * w - 4 * v := by
  omega

#print axioms prefixChecks
#print axioms obstructionFirst
#print axioms obstructionSecond
#print axioms criticalSlack

end TwinPrimes.DispersionBounds.FourSizesObstruction
