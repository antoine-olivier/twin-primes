import Std

/-!
# Horizontal incidence ceiling and decreasing-greedy failure

Scalar inequalities and sharp ceiling `137 * p ≤ 96 * x` (attained at `(137, 96)`) for
four independent factor widths across three differences, together with the rank-two fifth-power
bound (`rankTwo`) and the lower bound `40626 * t` proving failure of decreasing greedy
assignment (`greedy`).

Scope: exact integer inequalities; analytic and geometric inputs are external.

@domain DispersionBounds
@role horizontal-incidence-ceiling
@status proved
@requires none
@provides fifth, rankTwo, fits, ceiling, attained, smooth, charge, greedy
@combines-with none
-/

namespace TwinPrimes.DispersionBounds.IncidenceAndGreedy

def fifth (x : Nat) : Nat := x * x * x * x * x

/-- Elementary scalar factors in the rank-two bound (`p = n + 2`). -/
theorem rankTwo (n : Nat) :
    4 * (n + 1) ≤ (n + 2) * (n + 2) ∧
    fifth (n + 2) ≤ 32 * fifth (n + 1) := by
  constructor
  · simp only [Nat.add_mul, Nat.mul_add]
    omega
  · have h : n + 2 ≤ 2 * (n + 1) := by omega
    calc
      fifth (n + 2) ≤ fifth (2 * (n + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h) h) h
      _ = 32 * fifth (n + 1) := by
        change fifth (2 * (n + 1)) = (2 * 2 * 2 * 2 * 2) * fifth (n + 1)
        unfold fifth
        ac_rfl

/-- Four independent factor widths for three differences. -/
def fits (x p a b c d : Int) : Prop :=
  let l := 3 * p - 2 * x
  let h := 10 * p - 7 * x
  a + b + c + d = 2 * p - x ∧ b ≤ l - h ∧ c ≤ l - 2 * h ∧ d ≤ l - 4 * h ∧
    8 * h ≤ a ∧ a ≤ 2 * l - 8 * h

theorem ceiling (x p a b c d : Int) (h : fits x p a b c d) :
    137 * p ≤ 96 * x := by
  unfold fits at h
  omega

theorem attained : fits 137 96 20 13 12 10 := by
  unfold fits
  decide

theorem smooth (x p delta w l h m : Int)
    (hx : 0 < x) (hd : 0 ≤ delta) (hw : 0 ≤ w)
    (hp : 1000000 * p + 4100000 * delta ≤ 700729 * x)
    (hl : 3 * p - 2 * x - w ≤ l) (hh : 2 * h ≤ 10 * p - 7 * x + 36 * delta - 2 * w)
    (hm : m ≤ 2 * p - x + 8 * delta) : m + 3 * delta < 5 * l - 30 * h := by
  omega

def charge (c y : Int) : Int := if y < c then max y (c - y) else 0

private theorem each (c y : Int) (h : y < c) :
    y ≤ charge c y ∧ c - y ≤ charge c y := by
  unfold charge
  split <;> omega

private theorem nonneg (c y : Int) (h : 0 ≤ y) : 0 ≤ charge c y := by
  unfold charge
  split <;> omega

/-- Failure of decreasing greedy assignment, in units of `1 / 100000`. -/
theorem greedy (t y : Int) (ht : 0 < t) (hy : 0 ≤ y) (hu : y ≤ 9300 * t) :
    40626 * t ≤ y + charge (16232 * t) y + charge (9843 * t) y +
      charge (9773 * t) y + charge (9556 * t) y + charge (9076 * t) y +
      charge (8116 * t) y := by
  have h0 := each (16232 * t) y (by omega)
  have h1 := each (9843 * t) y (by omega)
  have h2 := each (9773 * t) y (by omega)
  have h3 := each (9556 * t) y (by omega)
  by_cases h : y < 8116 * t
  · have h4 := each (9076 * t) y (by omega)
    have h5 := each (8116 * t) y h
    omega
  · have h4 := nonneg (9076 * t) y hy
    have h5 := nonneg (8116 * t) y hy
    by_cases h' : y < 9076 * t
    · have h6 := each (9076 * t) y h'
      omega
    · omega

/-- Numerical examples of the Type II criterion, in units of `1 / 10000000`. -/
def admissible (level lower excess : Int) : Prop :=
  10 * (4 * level - 10000000 - lower) + 41 ≤ 10 * (7000000 + excess)

theorem examples :
    admissible 5501820 5000000 7290 ∧ admissible 5500290 5000000 1200 ∧
    admissible 5380000 4513610 6400 ∧ admissible 5320000 4277310 2700 := by
  unfold admissible
  decide

#print axioms rankTwo
#print axioms ceiling
#print axioms attained
#print axioms smooth
#print axioms greedy
#print axioms examples

end TwinPrimes.DispersionBounds.IncidenceAndGreedy
