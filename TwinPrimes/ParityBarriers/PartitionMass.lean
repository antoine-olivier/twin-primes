import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear partition mass conservation and invisibility

Algebraic perturbation bounds from the `h1-2` campaign: for `perturb a b c d = b*d - a*d - b*c`,
total-variation envelopes `|a| + |b - a| ≤ m` and `|c| + |d - c| ≤ n` keep the perturbed mass
`m*n + perturb a b c d` within `[0, 2*m*n]`, while below-threshold degree sums `u + v < w + z`
force `perturb a b c d = 0`.

Scope: pure algebraic step; no assertion about prime labels or prime densities.

@domain ParityBarriers
@role bilinear-partition-mass-conservation
@status proved
@requires none
@provides perturb, row, admissible, mass, invisible
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.PartitionMass

def perturb (a b c d : ℝ) : ℝ := b * d - a * d - b * c

theorem row (c d : ℝ) : perturb 1 1 c d = -c := by
  unfold perturb
  ring

theorem admissible {x y m : ℝ} (hx : 0 ≤ x) (hxm : 2 * x ≤ m)
    (hy : 0 ≤ y) (hym : y ≤ m) : |-x| + |(-y) - (-x)| ≤ m := by
  rw [abs_neg, abs_of_nonneg hx]
  have h : |(-y) - (-x)| ≤ m - x := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem mass {a b c d m n : ℝ}
    (hu : |a| + |b - a| ≤ m) (hv : |c| + |d - c| ≤ n) :
    0 ≤ m * n + perturb a b c d ∧ m * n + perturb a b c d ≤ 2 * m * n := by
  have hm : 0 ≤ m := le_trans (by positivity) hu
  have hp := mul_le_mul hu hv (by positivity) hm
  have hq : |perturb a b c d| ≤ m * n := by
    calc
      |perturb a b c d| = |(b - a) * (d - c) - a * c| := by
        congr 1
        unfold perturb
        ring
      _ ≤ |(b - a) * (d - c)| + |a * c| := abs_sub _ _
      _ ≤ m * n := by
        rw [abs_mul, abs_mul]
        nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg (d - c)),
          mul_nonneg (abs_nonneg (b - a)) (abs_nonneg c)]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hq
  constructor <;> linarith

theorem invisible {u v w z : ℕ} (h : u + v < w + z)
    (hzw : w ≤ z) (a b c d : ℝ)
    (hu : u < w → a = 0) (hu' : u < z → b = 0)
    (hv : v < w → c = 0) (hv' : v < z → d = 0) :
    perturb a b c d = 0 := by
  unfold perturb
  by_cases hp : u < w
  · rw [hu hp, hu' (by omega)]
    ring
  by_cases hq : v < w
  · rw [hv hq, hv' (by omega)]
    ring
  rw [hu' (by omega), hv' (by omega)]
  ring

#print axioms row
#print axioms admissible
#print axioms mass
#print axioms invisible

end TwinPrimes.ParityBarriers.PartitionMass
