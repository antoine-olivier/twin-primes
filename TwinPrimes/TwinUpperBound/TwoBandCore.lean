import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic

/-!
@domain: TwinUpperBound
@role: theorem
@status: unconditional
@requires: Mathlib.Data.Nat.Factorization.Basic, Mathlib.Data.Real.Basic
@provides: primeIndicator, R, marks, weight, majorant, affine_correction, two_marks, moment_direction
@combines-with: TwoBandExtended, DoubledWeightCredit, UpperSieveContract

# Two-Band Sieve Weight Core

Core pointwise majorant, affine correction identity, two-mark identity,
and moment direction inequality for the two-band sieve weight.
-/

noncomputable section
open scoped Classical

namespace TwinPrimes.TwinUpperBound.TwoBandCore

def primeIndicator (m : ℕ) : ℝ := if m.Prime then 1 else 0

def R (m : ℕ) (z : ℝ) : ℝ :=
  if ∀ q : ℕ, q.Prime → q ∣ m → z ≤ (q : ℝ) then 1 else 0

/-- Distinct prime divisors in the half-open interval [a,b). -/
def marks (m : ℕ) (a b : ℝ) : ℕ :=
  (m.primeFactors.filter fun (q : ℕ) => a ≤ (q : ℝ) ∧ (q : ℝ) < b).card

def weight (α β : ℝ) (k₁ k₂ : ℕ) : ℝ :=
  max 0 (1 - α * k₁ - β * k₂)

theorem majorant (m : ℕ) (z t y α β : ℝ)
    (hzt : z ≤ t) (hty : t ≤ y) (hym : y ≤ (m : ℝ)) :
    primeIndicator m ≤ R m z * weight α β (marks m z t) (marks m t y) := by
  by_cases hp : m.Prime
  · have hr : R m z = 1 := by
      apply ite_eq_left
      intro q hq hqm
      have h := hq.mem_primeFactors hqm hp.ne_zero
      rw [hp.primeFactors, Finset.mem_singleton] at h
      rw [h]
      exact hzt.trans (hty.trans hym)
    have hzero (a b : ℝ) (hb : b ≤ (m : ℝ)) : marks m a b = 0 := by
      simp [marks, hp.primeFactors, Finset.filter_singleton, not_lt.mpr hb]
    rw [hr, hzero z t (hty.trans hym), hzero t y hym]
    simp [primeIndicator, hp, weight]
  · have hr : 0 ≤ R m z := by
      unfold R
      split <;> norm_num
    rw [primeIndicator, ite_eq_right hp]
    exact mul_nonneg hr (le_max_left _ _)

theorem affine_correction (α β : ℝ) (k₁ k₂ : ℕ) :
    weight α β k₁ k₂ =
      1 - α * k₁ - β * k₂ + max 0 (α * k₁ + β * k₂ - 1) := by
  unfold weight
  rcases le_total (α * k₁ + β * k₂) 1 with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

theorem two_marks (k₁ k₂ : ℕ) (h : k₁ + k₂ = 2) (d e : ℝ) :
    weight (1 / 2 + d) (1 / 2 + e) k₁ k₂ = max 0 (-d * k₁ - e * k₂) := by
  have hk : (k₁ : ℝ) + (k₂ : ℝ) = 2 := by exact_mod_cast h
  unfold weight
  congr 1
  linarith

/-- Substituting a strict upper bound for M gives a strict underestimate. -/
theorem moment_direction (A M U E : ℝ) (h : M < U) :
    A - U / 2 + E < A - M / 2 + E := by
  linarith

#print axioms majorant
#print axioms affine_correction
#print axioms two_marks
#print axioms moment_direction

end TwinPrimes.TwinUpperBound.TwoBandCore
