import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Abs

/-!
# Cost of removing all twin pairs in one class

## Statement
The weight change preserves the two prime margins and the total weight.
Removing one unit from every twin pair costs at least four units of
absolute change per pair. Each other category must contain at least as
many starts as the twin category.

## Data and conventions
In the intended partition, J contains twin pairs, G and D contain starts
with only the left or only the right entry prime, and Z contains the rest.
Each sum counts its category separately, so the inequalities also hold
without assuming disjointness.

## Scope
These are necessary conditions. They do not assert that a change exists.

@domain ParityBarriers
@role obstruction
@status verified
@requires Mathlib.Algebra.Order.BigOperators.Group.Finset, Mathlib.Tactic.Linarith, Mathlib.Algebra.BigOperators.Group.Finset.Basic, Mathlib.Algebra.Order.Field.Rat, Mathlib.Algebra.Order.Group.Abs
@provides twin_removal_price
@combines-with TwinPrimes.ParityBarriers.ThreeFamilyWeight, TwinPrimes.Contracts.ParityChenContract, TwinPrimes.Targets.ParityChenTarget
-/

open scoped BigOperators

namespace TwinPrimes.ParityBarriers.TwinRemovalPrice

/-- Lower bounds on absolute change and category sizes in one class. -/
theorem twin_removal_price
    (J G D Z : Finset ℕ) (x : ℕ → ℚ)
    (hx_bounds : ∀ n, -1 ≤ x n ∧ x n ≤ 1)
    (hx_twins : ∀ n ∈ J, x n = -1)
    (hx_left : (∑ n ∈ J, x n) + (∑ n ∈ G, x n) = 0)
    (hx_right : (∑ n ∈ J, x n) + (∑ n ∈ D, x n) = 0)
    (hx_total : (∑ n ∈ J, x n) + (∑ n ∈ G, x n) +
      (∑ n ∈ D, x n) + (∑ n ∈ Z, x n) = 0) :
    4 * (J.card : ℚ) ≤ (∑ n ∈ J, |x n|) + (∑ n ∈ G, |x n|) +
      (∑ n ∈ D, |x n|) + (∑ n ∈ Z, |x n|) ∧
      J.card ≤ G.card ∧ J.card ≤ D.card ∧ J.card ≤ Z.card := by
  have hj : (∑ n ∈ J, x n) = -(J.card : ℚ) := by
    calc
      _ = ∑ _n ∈ J, (-1 : ℚ) := Finset.sum_congr rfl hx_twins
      _ = _ := by simp
  have estimates (S : Finset ℕ) :
      (∑ n ∈ S, x n) ≤ ∑ n ∈ S, |x n| ∧
      -(∑ n ∈ S, x n) ≤ ∑ n ∈ S, |x n| ∧
      (∑ n ∈ S, |x n|) ≤ (S.card : ℚ) := by
    refine ⟨Finset.sum_le_sum (fun n _ => le_abs_self _), ?_, ?_⟩
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun n _ => neg_le_abs _)
    · calc
        _ ≤ ∑ _n ∈ S, (1 : ℚ) := Finset.sum_le_sum (fun n _ => abs_le.mpr (hx_bounds n))
        _ = _ := by simp
  obtain ⟨_, jn, _⟩ := estimates J
  obtain ⟨gp, _, gc⟩ := estimates G
  obtain ⟨dp, _, dc⟩ := estimates D
  obtain ⟨_, zn, zc⟩ := estimates Z
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have h : (J.card : ℚ) ≤ (G.card : ℚ) := by linarith
    exact_mod_cast h
  · have h : (J.card : ℚ) ≤ (D.card : ℚ) := by linarith
    exact_mod_cast h
  · have h : (J.card : ℚ) ≤ (Z.card : ℚ) := by linarith
    exact_mod_cast h

#print axioms twin_removal_price

end TwinPrimes.ParityBarriers.TwinRemovalPrice
