import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Basic

/-!
# One corrected weight preserves three families of counts

## Statement
On a finite set of starts, the initial weight preserves each start count.
A correction has zero sum in each start class and cancels the excess over
unit weight on each of the two prime margins. The same corrected weight
then preserves all three families and vanishes on twin-prime starts.

## Data and conventions
All data are parameters. There are no auxiliary definitions.
`Finset.filter` selects starts by their remainder `n % q` in every family.
The margins additionally require `Nat.Prime n` or `Nat.Prime (n + 2)`.
Only the start must belong to `I`. Each start counts once with unit weight.
Moduli run from 1 through the indicated bound, with residues from 0 to q − 1.

## What this file does not claim
This statement supplies neither the initial weight nor the correction.
It gives no estimate on total variation or admissible growth of the moduli.
The proof is purely additive.

@domain ParityBarriers
@role obstruction
@status verified
@requires Mathlib.Tactic.Linarith, Mathlib.Tactic.Abel, Mathlib.Algebra.BigOperators.Group.Finset.Basic, Mathlib.Algebra.Order.Field.Rat, Mathlib.Data.Nat.Prime.Basic
@provides exists_corrected_weight
@combines-with TwinPrimes.ParityBarriers.TwinRemovalPrice, TwinPrimes.Contracts.ParityChenContract, TwinPrimes.Targets.ParityChenTarget
-/

open scoped BigOperators

namespace TwinPrimes.ParityBarriers.ThreeFamilyWeight

/-- Adding a feasible correction restores both prime margins simultaneously
while preserving the start counts, the bounds and the zeros on twin pairs. -/
theorem exists_corrected_weight
    (I : Finset ℕ) (Q R : ℕ) (u d : ℕ → ℚ)
    (_hu_bounds : ∀ n ∈ I, 0 ≤ u n ∧ u n ≤ 2)
    (hu_twins : ∀ n ∈ I, Nat.Prime n → Nat.Prime (n + 2) → u n = 0)
    (hu_starts : ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℕ, a < q →
      (∑ n ∈ I.filter (fun n => n % q = a), u n) =
        ∑ _n ∈ I.filter (fun n => n % q = a), (1 : ℚ))
    (hd_bounds : ∀ n ∈ I, -u n ≤ d n ∧ d n ≤ 2 - u n)
    (hd_twins : ∀ n ∈ I, Nat.Prime n → Nat.Prime (n + 2) → d n = 0)
    (hd_starts : ∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℕ, a < q →
      (∑ n ∈ I.filter (fun n => n % q = a), d n) = 0)
    (hd_left : ∀ q : ℕ, 1 ≤ q → q ≤ R → ∀ a : ℕ, a < q →
      (∑ n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime n), d n) =
        -(∑ n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime n), (u n - 1)))
    (hd_right : ∀ q : ℕ, 1 ≤ q → q ≤ R → ∀ a : ℕ, a < q →
      (∑ n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime (n + 2)), d n) =
        -(∑ n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime (n + 2)), (u n - 1))) :
    ∃ w : ℕ → ℚ, (∀ n, w n = u n + d n) ∧
      (∀ n ∈ I, 0 ≤ w n ∧ w n ≤ 2) ∧
      (∀ n ∈ I, Nat.Prime n → Nat.Prime (n + 2) → w n = 0) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℕ, a < q →
        (∑ n ∈ I.filter (fun n => n % q = a), w n) =
          ∑ _n ∈ I.filter (fun n => n % q = a), (1 : ℚ)) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ R → ∀ a : ℕ, a < q →
        (∑ n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime n), w n) =
          ∑ _n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime n), (1 : ℚ)) ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ R → ∀ a : ℕ, a < q →
        (∑ n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime (n + 2)), w n) =
          ∑ _n ∈ I.filter (fun n => n % q = a ∧ Nat.Prime (n + 2)), (1 : ℚ)) := by
  refine ⟨fun n => u n + d n, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hl, hh⟩ := hd_bounds n hn
    exact ⟨by linarith, by linarith⟩
  · intro n hn hp hp'
    change u n + d n = 0
    rw [hu_twins n hn hp hp', hd_twins n hn hp hp', add_zero]
  · intro q hq hQ a ha
    rw [Finset.sum_add_distrib, hd_starts q hq hQ a ha, add_zero, hu_starts q hq hQ a ha]
  · intro q hq hR a ha
    rw [Finset.sum_add_distrib, hd_left q hq hR a ha, Finset.sum_sub_distrib]
    abel
  · intro q hq hR a ha
    rw [Finset.sum_add_distrib, hd_right q hq hR a ha, Finset.sum_sub_distrib]
    abel

#print axioms exists_corrected_weight

end TwinPrimes.ParityBarriers.ThreeFamilyWeight
