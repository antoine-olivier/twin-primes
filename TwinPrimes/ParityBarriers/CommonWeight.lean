import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic

/-!
# A common weight obstructs positive linear certificates

Finite implication in §7 of `twin-weight-lift.md`. The existence of a weight
with the required moments is a hypothesis throughout.

@domain ParityBarriers
@role common-weight-obstruction
@status proved
@requires none
@provides ExactOn, combination, exact_combination, obstruction, Row.bound, Row.test, twin_obstruction
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.CommonWeight

noncomputable section

variable {α ι : Type*}

/-- The weighted and ordinary totals agree on one test. -/
def ExactOn (I : Finset α) (w f : α → ℝ) : Prop :=
  (∑ x ∈ I, w x * f x) = ∑ x ∈ I, f x

def combination (J : Finset ι) (c : ι → ℝ) (F : ι → α → ℝ) (x : α) : ℝ :=
  ∑ j ∈ J, c j * F j x

/-- No restriction on the signs or sizes of the coefficients. -/
theorem exact_combination {I : Finset α} {w : α → ℝ}
    {J : Finset ι} {F : ι → α → ℝ} (c : ι → ℝ)
    (h : ∀ j ∈ J, ExactOn I w (F j)) :
    ExactOn I w (combination J c F) := by
  unfold ExactOn combination
  calc
    _ = ∑ x ∈ I, ∑ j ∈ J, c j * (w x * F j x) := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm (w x) (c j) (F j x)
    _ = ∑ j ∈ J, ∑ x ∈ I, c j * (w x * F j x) := Finset.sum_comm
    _ = ∑ j ∈ J, ∑ x ∈ I, c j * F j x := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact congrArg (fun t : ℝ => c j * t) (h j hj)
    _ = _ := Finset.sum_comm

/-- A weight supported off the pairs transfers the sign bound to the ordinary sum. -/
theorem obstruction {I : Finset α} {w : α → ℝ} {pair : α → Prop}
    {J : Finset ι} {F : ι → α → ℝ} (c : ι → ℝ)
    (hw : ∀ x ∈ I, 0 ≤ w x) (hk : ∀ x ∈ I, pair x → w x = 0)
    (h : ∀ j ∈ J, ExactOn I w (F j))
    (hoff : ∀ x ∈ I, ¬ pair x → combination J c F x ≤ 0) :
    (∑ x ∈ I, combination J c F x) ≤ 0 := by
  have he := exact_combination c h
  unfold ExactOn at he
  rw [← he]
  refine Finset.sum_nonpos ?_
  intro x hx
  by_cases hp : pair x
  · rw [hk x hx hp, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (hw x hx) (hoff x hx hp)

/-- All starts, primes at the start, or primes two units later. -/
inductive Row where
  | start
  | left
  | right

def Row.bound (r : Row) (Q R : ℕ) : ℕ :=
  match r with
  | .start => Q
  | .left | .right => R

open scoped Classical in
def Row.test (r : Row) (q u n : ℕ) : ℝ :=
  if n % q = u then
    match r with
    | .start => 1
    | .left => if Nat.Prime n then 1 else 0
    | .right => if Nat.Prime (n + 2) then 1 else 0
  else 0

/-- The three row families use residues of the start, with separate cutoffs.
The moment hypothesis is written as zero discrepancy, as in §7. -/
theorem twin_obstruction {I : Finset ℕ} {w : ℕ → ℝ} {Q R : ℕ}
    (hw : ∀ n ∈ I, 0 ≤ w n)
    (hk : ∀ n ∈ I, Nat.Prime n ∧ Nat.Prime (n + 2) → w n = 0)
    (hm : ∀ (r : Row) (q u : ℕ), 0 < q → q ≤ r.bound Q R → u < q →
      (∑ n ∈ I, (w n - 1) * r.test q u n) = 0)
    (J : Finset ι) (c : ι → ℝ) (r : ι → Row) (q u : ι → ℕ)
    (hv : ∀ j ∈ J, 0 < q j ∧ q j ≤ (r j).bound Q R ∧ u j < q j)
    (hoff : ∀ n ∈ I, ¬ (Nat.Prime n ∧ Nat.Prime (n + 2)) →
      combination J c (fun j => (r j).test (q j) (u j)) n ≤ 0) :
    (∑ n ∈ I, combination J c (fun j => (r j).test (q j) (u j)) n) ≤ 0 := by
  refine obstruction (pair := fun n => Nat.Prime n ∧ Nat.Prime (n + 2)) c hw hk ?_ hoff
  intro j hj
  obtain ⟨hpos, hbound, hu⟩ := hv j hj
  simpa only [ExactOn, sub_mul, one_mul, Finset.sum_sub_distrib, sub_eq_zero]
    using hm (r j) (q j) (u j) hpos hbound hu

#print axioms exact_combination
#print axioms obstruction
#print axioms twin_obstruction

end

end TwinPrimes.ParityBarriers.CommonWeight
