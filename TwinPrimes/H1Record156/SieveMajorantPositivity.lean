import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Sieve Majorant Positivity and Two-Prime Extraction (Lemmas 3.7, 3.8, §16 Step 5)

Faithful formalization of Lemmas 3.7, 3.8, and Section 16 Step 5 of Jihao Liu
(`liuxiv:2612.0029v6`):
1. `sieveH`, `sieveH_eq_sub_sq`, `sieveH_le_sq`: pointwise sieve weight identity and
   square bound `2 * ag * az - az^2 = ag^2 - (ag - az)^2 ≤ ag^2` (Lemma 3.7).
2. `quadForm`, `IsPSD`, `majorant_ge_max_zero_H`: positive semidefinite quadratic form
   majorant `max 0 H ≤ quadForm P w` when `P` and `P - K` are PSD and
   `quadForm K w = H` (Lemma 3.8).
3. `exists_two_primes_of_weighted_sum_pos`: positivity extraction (§16 Step 5) showing
   that a strictly positive weighted sum `∑ ω(n) * (r(n) * H(n) - D(n)) > 0` with
   `ω(n) ≥ 0` and `max 0 (H n) ≤ D n` forces `2 ≤ r n` for some `n ∈ S`.
4. `exists_prime_pair_of_two_in_tuple`: two distinct primes in a translate `n + T` of a
   finite set `T` of diameter `≤ B` yield primes `n ≤ p < q` with `q - p ≤ B`.

@domain H1Record156
@role sieve-majorant-positivity
@status proved
@requires none
@provides sieveH, sieveH_eq_sub_sq, sieveH_le_sq, quadForm, IsPSD, majorant_ge_max_zero_H, exists_two_primes_of_weighted_sum_pos, exists_prime_pair_of_two_in_tuple
@combines-with none
-/

namespace TwinPrimes.H1Record156

open scoped BigOperators

/-- Sieve bilinear-minus-square expression `2 * ag * az - az^2` (Lemma 3.7). -/
noncomputable def sieveH (ag az : ℝ) : ℝ :=
  2 * ag * az - az ^ 2

/-- Exact algebraic completion-of-square identity for `sieveH` (Lemma 3.7). -/
theorem sieveH_eq_sub_sq (ag az : ℝ) :
    sieveH ag az = ag ^ 2 - (ag - az) ^ 2 := by
  unfold sieveH
  ring

/-- Pointwise square upper bound `sieveH ag az ≤ ag^2` (Lemma 3.7). -/
theorem sieveH_le_sq (ag az : ℝ) :
    sieveH ag az ≤ ag ^ 2 := by
  rw [sieveH_eq_sub_sq]
  exact sub_le_self _ (sq_nonneg _)

/-- Quadratic form `∑ i, ∑ j, w i * M i j * w j` over a finite index type `ι`. -/
noncomputable def quadForm {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * M i j * w j

/-- Positive semidefiniteness of a real bilinear kernel `M : ι → ι → ℝ`. -/
def IsPSD {ι : Type*} [Fintype ι] (M : ι → ι → ℝ) : Prop :=
  ∀ w : ι → ℝ, 0 ≤ quadForm M w

/-- Quadratic form majorant (Lemma 3.8): if `P` and `P - K` are PSD and
`quadForm K w = H`, then `max 0 H ≤ quadForm P w`. -/
theorem majorant_ge_max_zero_H {ι : Type*} [Fintype ι]
    (P K : ι → ι → ℝ) (w : ι → ℝ) (H : ℝ)
    (hP : IsPSD P)
    (hPK : IsPSD (fun i j => P i j - K i j))
    (hK : quadForm K w = H) :
    max 0 H ≤ quadForm P w := by
  refine max_le (hP w) ?_
  have h := hPK w
  simp only [quadForm, mul_sub, sub_mul, Finset.sum_sub_distrib] at h
  exact hK ▸ sub_nonneg.mp h

/-- Positivity extraction lemma (§16 Step 5): a strictly positive weighted sum
`∑ n ∈ S, ω n * ((r n : ℝ) * H n - D n) > 0` with `0 ≤ ω n` and `max 0 (H n) ≤ D n`
forces `2 ≤ r n` for at least one `n ∈ S`. -/
theorem exists_two_primes_of_weighted_sum_pos {α : Type*}
    (S : Finset α) (ω H D : α → ℝ) (r : α → ℕ)
    (hω : ∀ n ∈ S, 0 ≤ ω n)
    (hD : ∀ n ∈ S, max 0 (H n) ≤ D n)
    (hsum : 0 < ∑ n ∈ S, ω n * ((r n : ℝ) * H n - D n)) :
    ∃ n ∈ S, 2 ≤ r n := by
  contrapose! hsum
  refine Finset.sum_nonpos fun n hn => mul_nonpos_of_nonneg_of_nonpos (hω n hn) ?_
  have hr := hsum n hn
  obtain ⟨h0, hH⟩ := max_le_iff.mp (hD n hn)
  apply sub_nonpos.mpr
  interval_cases r n <;> simp [h0, hH]

/-- Two primes in a translate `n + T` of a bounded-diameter tuple `T` yield a
prime pair `n ≤ p < q` with `q - p ≤ B`. -/
theorem exists_prime_pair_of_two_in_tuple
    (T : Finset ℕ) (B n : ℕ)
    (hdiam : ∀ x ∈ T, ∀ y ∈ T, x - y ≤ B)
    (hcard : 2 ≤ (T.filter (fun h => (n + h).Prime)).card) :
    ∃ p q : ℕ, n ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ B := by
  have h : (↑(T.filter (fun a => (n + a).Prime)) : Set ℕ).Nontrivial :=
    Finset.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨a, ha, b, hb, hab⟩ := h.exists_lt
  obtain ⟨haT, haP⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, hbP⟩ := Finset.mem_filter.mp hb
  exact ⟨n + a, n + b, Nat.le_add_right _ _, Nat.add_lt_add_left hab n, haP, hbP,
    by simpa only [Nat.add_sub_add_left] using hdiam b hbT a haT⟩

#print axioms exists_two_primes_of_weighted_sum_pos

end TwinPrimes.H1Record156
