import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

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
  linarith [sq_nonneg (ag - az)]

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
  have hdiff : quadForm (fun i j => P i j - K i j) w = quadForm P w - quadForm K w := by
    unfold quadForm
    have hinner : ∀ i : ι,
        (∑ j : ι, w i * (P i j - K i j) * w j) =
          (∑ j : ι, w i * P i j * w j) - ∑ j : ι, w i * K i j * w j := by
      intro i
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_sub_distrib]
  have h1 : 0 ≤ quadForm P w := hP w
  have h2 : 0 ≤ quadForm (fun i j => P i j - K i j) w := hPK w
  rw [hdiff, hK] at h2
  exact max_le h1 (by linarith)

/-- Positivity extraction lemma (§16 Step 5): a strictly positive weighted sum
`∑ n ∈ S, ω n * ((r n : ℝ) * H n - D n) > 0` with `0 ≤ ω n` and `max 0 (H n) ≤ D n`
forces `2 ≤ r n` for at least one `n ∈ S`. -/
theorem exists_two_primes_of_weighted_sum_pos {α : Type*}
    (S : Finset α) (ω H D : α → ℝ) (r : α → ℕ)
    (hω : ∀ n ∈ S, 0 ≤ ω n)
    (hD : ∀ n ∈ S, max 0 (H n) ≤ D n)
    (hsum : 0 < ∑ n ∈ S, ω n * ((r n : ℝ) * H n - D n)) :
    ∃ n ∈ S, 2 ≤ r n := by
  by_contra hno
  have hnonpos : ∑ n ∈ S, ω n * ((r n : ℝ) * H n - D n) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    have hlt2 : r n < 2 := Nat.lt_of_not_le (fun hge => hno ⟨n, hn, hge⟩)
    have hDn : 0 ≤ D n ∧ H n ≤ D n := max_le_iff.mp (hD n hn)
    have hterm : (r n : ℝ) * H n - D n ≤ 0 := by
      have hr : r n = 0 ∨ r n = 1 := by omega
      rcases hr with hr0 | hr1
      · rw [hr0]
        simp only [Nat.cast_zero, zero_mul, zero_sub]
        linarith [hDn.1]
      · rw [hr1]
        simp only [Nat.cast_one, one_mul]
        linarith [hDn.2]
    exact mul_nonpos_of_nonneg_of_nonpos (hω n hn) hterm
  linarith

/-- Two primes in a translate `n + T` of a bounded-diameter tuple `T` yield a
prime pair `n ≤ p < q` with `q - p ≤ B`. -/
theorem exists_prime_pair_of_two_in_tuple
    (T : Finset ℕ) (B n : ℕ)
    (hdiam : ∀ x ∈ T, ∀ y ∈ T, x - y ≤ B)
    (hcard : 2 ≤ (T.filter (fun h => (n + h).Prime)).card) :
    ∃ p q : ℕ, n ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ B := by
  have h1lt : 1 < (T.filter (fun h => (n + h).Prime)).card := by omega
  obtain ⟨h1, hh1, h2, hh2, hne⟩ := Finset.one_lt_card.mp h1lt
  have hh1' := Finset.mem_filter.mp hh1
  have hh2' := Finset.mem_filter.mp hh2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨n + h1, n + h2, Nat.le_add_right n h1, Nat.add_lt_add_left hlt n,
      hh1'.2, hh2'.2, ?_⟩
    have hsub : (n + h2) - (n + h1) = h2 - h1 := by omega
    rw [hsub]
    exact hdiam h2 hh2'.1 h1 hh1'.1
  · refine ⟨n + h2, n + h1, Nat.le_add_right n h2, Nat.add_lt_add_left hlt n,
      hh2'.2, hh1'.2, ?_⟩
    have hsub : (n + h1) - (n + h2) = h1 - h2 := by omega
    rw [hsub]
    exact hdiam h1 hh1'.1 h2 hh2'.1

#print axioms exists_two_primes_of_weighted_sum_pos

end TwinPrimes.H1Record156
