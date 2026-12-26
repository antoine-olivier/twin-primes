import TwinPrimes.H1Record156.Admissible34
import TwinPrimes.H1Record156.SieveMajorantPositivity
import TwinPrimes.H1Record156.ConsecutivePrimeLiminf
import Mathlib.Tactic.Linarith

/-!
# One-sided sieve criterion for the 34 shifts

For a specified weight family, only a positive excess on arbitrarily large
integer windows is required. Clipping is pointwise optimal among majorants
of the signed sieve form. The criterion does not construct successful weights.

@domain H1Record156
@role sieve-window-criterion
@status proved
@requires Admissible34, SieveMajorantPositivity, ConsecutivePrimeLiminf
@provides h34PrimeCount, windowGain, dyadicGain, primeGapLiminf_le_156_of_gain
-/

namespace TwinPrimes.H1Record156

open Finset Filter
noncomputable section

/-- Number of primes in the translate of the admissible tuple. -/
def h34PrimeCount (n : ℕ) : ℕ :=
  (h34Set.filter (fun h => (n + h).Prime)).card

/-- The nonnegative part of one signed weight pays once per translate. -/
def windowGain (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ S, ((h34PrimeCount n : ℝ) - 1) * max 0 (w n)

def dyadicGain (w : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  windowGain (Ico N (2 * N)) (w N)

/-- Replacing the majorant by the positive part and dropping negative
prime contributions can only improve the surplus. -/
theorem signed_sum_le_gain (S : Finset ℕ) (ω H D : ℕ → ℝ)
    (hω : ∀ n ∈ S, 0 ≤ ω n) (hD : ∀ n ∈ S, max 0 (H n) ≤ D n) :
    ∑ n ∈ S, ω n * ((h34PrimeCount n : ℝ) * H n - D n) ≤
      windowGain S (fun n => ω n * H n) := by
  refine sum_le_sum fun n hn => ?_
  have hd : max 0 (ω n * H n) ≤ ω n * D n :=
    max_le (mul_nonneg (hω n hn) ((le_max_left _ _).trans (hD n hn)))
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hD n hn)) (hω n hn))
  have hp := mul_le_mul_of_nonneg_left (le_max_right 0 (ω n * H n))
    (Nat.cast_nonneg (α := ℝ) (h34PrimeCount n))
  linarith only [hd, hp]

/-- The sum is exactly the sum of 34 single-shift prime sums less the mass. -/
theorem windowGain_eq (S : Finset ℕ) (w : ℕ → ℝ) :
    windowGain S w =
      (∑ h ∈ h34Set, ∑ n ∈ S with (n + h).Prime, max 0 (w n)) -
        ∑ n ∈ S, max 0 (w n) := by
  simp only [sum_filter]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, sub_mul, one_mul]
  rfl

theorem pair_of_gain {N : ℕ} {w : ℕ → ℕ → ℝ} (h : 0 < dyadicGain w N) :
    ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 156 := by
  have hex : ∃ n ∈ Ico N (2 * N), 2 ≤ h34PrimeCount n := by
    by_contra! hno
    unfold dyadicGain windowGain at h
    apply h.not_ge
    refine sum_nonpos fun n hn => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ?_) (le_max_left _ _)
    exact_mod_cast Nat.le_of_lt_succ (hno n hn)
  obtain ⟨n, hn, hcard⟩ := hex
  obtain ⟨p, q, hnp, hpq⟩ := exists_prime_pair_of_two_in_tuple h34Set 156 n
    h34Set_pair_gap_le_156 hcard
  exact ⟨p, q, (mem_Ico.mp hn).1.trans hnp, hpq⟩

theorem unbounded_pairs_of_gain (w : ℕ → ℕ → ℝ)
    (h : ∃ᶠ N in atTop, 0 < dyadicGain w N) :
    ∀ M : ℕ, ∃ p q : ℕ, M ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 156 := by
  intro M
  obtain ⟨N, hN, hp⟩ := frequently_atTop.mp h M
  obtain ⟨p, q, hNp, hpq⟩ := pair_of_gain hp
  exact ⟨p, q, hN.trans hNp, hpq⟩

/-- No uniform margin or convergence is needed. The gain may tend to zero. -/
theorem primeGapLiminf_le_156_of_gain (w : ℕ → ℕ → ℝ)
    (h : ∃ᶠ N in atTop, 0 < dyadicGain w N) :
    primeGapLiminf ≤ (156 : EReal) :=
  primeGapLiminf_le_156_of_unbounded_pairs (unbounded_pairs_of_gain w h)

end
#print axioms signed_sum_le_gain
#print axioms windowGain_eq
#print axioms primeGapLiminf_le_156_of_gain
end TwinPrimes.H1Record156
