import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Consecutive Prime Gap Liminf Endpoint (`liminf (p_{n+1} - p_n) ≤ B`)

Formalizes the exact `liminf_{n → ∞} (p_{n+1} - p_n) ≤ B` endpoint (Theorem 1.1 of Jihao Liu)
from arbitrarily large prime pairs `(p, q)` with `p < q` and `q - p ≤ B`, together with its
specialization to `B = 156`.

@domain H1Record156
@role consecutive-prime-liminf-endpoint
@status proved
@requires none
@provides nthPrime, primeGap, primeGapLiminf, nthPrime_prime, nthPrime_strictMono, exists_consecutive_prime_gap_le_of_prime_pair, frequently_primeGap_le_of_unbounded_pairs, primeGapLiminf_le_of_frequently, primeGapLiminf_le_of_unbounded_pairs, primeGapLiminf_le_156_of_unbounded_pairs
@combines-with none
-/

namespace TwinPrimes.H1Record156

/-- The `n`-th prime number (0-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

/-- The `n`-th consecutive prime gap `p_{n+1} - p_n`. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  nthPrime (n + 1) - nthPrime n

/-- The lower limit in `EReal` of consecutive prime gaps `p_{n+1} - p_n` as `n → ∞`. -/
noncomputable def primeGapLiminf : EReal :=
  Filter.liminf (fun n : ℕ => (primeGap n : EReal)) Filter.atTop

/-- Every value of `nthPrime` is prime. -/
theorem nthPrime_prime (n : ℕ) : (nthPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

/-- `nthPrime` is strictly monotone. -/
theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Any pair of primes `p < q` with `q - p ≤ B` yields a consecutive prime gap
`primeGap m ≤ B` with `nthPrime m = p`. -/
theorem exists_consecutive_prime_gap_le_of_prime_pair (p q B : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hgap : q - p ≤ B) :
    ∃ m : ℕ, nthPrime m = p ∧ primeGap m ≤ B := by
  refine ⟨Nat.count Nat.Prime p, Nat.nth_count hp, ?_⟩
  have hnext : nthPrime (Nat.count Nat.Prime p + 1) ≤ q := by
    rw [nthPrime, ← Nat.nth_count hq]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.count_strict_mono hp hlt)
  rw [primeGap, show nthPrime (Nat.count Nat.Prime p) = p from Nat.nth_count hp]
  exact (Nat.sub_le_sub_right hnext p).trans hgap

/-- Unboundedly large prime pairs `p < q` with `q - p ≤ B` produce `primeGap m ≤ B`
frequently along `Filter.atTop`. -/
theorem frequently_primeGap_le_of_unbounded_pairs (B : ℕ)
    (h : ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ B) :
    ∃ᶠ m in Filter.atTop, primeGap m ≤ B := by
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨p, q, hMp, hpq, hp, hq, hgap⟩ := h (nthPrime M)
  obtain ⟨m, hm_eq, hm_gap⟩ :=
    exists_consecutive_prime_gap_le_of_prime_pair p q B hp hq hpq hgap
  refine ⟨m, ?_, hm_gap⟩
  exact nthPrime_strictMono.le_iff_le.mp (by rw [hm_eq]; exact hMp)

/-- If `primeGap m ≤ B` holds frequently as `m → ∞`, then `primeGapLiminf ≤ B`. -/
theorem primeGapLiminf_le_of_frequently (B : ℕ)
    (h : ∃ᶠ m in Filter.atTop, primeGap m ≤ B) :
    primeGapLiminf ≤ (B : EReal) := by
  unfold primeGapLiminf
  apply Filter.liminf_le_of_frequently_le'
  refine h.mono fun m hm => ?_
  change ((primeGap m : ℝ) : EReal) ≤ ((B : ℝ) : EReal)
  exact EReal.coe_le_coe (Nat.cast_le.mpr hm)

/-- Unboundedly large prime pairs `p < q` with `q - p ≤ B` imply `primeGapLiminf ≤ B`. -/
theorem primeGapLiminf_le_of_unbounded_pairs (B : ℕ)
    (h : ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ B) :
    primeGapLiminf ≤ (B : EReal) :=
  primeGapLiminf_le_of_frequently B (frequently_primeGap_le_of_unbounded_pairs B h)

/-- Specialization of `primeGapLiminf_le_of_unbounded_pairs` to `B = 156`
(Theorem 1.1 of Jihao Liu). -/
theorem primeGapLiminf_le_156_of_unbounded_pairs
    (h : ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 156) :
    primeGapLiminf ≤ (156 : EReal) :=
  primeGapLiminf_le_of_unbounded_pairs 156 h

#print axioms primeGapLiminf_le_156_of_unbounded_pairs

end TwinPrimes.H1Record156
