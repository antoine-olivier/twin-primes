import TwinPrimes.H1Record156.ProgressionWindow
import TwinPrimes.H1Record156.PrimeSupply

/-!
# A progression criterion with no prime-counting hypothesis

The same interior primes supply a lower bound for all 34 shifted counts.
The signed aggregate discrepancy is kept intact.

@domain H1Record156
@role progression-supply
@status proved
@requires PrimeSupply, ProgressionWindow
-/

namespace TwinPrimes.H1Record156
open Finset Filter Chebyshev
noncomputable section

private theorem theta_le_shifted_count {N h : ℕ} (hN : 157 ≤ N) (hh : h ≤ 156) :
    theta (↑(2*N-1) : ℝ) - theta (↑(N+156) : ℝ) ≤
      ((APWeight.primes N h).card : ℝ) * Real.log (2*N) := by
  let S (x : ℕ) := (Ioc 0 x).filter Nat.Prime
  let T := S (2*N-1) \ S (N+156)
  have he (x : ℕ) : theta x = ∑ p ∈ S x, Real.log p := by
    rw [theta, Nat.floor_natCast]
  have hs : S (N+156) ⊆ S (2*N-1) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  have hm (p : ℕ) (hp : p ∈ T) : N + 156 < p ∧ p < 2*N ∧ p.Prime := by
    obtain ⟨hu,hl⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hu
    obtain ⟨hp0,hb⟩ := mem_Ioc.mp hi
    exact ⟨lt_of_not_ge (fun hle => hl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0,hle⟩,hp⟩)),
      by omega, hp⟩
  have hc : T.card ≤ (APWeight.primes N h).card := by
    refine card_le_card_of_injOn (fun p => p-h) ?_ ?_
    · intro p hp
      obtain ⟨hl,hu,hp'⟩ := hm p hp
      change p-h ∈ APWeight.primes N h
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), by rwa [Nat.sub_add_cancel (by omega : h ≤ p)]⟩
    · intro p hp q hq heq
      have := (hm p hp).1
      have := (hm q hq).1
      change p-h = q-h at heq
      omega
  rw [he, he, ← sum_sdiff_eq_sub hs]
  calc
    _ ≤ ∑ _p ∈ T, Real.log (2*N) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hl,hu,_⟩ := hm p hp
      exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hu.le)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*N by omega)))

/-- Unconditionally and simultaneously for all the shifts. -/
theorem frequently_prime_supply {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ᶠ N : ℕ in atTop, ∀ h ∈ h34Set,
      c * N / Real.log (2*N) ≤ (APWeight.primes N h).card := by
  refine ((frequently_trimmed_theta hc hc1 156).and_eventually (eventually_ge_atTop 157)).mono ?_
  rintro N ⟨ht,hN⟩ h hh
  have hl := Real.log_pos (show (1:ℝ) < 2*N by exact_mod_cast (show 1 < 2*N by omega))
  exact (div_le_iff₀ hl).mpr (ht.le.trans (theta_le_shifted_count hN (h34Set_le_156 h hh)))

def APWeight.primeDensity (W : APWeight) (h : ℕ) : ℝ :=
  ∑ i ∈ W.units h, W.coeff i / (i.1.totient : ℝ)

theorem APWeight.primeMain_eq (W : APWeight) (N : ℕ) :
    W.primeMain N = ∑ h ∈ h34Set, ((APWeight.primes N h).card : ℝ) * W.primeDensity h := by
  refine sum_congr rfl fun h _ => ?_
  rw [APWeight.primeDensity, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- No asymptotic formula for ordinary mass or for the number of primes is required. -/
theorem primeGapLiminf_le_156_of_signed_error (W D : ℕ → APWeight)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hs : ∀ᶠ N in atTop, (∀ i ∈ (W N).rows, i.1 < N) ∧
      (∀ n ∈ Ico N (2*N), max 0 ((W N).eval n) ≤ (D N).eval n) ∧
      (∀ h ∈ h34Set, 0 ≤ (W N).primeDensity h) ∧
      (N:ℝ) * (D N).density + (D N).cost <
        c * N / Real.log (2*N) * (∑ h ∈ h34Set, (W N).primeDensity h) +
          (W N).primeError N) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_progressions W D
  refine ((frequently_prime_supply hc hc1).and_eventually hs).mono ?_
  rintro N ⟨hp,hq,hd,hu,hs'⟩
  refine ⟨hq,hd,hs'.trans_le (add_le_add ?_ le_rfl)⟩
  rw [APWeight.primeMain_eq, mul_sum]
  exact sum_le_sum fun h hh => mul_le_mul_of_nonneg_right (hp h hh) (hu h hh)

end
#print axioms frequently_prime_supply
#print axioms primeGapLiminf_le_156_of_signed_error
end TwinPrimes.H1Record156
