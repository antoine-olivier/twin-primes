import TwinPrimes.ShortGapFrequency.UpperSieve47
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Prime-Factor Box Decomposition and Amplitude Support

Bounds the combinatorial prime-factor box `box H n` (`box_card`) and defines
`amplitude`, `gain`, and `SmallSupport` for lower-sieve weights.

@domain ShortGapFrequency
@role lower-sieve-box
@status proved
@requires UpperSieve47
@provides maxPrimes, maxBox, box, Choice, few_primes, box_card
@combines-with LowerMoments, UpperSieve47
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def maxPrimes (δ : ℝ) := ⌈2/δ⌉₊
def maxBox (δ : ℝ) := ((2:ℕ) ^ maxPrimes δ)^48
def box (H : NS) (n : ℕ) := H.pi fun t => (n+t).primeFactors.powerset
abbrev Choice (H : NS) := (t : ℕ) → t ∈ H → NS

lemma few_primes {X δ : ℝ} (hx : 2 ≤ X) (hd : 0 < δ) {m : ℕ}
    (hm : 0 < m) (hm' : (m:ℝ) < 2*X) (hr : Rough X δ m) :
    m.primeFactors.card ≤ maxPrimes δ := by
  have hx1 : 1 < X := by linarith
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx1
  have hm2 : (m:ℝ) ≤ X^2 := by nlinarith
  have hs : ∑ p ∈ m.primeFactors, δ * Real.log X ≤ 2 * Real.log X := by
    calc
      _ ≤ ∑ p ∈ m.primeFactors, Real.log p := by
        refine sum_le_sum fun p h => ?_
        obtain ⟨hp,hdp,_⟩ := Nat.mem_primeFactors.mp h
        have h1 := Real.log_le_log (by positivity) (hr p hp hdp).le
        rwa [Real.log_rpow hx0] at h1
      _ ≤ Real.log m := by
        rw [← Real.log_prod (fun p h => by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero),
          ← Nat.cast_prod]
        have hp : Primes m.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h
        exact Real.log_le_log (by exact_mod_cast size_pos hp)
          (by exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
      _ ≤ _ := by
        have h := Real.log_le_log (by positivity) hm2
        rw [Real.log_pow] at h
        simpa using h
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hs
  have hdiv := (le_div_iff₀ hd).mpr (le_of_mul_le_mul_right hs hl)
  exact_mod_cast (hdiv.trans (Nat.le_ceil _))

lemma box_card {X δ : ℝ} (hx : 2 ≤ X) (hd : 0 < δ) {h n : ℕ} (hn : n ∈ origins X h)
    {H : NS} (hc : H.card = 48) (hr : H ⊆ sites X δ n h) :
    (box H n).card ≤ maxBox δ := by
  obtain ⟨_,hx1,hx2⟩ := mem_filter.mp hn
  rw [box, card_pi]
  calc
    _ ≤ ∏ _t ∈ H, 2^maxPrimes δ := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro t ht
      obtain ⟨htr,htp⟩ := mem_filter.mp (hr ht)
      have th : (t:ℝ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp htr)
      have np : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide)
        (few_primes hx hd (by omega : 0 < n+t) (by push_cast; linarith) htp)
    _ = _ := by rw [prod_const,hc]; rfl

def amplitude (H : NS) (c : ℕ → Choice H → ℝ) (n : ℕ) := ∑ d ∈ box H n, c n d

def projection (H : NS) (c : ℕ → Choice H → ℝ) (n i : ℕ) :=
  ∑ d ∈ (box H n).filter (fun d => ∀ hi : i ∈ H, d i hi = ∅), c n d

def gain (H : NS) (c : ℕ → Choice H → ℝ) (T : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ primeSites n H, (2 * projection H c n i * T n i - (T n i)^2)

def SmallSupport (H : NS) (n : ℕ) (c : Choice H → ℝ) : Prop :=
  ∀ d ∈ box H n, c d ≠ 0 → ∀ i, ∀ hi : i ∈ H, ∀ p ∈ d i hi, p < n + i

lemma at_prime {H : NS} (c : ℕ → Choice H → ℝ) {n i : ℕ} (hi : i ∈ primeSites n H)
    (hs : SmallSupport H n (c n)) : projection H c n i = amplitude H c n := by
  refine sum_subset (filter_subset _ _) ?_
  intro d hd hn
  by_contra he
  apply hn
  refine mem_filter.mpr ⟨hd, fun h => ?_⟩
  apply eq_empty_of_forall_notMem
  intro p hp
  have hp' := mem_powerset.mp (mem_pi.mp hd i h) hp
  have e := (mem_filter.mp hi).2
  rw [Nat.Prime.primeFactors e, mem_singleton] at hp'
  exact (ne_of_lt (hs d hd he i h p hp)) hp'

lemma gain_le {H : NS} (c : ℕ → Choice H → ℝ) (T : ℕ → ℕ → ℝ) (n : ℕ)
    (hs : SmallSupport H n (c n)) :
    gain H c T n ≤ amplitude H c n ^ 2 * ((primeSites n H).card:ℝ) := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun i hi => ?_)
  rw [at_prime c hi hs]
  nlinarith only [sq_nonneg (amplitude H c n - T n i)]
end C47.Sieve

#print axioms C47.Sieve.box_card
#print axioms C47.Sieve.at_prime
#print axioms C47.Sieve.gain_le
