import TwinPrimes.ShortGapFrequency.SieveLocal
import TwinPrimes.ShortGapFrequency.SieveEuler

/-!
# Sieve Euler Mass and Truncation Bound

Relates the full subset mass `full_mass` to `euler P` and proves the divisor-truncation inequality `truncation`.

@domain ShortGapFrequency
@role sieve-euler-mass-truncation
@status proved
@requires SieveLocal, SieveEuler
@provides euler, price, full_mass, log_mass, truncation
@combines-with SievePenalty, SieveLocal, SieveEuler, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def euler (P : NS) := ∏ p ∈ P, (1 + odds p)
def price (p : ℕ) := odds p * Real.log p

lemma full_mass (P : NS) : ∑ S ∈ P.powerset, mass odds S = euler P :=
  (prod_one_add P).symm

lemma log_mass (P : NS) (hp : Primes P) (hh : ∀ p ∈ P, 98 ≤ p) :
    ∑ S ∈ P.powerset, mass odds S * Real.log (size S) ≤
      euler P * ∑ p ∈ P, price p := by
  induction P using Finset.induction_on with
  | empty => simp [size, mass]
  | @insert p P h ih =>
    have pp := hp p (mem_insert_self _ _)
    have hpp : Primes P := fun q hq => hp q (mem_insert_of_mem hq)
    have hh' : ∀ q ∈ P, 98 ≤ q := fun q hq => hh q (mem_insert_of_mem hq)
    have ho := (odds_bounds (hh p (mem_insert_self _ _))).1
    have ep : 0 ≤ euler P := prod_nonneg fun q hq =>
      add_nonneg zero_le_one (odds_bounds (hh' q hq)).1.le
    have lp := Real.log_natCast_nonneg p
    have eq (S : NS) (hs : S ∈ P.powerset) :
        mass odds (insert p S) * Real.log (size (insert p S)) =
        odds p * (mass odds S * Real.log (size S)) + price p * mass odds S := by
      have pn : p ∉ S := fun hn => h (mem_powerset.mp hs hn)
      have sp : 0 < size S := size_pos fun q hq => hpp q (mem_powerset.mp hs hq)
      have hsz : size (insert p S) = p * size S := prod_insert pn
      have hm : mass odds (insert p S) = odds p * mass odds S := prod_insert pn
      rw [hsz,hm,Nat.cast_mul, Real.log_mul (by exact_mod_cast pp.ne_zero) (by positivity)]
      unfold price
      ring
    rw [sum_powerset_insert h, sum_congr rfl eq, sum_add_distrib, ← mul_sum, ← mul_sum,
      full_mass, sum_insert h, show euler (insert p P) = (1 + odds p) * euler P from prod_insert h]
    have hn : 0 ≤ price p := mul_nonneg ho.le lp
    nlinarith only [ih hpp hh', mul_le_mul_of_nonneg_left (ih hpp hh') ho.le,
      mul_nonneg (mul_nonneg ho.le ep) hn]

lemma truncation {P : NS} {Y : ℕ} (hy : 2 ≤ Y) (hp : P ⊆ primesTo Y)
    (hh : ∀ p ∈ P, 98 ≤ p) :
    euler P ≤ 2 * normSum odds P (Y^392) := by
  have pos : 0 < Y := by omega
  have pp : Primes P := fun q h => pt_prime Y q (hp h)
  have ep : 0 ≤ euler P := prod_nonneg fun q hq =>
    add_nonneg zero_le_one (odds_bounds (hh q hq)).1.le
  have hl := Real.log_pos (show (1:ℝ) < Y by exact_mod_cast hy)
  have h1 : ∑ p ∈ P, price p ≤ 196 * Real.log Y := by
    calc
      _ ≤ 98 * ∑ p ∈ P, Real.log p / (p:ℝ) := by
        rw [mul_sum]
        refine sum_le_sum fun p h => ?_
        exact (mul_le_mul_of_nonneg_right (odds_bounds (hh p h)).2.2
          (Real.log_natCast_nonneg p)).trans_eq (by ring)
      _ ≤ _ := by linarith only [log_budget Y pos hp]
  have h2 := (log_mass P pp hh).trans (mul_le_mul_of_nonneg_left h1 ep)
  have h3 : 392 * Real.log Y * euler P ≤
      392 * Real.log Y * normSum odds P (Y^392) +
        ∑ S ∈ P.powerset, mass odds S * Real.log (size S) := by
    rw [← full_mass, normSum, cut, sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun S hs => ?_
    have hm : 0 ≤ mass odds S := prod_nonneg fun q hq =>
      (odds_bounds (hh q (mem_powerset.mp hs hq))).1.le
    split_ifs with he
    · exact le_add_of_nonneg_right (mul_nonneg hm (Real.log_natCast_nonneg _))
    · have lt := Real.log_le_log (show (0:ℝ) < ((Y^392:ℕ):ℝ) by positivity)
        (Nat.cast_le.mpr (le_of_not_ge he))
      rw [Nat.cast_pow, Real.log_pow] at lt
      norm_num only [Nat.cast_ofNat] at lt
      rw [mul_zero, zero_add, mul_comm (mass odds S)]
      exact mul_le_mul_of_nonneg_right lt hm
  apply le_of_mul_le_mul_left _ hl
  linarith only [h2,h3]
end C47.Sieve

#print axioms C47.Sieve.full_mass
#print axioms C47.Sieve.log_mass
#print axioms C47.Sieve.truncation
