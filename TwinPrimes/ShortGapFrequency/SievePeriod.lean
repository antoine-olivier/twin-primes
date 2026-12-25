import TwinPrimes.ShortGapFrequency.AnalyticBridge47
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq

/-!
# Periodic Multiplicative Sieve Averages

Proves squarefree divisor injectivity (`size_inj`), cutoff cardinality (`cut_le`), and periodic mean bounds (`product_mean`, `period_upper`).

@domain ShortGapFrequency
@role sieve-periodic-product-mean
@status proved
@requires AnalyticBridge47
@provides size, Primes, cut, size_pos, size_inj, cut_le, Period, sum_blocks
@combines-with SieveEuler, SieveSquare, AnalyticBridge47, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev NS := Finset ℕ
def size (S : NS) := ∏ p ∈ S, p
def Primes (S : NS) := ∀ p ∈ S, Nat.Prime p
def cut (P : NS) (D : ℕ) := P.powerset.filter fun S => size S ≤ D

theorem size_pos {S : NS} (hp : Primes S) : 0 < size S :=
  prod_pos fun p h => (hp p h).pos

theorem size_inj {S T : NS} (hs : Primes S) (ht : Primes T) (h : size S = size T) : S = T := by
  simpa only [size, Nat.primeFactors_prod hs, Nat.primeFactors_prod ht] using
    congrArg Nat.primeFactors h

theorem cut_le {P : NS} (hp : Primes P) (D : ℕ) : (cut P D).card ≤ D+1 := by
  rw [← card_range (D+1)]
  apply card_le_card_of_injOn size
  · intro S h
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2)
  · intro S hs T ht h
    exact size_inj (fun p e => hp p (mem_powerset.mp (mem_filter.mp hs).1 e))
      (fun p e => hp p (mem_powerset.mp (mem_filter.mp ht).1 e)) h

def Period (Q : ℕ) (f : ℕ → ℝ) : Prop := ∀ i j : ℕ, i ≡ j [MOD Q] → f i = f j

lemma sum_blocks (f : ℕ → ℝ) (Q m : ℕ) :
    ∑ i ∈ range (Q*m), f i = ∑ j ∈ range m, ∑ i ∈ range Q, f (Q*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma permute (f : ℕ → ℝ) {p Q : ℕ} (a : ℕ) (hp : 0 < p)
    (hc : p.Coprime Q) (hf : Period p f) :
    ∑ j ∈ range p, f (Q*j+a) = ∑ j ∈ range p, f j := by
  let v (i : ℕ) := (Q*i+a)%p
  have inv : Set.InjOn v ↑(range p) := by
    intro i hi j hj h
    have e : Q*i+a ≡ Q*j+a [MOD p] := h
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl a) e)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have he : (range p).image v = range p := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)))
    (card_image_of_injOn inv).ge
  calc
    _ = ∑ j ∈ range p, f (v j) := by
      exact sum_congr rfl fun j _ => hf _ _ (by unfold v Nat.ModEq; rw [Nat.mod_mod])
    _ = ∑ j ∈ (range p).image v, f j := (sum_image inv).symm
    _ = _ := by rw [he]

lemma periodic_prod (S : NS) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ S, Period p (f p)) :
    Period (size S) (fun n => ∏ p ∈ S, f p n) := by
  intro i j h
  exact prod_congr rfl fun p hp => hf p hp i j (h.of_dvd (dvd_prod_of_mem _ hp))

lemma product_mean (S : NS) (f : ℕ → ℕ → ℝ)
    (hs : Primes S) (hf : ∀ p ∈ S, Period p (f p)) :
    ∑ n ∈ range (size S), ∏ p ∈ S, f p n = ∏ p ∈ S, ∑ i ∈ range p, f p i := by
  induction S using Finset.induction_on with
  | empty => simp [size]
  | @insert p S hn ih =>
    have pp := hs p (mem_insert_self _ _)
    have sp : Primes S := fun q h => hs q (mem_insert_of_mem h)
    have fp := hf p (mem_insert_self _ _)
    have sf : ∀ q ∈ S, Period q (f q) := fun q h => hf q (mem_insert_of_mem h)
    have cop : p.Coprime (size S) := by
      apply pp.coprime_iff_not_dvd.mpr
      intro hd
      have hh := Nat.mem_primeFactors.mpr ⟨pp, hd, (size_pos sp).ne'⟩
      rw [size, Nat.primeFactors_prod sp] at hh
      exact hn hh
    have sz : size (insert p S) = size S * p := by rw [size, prod_insert hn, mul_comm]; rfl
    rw [sz, sum_blocks, sum_comm, prod_insert hn, ← ih sp sf, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← permute (f p) i pp.pos cop fp, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_insert hn]
    exact congrArg (f p (size S*j+i) * ·) (periodic_prod S f sf (size S*j+i) i
      (by unfold Nat.ModEq; simp [Nat.add_mod]))

lemma period_upper {Q : ℕ} {f : ℕ → ℝ} {a : ℝ} (N : ℕ) (hq : 0 < Q)
    (hf : Period Q f) (hb : ∀ i, f i ≤ 1) (ha : 0 ≤ a)
    (hm : ∑ i ∈ range Q, f i = (Q:ℝ)*a) :
    ∑ i ∈ range N, f i ≤ (N:ℝ)*a + Q := by
  have aux (m : ℕ) : ∑ i ∈ range (Q*m), f i = ((Q*m:ℕ):ℝ)*a := by
    rw [sum_blocks]
    have he (j : ℕ) : ∑ i ∈ range Q, f (Q*j+i) = (Q:ℝ)*a := by
      rw [← hm]
      exact sum_congr rfl fun i _ => hf _ _ (by unfold Nat.ModEq; simp [Nat.add_mod])
    simp_rw [he, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
    ring
  conv_lhs => rw [← Nat.div_add_mod N Q, sum_range_add, aux]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le N Q) ha
  · exact (sum_le_sum (fun i (_ : i ∈ range (N%Q)) => hb (Q*(N/Q)+i))).trans
      (by simpa using (show ((N%Q:ℕ):ℝ) ≤ Q by exact_mod_cast (Nat.mod_lt N hq).le))

end C47.Sieve

#print axioms C47.Sieve.size_pos
#print axioms C47.Sieve.size_inj
#print axioms C47.Sieve.cut_le
