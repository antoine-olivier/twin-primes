import TwinPrimes.H1Record156.WindowCriterion
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Totient

/-!
# Signed progressions on the dyadic window

Each ordinary progression costs at most one unit of rounding. For the prime
sum all non-unit classes vanish when the modulus is smaller than the window
start. The residual is a single signed sum over the remaining classes.

@domain H1Record156
@role progression-window
@status proved
@requires WindowCriterion
-/

namespace TwinPrimes.H1Record156
open Finset Filter
noncomputable section

/-- A finite real linear combination of residue classes (modulus, residue). -/
structure APWeight where
  rows : Finset (ℕ × ℕ)
  coeff : ℕ × ℕ → ℝ
  pos : ∀ i ∈ rows, 0 < i.1

namespace APWeight

def eval (W : APWeight) (n : ℕ) : ℝ :=
  ∑ i ∈ W.rows, if n ≡ i.2 [MOD i.1] then W.coeff i else 0

def density (W : APWeight) : ℝ := ∑ i ∈ W.rows, W.coeff i / i.1
def cost (W : APWeight) : ℝ := ∑ i ∈ W.rows, |W.coeff i|

theorem count_error (N a q : ℕ) (hq : 0 < q) :
    |(↑(#{n ∈ Ico N (2*N) | n ≡ a [MOD q]}) : ℝ) - (N:ℝ) / q| ≤ 1 := by
  let x := ((N:ℚ) - a) / q
  let y := ((↑(2*N) : ℚ) - a) / q
  have he : y - x = (N:ℚ) / q := by
    unfold x y
    push_cast
    ring
  have hxy : x ≤ y := sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (N:ℚ) / q))
  have hc : (↑(#{n ∈ Ico N (2*N) | n ≡ a [MOD q]}) : ℤ) = ⌈y⌉ - ⌈x⌉ :=
    (Nat.Ico_filter_modEq_card _ _ hq a).trans
      (max_eq_left (sub_nonneg.mpr (Int.ceil_mono hxy)))
  have hb : |(↑(#{n ∈ Ico N (2*N) | n ≡ a [MOD q]}) : ℚ) - (N:ℚ) / q| ≤ 1 := by
    have hc' : (↑(#{n ∈ Ico N (2*N) | n ≡ a [MOD q]}) : ℚ) =
        (⌈y⌉ : ℚ) - (⌈x⌉ : ℚ) := by exact_mod_cast hc
    rw [hc', ← he]
    exact abs_le.mpr ⟨by linarith [Int.le_ceil y, Int.ceil_lt_add_one x],
      by linarith [Int.le_ceil x, Int.ceil_lt_add_one y]⟩
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hb

theorem mass_error (W : APWeight) (N : ℕ) :
    |(∑ n ∈ Ico N (2*N), W.eval n) - (N:ℝ) * W.density| ≤ W.cost := by
  unfold eval density cost
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, show (N:ℝ) * (W.coeff i / i.1) =
    (N:ℝ) / i.1 * W.coeff i by ring, ← sub_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (count_error _ _ _ (W.pos i hi))

def primes (N h : ℕ) : Finset ℕ := {n ∈ Ico N (2*N) | (n+h).Prime}

def primeCount (N h : ℕ) (i : ℕ × ℕ) : ℝ :=
  ↑(#{n ∈ primes N h | n ≡ i.2 [MOD i.1]})

theorem primeCount_zero {N h : ℕ} {i : ℕ × ℕ} (hq : 0 < i.1) (hlt : i.1 < N)
    (hbad : ¬ (i.2 + h).Coprime i.1) : primeCount N h i = 0 := by
  have hem : {n ∈ primes N h | n ≡ i.2 [MOD i.1]} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun n hn => ?_
    obtain ⟨hn, ha⟩ := mem_filter.mp hn
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    have hlt' : i.1 < n+h := hlt.trans_le ((mem_Ico.mp hn).1.trans (Nat.le_add_right _ _))
    have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hlt'.not_ge (Nat.le_of_dvd hq hd))
    apply hbad
    rw [Nat.coprime_iff_gcd_eq_one, ← (ha.add_right h).gcd_eq]
    exact hc
  simp [primeCount, hem]

def units (W : APWeight) (h : ℕ) := W.rows.filter (fun i => (i.2 + h).Coprime i.1)

def primeMain (W : APWeight) (N : ℕ) : ℝ :=
  ∑ h ∈ h34Set, ∑ i ∈ W.units h, W.coeff i * ((primes N h).card / (i.1.totient : ℝ))

def primeError (W : APWeight) (N : ℕ) : ℝ :=
  ∑ h ∈ h34Set, ∑ i ∈ W.units h, W.coeff i *
    (primeCount N h i - (primes N h).card / (i.1.totient : ℝ))

theorem prime_identity (W : APWeight) (N : ℕ) (hlt : ∀ i ∈ W.rows, i.1 < N) :
    (∑ n ∈ Ico N (2*N), (h34PrimeCount n : ℝ) * W.eval n) =
      W.primeMain N + W.primeError N := by
  have hc (n : ℕ) : (h34PrimeCount n : ℝ) * W.eval n =
      ∑ h ∈ h34Set, if (n+h).Prime then W.eval n else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  simp_rw [hc]
  rw [sum_comm, primeMain, primeError, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_filter]
  change (∑ n ∈ primes N h, W.eval n) = _
  unfold eval
  rw [sum_comm, ← sum_add_distrib]
  calc
    _ = ∑ i ∈ W.rows, W.coeff i * primeCount N h i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, primeCount, mul_comm]
    _ = ∑ i ∈ W.units h, W.coeff i * primeCount N h i := by
      symm
      refine sum_subset (filter_subset _ _) fun i hi hbad => ?_
      rw [primeCount_zero (W.pos i hi) (hlt i hi)
        (fun hg => hbad (mem_filter.mpr ⟨hi,hg⟩)), mul_zero]
    _ = _ := sum_congr rfl fun i _ => by ring

/-- Only one-sided control of the aggregate prime discrepancy is needed. -/
theorem gain_lower (W D : APWeight) (N : ℕ) (hlt : ∀ i ∈ W.rows, i.1 < N)
    (hD : ∀ n ∈ Ico N (2*N), max 0 (W.eval n) ≤ D.eval n) :
    W.primeMain N + W.primeError N - ((N:ℝ) * D.density + D.cost) ≤
      windowGain (Ico N (2*N)) W.eval := by
  have h := signed_sum_le_gain (Ico N (2*N)) (fun _ => 1) W.eval D.eval
    (fun _ _ => zero_le_one) hD
  simp only [one_mul, sum_sub_distrib, W.prime_identity N hlt] at h
  exact le_trans (sub_le_sub_left (by linarith [(abs_le.mp (D.mass_error N)).2]) _) h

end APWeight

theorem primeGapLiminf_le_156_of_progressions (W D : ℕ → APWeight)
    (hs : ∃ᶠ N in atTop, (∀ i ∈ (W N).rows, i.1 < N) ∧
      (∀ n ∈ Ico N (2*N), max 0 ((W N).eval n) ≤ (D N).eval n) ∧
      (N:ℝ) * (D N).density + (D N).cost < (W N).primeMain N + (W N).primeError N) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_gain (fun N => (W N).eval)
  refine hs.mono fun N h => ?_
  exact (sub_pos.mpr h.2.2).trans_le ((W N).gain_lower (D N) N h.1 h.2.1)

end
#print axioms APWeight.mass_error
#print axioms APWeight.prime_identity
#print axioms APWeight.gain_lower
#print axioms primeGapLiminf_le_156_of_progressions
end TwinPrimes.H1Record156
