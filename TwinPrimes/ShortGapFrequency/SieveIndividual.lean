import TwinPrimes.ShortGapFrequency.SieveRange

/-!
# Individual Tuple Upper Sieve Bound

Combines the Selberg square bound and cutoff parameters (`factor`, `bound`) into the individual 49-tuple upper bound `single_bound`.

@domain ShortGapFrequency
@role sieve-individual-upper-bound
@status proved
@requires SieveRange
@provides combine, factor, bound, factor_pos, norm_ge, single_bound
@combines-with UpperSieve47, SieveRange, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

lemma combine {A G X L E V : ℝ} (hG : 1 ≤ G) (hx : 0 < X)
    (hL : 0 < L)
    (hs : A * G^2 ≤ 3*X * G + E)
    (hm : L ≤ V * G)
    (he : E * L ≤ 16 * X) :
    A ≤ (3 * V + 16) * (X / L) := by
  have gp := zero_lt_one.trans_le hG
  rw [← mul_div_assoc, le_div_iff₀ hL]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos gp)
  calc
    _ = (A*G^2)*L := by ring
    _ ≤ (3*X*G+E)*L := mul_le_mul_of_nonneg_right hs hL.le
    _ ≤ 3*X*G*(V*G) + 16*X*G^2 := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (he.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hG)))
    _ = _ := by ring

def factor (δ : ℝ) := (2 / level δ)^49 * small^49 * 2
def bound (δ : ℝ) := (3 * factor δ + 16) * (2^48 * Real.exp (envelope power))

lemma factor_pos {δ : ℝ} (hd : 0 < δ) : 0 < factor δ := by
  have hp := level_pos hd
  have hs := zero_lt_one.trans_le small_ge
  unfold factor
  positivity

lemma norm_ge {P : NS} (hp : ∀ p ∈ P, 98 ≤ p) {D : ℕ} (hD : 1 ≤ D) :
    1 ≤ normSum odds P D := by
  have hh : ∅ ∈ cut P D := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simpa [size] using hD⟩
  have e : mass odds ∅ = 1 := prod_empty
  rw [← e]
  exact single_le_sum (f:=mass odds) (fun S h => prod_nonneg fun p hq =>
    (odds_bounds (hp p (mem_powerset.mp (mem_filter.mp h).1 hq))).1.le) hh

set_option exponentiation.threshold 512 in
theorem single_bound {X δ : ℝ} {Y : ℕ} (hd : 0 < δ) (hy : RangeOK X δ Y)
    {H : NS} (hc : H.card = 49) (h : ℕ) :
    ((survivors X δ h H).card:ℝ) ≤
      ((3 * factor δ + 16) * cost Y H) * (X / Real.log X ^ 49) := by
  let P := usable Y H
  let D := Y ^ 392
  have hp : P ⊆ primesTo Y := filter_subset _ _
  have pr : Primes P := fun p h => pt_prime Y p (hp h)
  have hg : ∀ p ∈ P, 98 ≤ p ∧ good H p := fun p h => (mem_filter.mp h).2
  have hh := hy.minY
  have hD : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hn := norm_ge (fun p h => (hg p h).1) hD
  have hs := rough_square X δ h D hc pr hg
    (fun p h => (Nat.cast_le.mpr (pt_le (hp h))).trans hy.Yδ)
  have hx := hy.large
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hc1 := cost_ge Y H
  have he := level_pos hd
  have hm : Real.log X ^ 49 ≤ factor δ * cost Y H * normSum odds P D := by
    refine (pow_le_pow_left₀ hl.le hy.logY 49).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (log_to_mass hy.minY H) (by positivity :
      0 ≤ (2 / level δ)^49)).trans_eq ?_
    unfold factor P D
    ring
  have hceil : (⌈2*X⌉₊:ℝ) ≤ 3*X := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X)
    linarith
  have ee := hs.trans (add_le_add (mul_le_mul_of_nonneg_right hceil
    (zero_le_one.trans hn)) le_rfl)
  refine (combine hn hx0 (pow_pos hl _) ee hm hy.error).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [hc1]) (by positivity)

end C47.Sieve

#print axioms C47.Sieve.single_bound
