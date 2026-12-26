import TwinPrimes.H1Record156.SelbergPrime

/-! # Collect the signed prime discrepancy by squarefree modulus before estimating it -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def hit (p n : ℕ) : ℝ := if ∃ r ∈ bad p, n ≡ p-r [MOD p] then 1 else 0
def freq (p : ℕ) : ℝ := (((bad p).card:ℝ)-1) / ((p:ℝ)-1)
def beta (S D t : Finset ℕ) :=
  if t ⊆ S then (∏ p ∈ t, jump D p) * ∏ p ∈ S \ t, good D p else 0

def deviation (N h : ℕ) (t : Finset ℕ) :=
  (∑ n ∈ APWeight.primes N h, ∏ p ∈ t, hit p n) -
    (APWeight.primes N h).card * ∏ p ∈ t, freq p

def Delta (N : ℕ) (t : Finset ℕ) := ∑ h ∈ h34Set, deviation N h t
def B (N : ℕ) (t : Finset ℕ) := quad N (fun d e => beta (d ∪ e) (d ∩ e) t)

theorem Delta_empty (N : ℕ) : Delta N ∅ = 0 := by simp [Delta,deviation]

lemma expand {S P : Finset ℕ} (hS : S ⊆ P) (D : Finset ℕ) (u : ℕ → ℝ) :
    (∏ p ∈ S, (jump D p * u p + good D p)) =
      ∑ t ∈ P.powerset, beta S D t * ∏ p ∈ t, u p := by
  rw [prod_add]
  have hs : S.powerset ⊆ P.powerset := powerset_mono.mpr hS
  refine (sum_congr rfl ?_).trans (sum_subset hs ?_)
  · intro t ht
    rw [prod_mul_distrib,beta,ite_eq_left (mem_powerset.mp ht)]
    ring
  · intro t _ ht
    simp [beta,show ¬ t ⊆ S from fun h => ht (mem_powerset.mpr h)]

lemma primeRow_expand {S : Finset ℕ} {N : ℕ} (hS : S ⊆ primesTo N) (D : Finset ℕ) (h : ℕ) :
    primeRowError N h S D =
      ∑ t ∈ (primesTo N).powerset, beta S D t * deviation N h t := by
  have he (n : ℕ) : block S D n =
      ∑ t ∈ (primesTo N).powerset, beta S D t * ∏ p ∈ t, hit p n := by
    rw [← expand hS D (fun p => hit p n)]
    refine prod_congr rfl fun p _ => ?_
    by_cases h : ∃ r ∈ bad p, n ≡ p-r [MOD p]
    · by_cases hm : p ∈ D <;> simp [factor,good,jump,atom,hit,h,hm]
    · simp [factor,good,jump,atom,hit,h]
  have hf : primeAverage S D =
      ∑ t ∈ (primesTo N).powerset, beta S D t * ∏ p ∈ t, freq p := by
    rw [← expand hS D freq]
    exact prod_congr rfl fun p _ => add_comm _ _
  unfold primeRowError
  simp_rw [he]
  rw [sum_comm,hf,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum,deviation]
  ring

theorem signed_eq (N : ℕ) : signedError N =
    ∑ t ∈ (primesTo N).powerset, B N t * Delta N t := by
  have hex (h : ℕ) :
      quad N (fun d e => primeRowError N h (d ∪ e) (d ∩ e)) =
      ∑ t ∈ (primesTo N).powerset, B N t * deviation N h t := by
    unfold B quad
    simp only [sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    rw [primeRow_expand (union_subset (mem_powerset.mp hd) (mem_powerset.mp he)),mul_sum]
    exact sum_congr rfl fun t _ => by ring
  unfold signedError
  simp_rw [hex]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => (mul_sum _ _ _).symm

lemma B_support {N : ℕ} {t : Finset ℕ} (ht : 2*cutoff N < ell t) : B N t = 0 := by
  unfold B quad
  refine sum_eq_zero fun d hd => sum_eq_zero fun e he => ?_
  by_cases hs : t ⊆ d ∪ e
  · have hP := primesTo_prime N
    have hu := union_subset (mem_powerset.mp hd) (mem_powerset.mp he)
    have h1 : ell t ≤ ell (d ∪ e) :=
      sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => log_nn (hP p (hu hp)))
    have h2 : ell (d ∪ e) + ell (d ∩ e) = ell d + ell e := sum_union_inter
    have h3 := ell_nn hP ((inter_subset_left : d ∩ e ⊆ d).trans (mem_powerset.mp hd))
    have hh : cutoff N ≤ ell d ∨ cutoff N ≤ ell e := by
      by_contra! h
      linarith
    rcases hh with h|h <;> simp [coeff,ramp,max_eq_left (sub_nonpos.mpr h)]
  · simp [beta,hs]

def support (N : ℕ) :=
  ((primesTo N).powerset.erase ∅).filter (fun t => ell t ≤ 2*cutoff N)

theorem signed_support (N : ℕ) :
    signedError N = ∑ t ∈ support N, B N t * Delta N t := by
  rw [signed_eq]
  symm
  refine sum_subset (fun t ht => (mem_erase.mp (mem_filter.mp ht).1).2) ?_
  intro t ht hn
  by_cases he : t = ∅
  · simp [he,Delta_empty]
  · have h : 2*cutoff N < ell t :=
      lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_erase.mpr ⟨he,ht⟩,h⟩))
    rw [B_support h,zero_mul]

theorem modulus_bound {N : ℕ} {t : Finset ℕ} (ht : t ∈ support N) :
    (size t:ℝ) ≤ Real.exp (33/40 * Real.log (2*N)) := by
  have hs := mem_powerset.mp (mem_erase.mp (mem_filter.mp ht).1).2
  rw [size_exp (fun p hp => primesTo_prime N p (hs hp)),Real.exp_le_exp]
  have h := (mem_filter.mp ht).2
  unfold cutoff at h
  linarith only [h]

/-- Cauchy only on the adverse part, after summing all shifts and collecting
the coefficients of each squarefree modulus. The scales are free. -/
def adverse (N : ℕ) (t : Finset ℕ) :=
  if B N t * Delta N t < 0 then Delta N t else 0

def variance (N : ℕ) (v : Finset ℕ → ℝ) :=
  (∑ t ∈ support N, B N t ^ 2 / v t) * ∑ t ∈ support N, v t * adverse N t ^ 2

theorem signed_lower (N : ℕ) (v : Finset ℕ → ℝ) (hv : ∀ t ∈ support N, 0 < v t) :
    -Real.sqrt (variance N v) ≤ signedError N := by
  have h : (∑ t ∈ support N, B N t * adverse N t)^2 ≤ variance N v := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun t ht => div_nonneg (sq_nonneg _) (hv t ht).le)
      (fun t ht => mul_nonneg (hv t ht).le (sq_nonneg _)) ?_
    intro t ht
    have h' := hv t ht
    exact le_of_eq (by field_simp)
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at hh
  have hl := (abs_le.mp hh).1
  rw [signed_support]
  refine hl.trans (sum_le_sum fun t _ => ?_)
  unfold adverse
  split
  · exact le_rfl
  · rw [mul_zero]; exact le_of_not_gt (by assumption)

theorem gap_of_variance (v : ℕ → Finset ℕ → ℝ)
    (hv : ∀ N, ∀ t ∈ support N, 0 < v N t)
    (h : ∀ᶠ N in atTop, variance N (v N) < (3/400 * budget N)^2) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply gap_of_signedError
  filter_upwards [h,margin_eventually] with N hN hM
  have hpos : 0 < 3/400 * budget N := mul_pos (by norm_num) hM.1
  have hh := Real.sqrt_lt' hpos |>.mpr hN
  exact lt_of_lt_of_le (by rw [neg_mul]; exact neg_lt_neg hh) (signed_lower N _ (hv N))

end
#print axioms signed_support
#print axioms signed_lower
#print axioms gap_of_variance
end TwinPrimes.H1Record156.Selberg
