import TwinPrimes.H1Record156.SelbergMass

/-! # Exact prime model and the remaining signed inequality -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def primeLocal (D : Finset ℕ) (p : ℕ) :=
  good D p + jump D p * ((((bad p).card:ℝ)-1) / ((p:ℝ)-1))

def primeAverage (S D : Finset ℕ) : ℝ := ∏ p ∈ S, primeLocal D p

private lemma scalar {x y : ℝ} (hx : 1 < x) (hy : 0 < y) (hu : y < x) :
    let a := y/(x-y)
    let b := 1/(x-1)
    let w := 1/y-1/x
    let l := (y-1)/(x-1)
    (1+b)*(1-1/x) = 1 ∧
    (1+b)*(1/x) = a + (-1-a)*l ∧
    a*(1+b)*(1-(1-w)) = a + (-1-a)*l ∧
    a*(1+b)*(1-w) = a^2+(1-a^2)*l := by
  have hx0 : 0 < x := by linarith
  have hx1 := sub_pos.mpr hx
  have hx2 := sub_pos.mpr hu
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

lemma kernel_eq {P d e : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hd : d ⊆ P) (he : e ⊆ P) :
    mass d * normalizer P * portion P d e = primeAverage (d ∪ e) (d ∩ e) := by
  have hm : mass d = ∏ p ∈ P, if p ∈ d then a p else 1 := by
    rw [← prod_filter, show P.filter (fun p => p ∈ d) = d from by
      ext p; rw [mem_filter]; exact ⟨And.right, fun h => ⟨hd h,h⟩⟩]
    rfl
  have hu : primeAverage (d ∪ e) (d ∩ e) =
      ∏ p ∈ P, if p ∈ d ∪ e then primeLocal (d ∩ e) p else 1 := by
    rw [← prod_filter, show P.filter (fun p => p ∈ d ∪ e) = d ∪ e from by
      ext p; rw [mem_filter]; exact ⟨And.right, fun h => ⟨union_subset hd he h,h⟩⟩]
    rfl
  rw [hm,normalizer,portion,← prod_mul_distrib,← prod_mul_distrib,hu]
  refine prod_congr rfl fun p hp => ?_
  have h := hP p hp
  obtain ⟨h0,h1,h2,h3⟩ := scalar (show (1:ℝ) < p by exact_mod_cast h.one_lt)
    (show (0:ℝ) < (bad p).card by exact_mod_cast (show 0 < (bad p).card from (sizes h).1))
    (by exact_mod_cast (sizes h).2.1)
  by_cases hd' : p ∈ d <;> by_cases he' : p ∈ e <;>
    simp only [mem_union,mem_inter,prob,hd',he',and_true,and_false,
      or_true,or_false,↓reduceIte,one_mul,primeLocal,jump,good,delta,odds,a]
  · exact h3
  · exact h2
  · exact h1
  · exact h0

theorem J_eq (N : ℕ) :
    J N = quad N (fun d e => primeAverage (d ∪ e) (d ∩ e)) := by
  unfold J primeModel quad
  refine sum_congr rfl fun d hd => ?_
  rw [row,← mul_assoc,mul_sum]
  refine sum_congr rfl fun e he => ?_
  change _ = _ * primeAverage (d ∪ e) (d ∩ e)
  rw [← kernel_eq (primesTo_prime N) (mem_powerset.mp hd) (mem_powerset.mp he)]
  unfold coeff
  ring

def primeRowError (N h : ℕ) (S D : Finset ℕ) : ℝ :=
  (∑ n ∈ APWeight.primes N h, block S D n) -
    (APWeight.primes N h).card * primeAverage S D

def signedError (N : ℕ) :=
  ∑ h ∈ h34Set, quad N (fun d e => primeRowError N h (d ∪ e) (d ∩ e))

theorem prime_exact (N : ℕ) :
    (∑ h ∈ h34Set, ∑ n ∈ APWeight.primes N h, weight N n) =
    (∑ h ∈ h34Set, ((APWeight.primes N h).card:ℝ)) * J N + signedError N := by
  rw [sum_mul,signedError,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [square_sum,J_eq]
  have hm (r : ℝ) (k : Finset ℕ → Finset ℕ → ℝ) :
      r * quad N k = quad N (fun d e => r * k d e) := by
    unfold quad
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by ring
  rw [hm,add_comm,← sub_eq_iff_eq_add,quad_sub]
  rfl

theorem model_windows :
    ∃ᶠ N in atTop, 0 < budget N ∧
      (101/100) * budget N ≤ (∑ h ∈ h34Set, ((APWeight.primes N h).card:ℝ)) * J N ∧
      |(∑ n ∈ Ico N (2*N), weight N n) - budget N| ≤ budget N / 400 := by
  refine ((frequently_prime_supply (c := 9999/10000) (by norm_num) (by norm_num)).and_eventually
    (margin_eventually.and mass_eventually)).mono ?_
  rintro N ⟨hp,⟨hb,hm⟩,ho⟩
  refine ⟨hb,hm.trans ?_,ho⟩
  have hj : 0 ≤ J N := by
    by_contra! h
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 2*N by
      have hn : N ≠ 0 := by intro e; simp [e,budget] at hb
      exact_mod_cast (show 1 ≤ 2*N by omega))
    have hh := mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℝ) ≤ 34 * ((9999/10000)*(N:ℝ) / Real.log (2*N)) by positivity) h.le
    linarith
  apply mul_le_mul_of_nonneg_right _ hj
  simpa only [sum_const,nsmul_eq_mul,h34Set_card,Nat.cast_ofNat] using sum_le_sum hp

theorem gap_of_signedError
    (h : ∀ᶠ N in atTop, -(3/400)*budget N < signedError N) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_gain weight
  refine (model_windows.and_eventually h).mono ?_
  rintro N ⟨⟨_,hm,ho⟩,he⟩
  unfold dyadicGain
  rw [windowGain_eq]
  simp only [weight,max_eq_right (sq_nonneg _)]
  change 0 < (∑ h ∈ h34Set, ∑ n ∈ APWeight.primes N h, weight N n) -
    ∑ n ∈ Ico N (2*N), weight N n
  rw [prime_exact]
  linarith only [hm,(abs_le.mp ho).2,he]

end
#print axioms prime_exact
#print axioms model_windows
#print axioms gap_of_signedError
end TwinPrimes.H1Record156.Selberg
