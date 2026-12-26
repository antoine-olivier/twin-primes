import TwinPrimes.H1Record156.SelbergExceptional

/-! # From an unweighted mean over reduced progressions to the signed error

Only a subset of the moduli up to (2N)^(33/40) occurs. No distribution
estimate is asserted. The quantitative transfer and its contrapositive
are unconditional. -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def level (N : ℕ) := ⌊Real.exp (33/40 * Real.log (2*N))⌋₊

/-- Admissible moduli for the sufficient distribution bound. -/
def eligible (N q : ℕ) : Prop :=
  ¬ 2 ∣ q ∧ Squarefree q ∧
  ∃ a b : ℕ, q = a*b ∧ (a:ℝ) < Real.exp (cutoff N) ∧ (b:ℝ) < Real.exp (cutoff N)

def moduli (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (level N)).filter (eligible N)

def meanAP (N : ℕ) := ∑ q ∈ moduli N, maxAP N q

def exceptionalAP (N : ℕ) := ∑ t ∈ exceptional N, maxAP N (size t)

lemma size_sqfree {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) : Squarefree (size t) := by
  induction t using Finset.induction_on with
  | empty => simp [size]
  | @insert p t hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have hs : ∀ s ∈ t, Nat.Prime s := fun s h => ht s (mem_insert_of_mem h)
    have hc : p.Coprime (size t) := Nat.coprime_prod_right_iff.mpr fun s h =>
      (Nat.coprime_primes hp (hs s h)).mpr (fun e => hn (e.symm ▸ h))
    rw [show size (insert p t) = p * size t from prod_insert hn]
    exact Nat.squarefree_mul_iff.mpr ⟨hc,hp.squarefree,ih hs⟩

lemma eligible_size {N : ℕ} {t : Finset ℕ} (ht : t ∈ splitSupport N) : size t ∈ moduli N := by
  classical
  have hp : ∀ p ∈ t, Nat.Prime p := fun p h =>
    primesTo_prime N p (mem_powerset.mp (split_subset ht) h)
  have he : ¬ 2 ∣ size t := by
    intro hd
    have hh := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,(split_size_pos ht).ne'⟩
    rw [size,Nat.primeFactors_prod hp] at hh
    exact (mem_filter.mp (split_sub ht)).2 hh
  have hl := modulus_bound (mem_filter.mp (split_sub ht)).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨split_size_pos ht,Nat.le_floor hl⟩,
    he,size_sqfree hp,?_⟩
  obtain ⟨u,hu,hx,hy⟩ := (mem_filter.mp ht).2
  refine ⟨size (t \ u),size u,(prod_sdiff (f := id) hu).symm,?_,?_⟩
  · rw [size_exp (fun p h => hp p (mem_sdiff.mp h).1)]
    exact Real.exp_lt_exp.mpr hy
  · rw [size_exp (fun p h => hp p (hu h))]
    exact Real.exp_lt_exp.mpr hx

lemma exceptional_sub {N : ℕ} : exceptional N ⊆ splitSupport N :=
  (filter_subset _ _).trans (filter_subset _ _)

lemma exceptional_le (N : ℕ) : exceptionalAP N ≤ meanAP N := by
  have hp (t : Finset ℕ) (ht : t ∈ exceptional N) : ∀ p ∈ t, Nat.Prime p :=
    fun p h => primesTo_prime N p (mem_powerset.mp (split_subset (exceptional_sub ht)) h)
  have hi : Set.InjOn size ↑(exceptional N) := by
    intro d hd e he hh
    exact (Nat.primeFactors_prod (hp d hd)).symm.trans
      ((congrArg Nat.primeFactors hh).trans (Nat.primeFactors_prod (hp e he)))
  have hs : (exceptional N).image size ⊆ moduli N :=
    image_subset_iff.mpr fun _ ht => eligible_size (exceptional_sub ht)
  have h := sum_le_sum_of_subset_of_nonneg (f := maxAP N) hs (fun q _ _ => maxAP_nonneg N q)
  rwa [sum_image hi] at h

theorem residual_bound {N : ℕ} (hn : 1 ≤ N) (he : Endpoints N) :
    |residual N| ≤ constantLoss * M N * scale N^1606 * exceptionalAP N := by
  have hs := zero_lt_one.trans_le (scale_one hn)
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0<N from hn)
  unfold residual exceptionalAP
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  obtain ⟨ht,hu⟩ := mem_filter.mp ht
  have hu' := (not_le.mp hu).le
  have hb := sparse_term hn he ht le_rfl hu'
  have ha := maxAP_nonneg N (size t)
  refine hb.trans ((mul_le_mul_of_nonneg_right (front_bound hn)
    (show 0 ≤ scale N^1536*(maxAP N (size t) / N) by positivity)).trans ?_)
  unfold budget
  apply le_of_eq
  field_simp

/-- Quantitative lower estimate with no remaining sieve coefficients. -/
theorem signed_unweighted {N : ℕ} (hn : 32 ≤ N) (he : Endpoints N) :
    |signedError N| * scale N ≤
      constantLoss * M N * (2*N + scale N^1607 * exceptionalAP N) := by
  have hs := zero_lt_one.trans_le (scale_one (show 1 ≤ N by omega))
  have hb := mul_le_mul_of_nonneg_right (residual_bound (by omega) he) hs.le
  have hh : |signedError N| ≤ |signedError N - residual N| + |residual N| := by
    simpa using abs_add_le (signedError N - residual N) (residual N)
  have hu := mul_le_mul_of_nonneg_right hh hs.le
  rw [add_mul] at hu
  refine hu.trans ((add_le_add (residual_approx hn he) hb).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

theorem signed_small_of_AP
    (ha : ∀ᶠ N in atTop, scale N^1607 * exceptionalAP N ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |signedError N| < ε * budget N := by
  filter_upwards [ha,endpoint_eventually,eventually_ge_atTop 32,margin_eventually,
    scale_top.eventually (eventually_gt_atTop (3*constantLoss/ε))] with N h he hn hm hs
  have hp := (div_lt_iff₀ hε).mp hs
  have he' : |signedError N| * scale N ≤ 3 * constantLoss * budget N := by
    refine (signed_unweighted hn he).trans ?_
    have hb := mul_le_mul_of_nonneg_left h (mul_nonneg constantLoss_pos.le (M_nn N))
    unfold budget
    linarith only [hb]
  apply lt_of_mul_lt_mul_right _ (zero_le_one.trans (scale_one (by omega : 1 ≤ N)))
  refine he'.trans_lt ?_
  linarith only [mul_lt_mul_of_pos_right hp hm.1]

theorem signed_target_of_AP (ha : ∀ᶠ N in atTop, scale N^1607 * meanAP N ≤ N) :
    ∀ᶠ N in atTop, -(3/400)*budget N < signedError N := by
  have hb : ∀ᶠ N in atTop, scale N^1607 * exceptionalAP N ≤ N := by
    filter_upwards [ha,eventually_ge_atTop 1] with N he hn
    exact (mul_le_mul_of_nonneg_left (exceptional_le N)
      (pow_nonneg (zero_le_one.trans (scale_one hn)) _)).trans he
  refine (signed_small_of_AP hb (by norm_num : (0:ℝ) < 3/400)).mono fun N h => ?_
  rw [neg_mul]
  exact (abs_lt.mp h).1

theorem gap_of_AP (ha : ∀ᶠ N in atTop, scale N^1607 * meanAP N ≤ N) :
    primeGapLiminf ≤ (156 : EReal) := gap_of_signedError (signed_target_of_AP ha)

end
#print axioms eligible_size
#print axioms signed_unweighted
#print axioms signed_target_of_AP
#print axioms gap_of_AP
end TwinPrimes.H1Record156.Selberg
