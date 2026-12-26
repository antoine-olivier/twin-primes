import TwinPrimes.H1Record156.SelbergSigned

/-! # The remaining congruence counts, with every non-unit residue removed -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def residues (p h : ℕ) := (bad p).erase (h%p)
def matchesAt (p h n : ℕ) := ∃ r ∈ residues p h, n ≡ p-r [MOD p]

def shiftedCount (N h : ℕ) (t : Finset ℕ) : ℝ := by
  classical
  exact ↑((APWeight.primes N h).filter (fun n => ∀ p ∈ t, matchesAt p h n)).card

def classError (N : ℕ) (t : Finset ℕ) :=
  ∑ h ∈ h34Set, (shiftedCount N h t -
    (APWeight.primes N h).card * ∏ p ∈ t, ((residues p h).card:ℝ) / (p.totient:ℝ))

theorem small_modulus {N : ℕ} (hN : 32 ≤ N) {t : Finset ℕ} (ht : t ∈ support N) :
    size t < N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have he : (2:ℝ)^5 ≤ N := by norm_num; exact_mod_cast hN
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^5) he
  rw [Real.log_pow] at hh
  norm_num at hh
  have hu : Real.exp (33/40 * Real.log (2*N)) < N := by
    conv_rhs => rw [← Real.exp_log hn]
    rw [Real.exp_lt_exp,Real.log_mul (by norm_num) hn.ne']
    linarith only [hh, Real.log_pos (by norm_num : (1:ℝ)<2)]
  exact_mod_cast (modulus_bound ht).trans_lt hu

lemma support_prime {N p : ℕ} {t : Finset ℕ} (ht : t ∈ support N) (hp : p ∈ t) :
    p.Prime := primesTo_prime N p (mem_powerset.mp (mem_erase.mp (mem_filter.mp ht).1).2 hp)

lemma matches_iff {p N h n : ℕ} (hp : p.Prime) (hl : p < N) (hn : n ∈ APWeight.primes N h) :
    (∃ r ∈ bad p, n ≡ p-r [MOD p]) ↔ matchesAt p h n := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hn
  constructor
  · rintro ⟨r,hr,he⟩
    refine ⟨r,mem_erase.mpr ⟨?_,hr⟩,he⟩
    rintro rfl
    have hh := he.add (Nat.mod_modEq h p).symm
    rw [Nat.sub_add_cancel (Nat.mod_lt h hp.pos).le] at hh
    have hd := (hh.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
    have hlt : p < n+h := hl.trans_le ((mem_Ico.mp hi).1.trans (Nat.le_add_right _ _))
    exact (hpr.eq_one_or_self_of_dvd p hd).elim (fun e => hp.ne_one e) (fun e => hlt.ne e)
  · rintro ⟨r,hr,he⟩
    exact ⟨r,(mem_erase.mp hr).2,he⟩

lemma freq_eq {p h : ℕ} (hp : p.Prime) (hh : h ∈ h34Set) :
    freq p = ((residues p h).card:ℝ) / (p.totient:ℝ) := by
  have hm : h%p ∈ bad p := mem_image.mpr ⟨h,hh,rfl⟩
  rw [freq,residues,card_erase_of_mem hm,Nat.totient_prime hp,
    Nat.cast_sub (sizes hp).1,Nat.cast_sub hp.one_lt.le,Nat.cast_one]

lemma Delta_classes {N : ℕ} (hN : 32 ≤ N) {t : Finset ℕ} (ht : t ∈ support N) :
    Delta N t = classError N t := by
  classical
  unfold Delta classError
  refine sum_congr rfl fun h hh => ?_
  unfold deviation
  have hf := prod_congr (s₁ := t) (s₂ := t) rfl (fun p hp => freq_eq (support_prime ht hp) hh)
  rw [hf]
  congr 1
  unfold shiftedCount
  rw [show (↑((APWeight.primes N h).filter (fun n => ∀ p ∈ t, matchesAt p h n)).card : ℝ) =
      ∑ n ∈ APWeight.primes N h, if ∀ p ∈ t, matchesAt p h n then (1:ℝ) else 0 by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]]
  refine sum_congr rfl fun n hn => ?_
  by_cases ha : ∀ p ∈ t, matchesAt p h n
  · rw [ite_eq_left ha]
    refine prod_eq_one fun p hp => ?_
    have hl := lt_of_le_of_lt (Nat.le_of_dvd
      (show 0 < size t from prod_pos fun q hq => (support_prime ht hq).pos)
      (dvd_prod_of_mem (fun q => q) hp)) (small_modulus hN ht)
    exact ite_eq_left ((matches_iff (support_prime ht hp) hl hn).mpr (ha p hp))
  · rw [ite_eq_right ha]
    push Not at ha
    obtain ⟨p,hp,hnp⟩ := ha
    have hl := lt_of_le_of_lt (Nat.le_of_dvd
      (show 0 < size t from prod_pos fun q hq => (support_prime ht hq).pos)
      (dvd_prod_of_mem (fun q => q) hp)) (small_modulus hN ht)
    exact prod_eq_zero hp (ite_eq_right (mt (matches_iff (support_prime ht hp) hl hn).mp hnp))

def oddSupport (N : ℕ) := (support N).filter (fun t => 2 ∉ t)

theorem signed_classes {N : ℕ} (hN : 32 ≤ N) :
    signedError N = ∑ t ∈ oddSupport N, B N t * classError N t := by
  classical
  rw [signed_support]
  have hz (t : Finset ℕ) (ht : 2 ∈ t) : classError N t = 0 := by
    refine sum_eq_zero fun h hh => ?_
    have he : residues 2 h = ∅ := by
      have hb : bad 2 = {0} := by decide
      have hm : h%2 ∈ bad 2 := mem_image.mpr ⟨h,hh,rfl⟩
      rw [hb,mem_singleton] at hm
      simp [residues,hb,hm]
    have hn : shiftedCount N h t = 0 := by
      have hx (n : ℕ) : ¬ (∀ p ∈ t, matchesAt p h n) := by
        intro ha
        obtain ⟨r,hr,_⟩ := ha 2 ht
        simp [he] at hr
      simp [shiftedCount,hx]
    have hp : (∏ p ∈ t, ((residues p h).card:ℝ) / (p.totient:ℝ)) = 0 :=
      prod_eq_zero ht (by simp [he])
    rw [hn,hp,mul_zero,sub_zero]
  rw [oddSupport,sum_filter]
  refine sum_congr rfl fun t ht => ?_
  rw [Delta_classes hN ht]
  by_cases h : 2 ∈ t
  · simp [h,hz t h]
  · simp [h]

theorem gap_of_odd_classes (h : ∀ᶠ N in atTop,
    -(3/400)*budget N < ∑ t ∈ oddSupport N, B N t * classError N t) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply gap_of_signedError
  filter_upwards [h,eventually_ge_atTop 32] with N he hN
  rwa [signed_classes hN]

end
#print axioms signed_classes
#print axioms gap_of_odd_classes
end TwinPrimes.H1Record156.Selberg
