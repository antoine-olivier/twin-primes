import TwinPrimes.H1Record156.SelbergProducts

/-! # Estimates on ordinary dyadic prime counts without a shift -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

/-- Maximum discrepancy among unit classes on [N,2N), normalized by the
actual number of primes in that same window. -/
def maxAP (N q : ℕ) :=
  (Icc 0 q).sup' ⟨0,mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩⟩
    (fun r => if r.Coprime q then |apError N 0 q r| else (0:ℝ))

theorem maxAP_nonneg (N q : ℕ) : 0 ≤ maxAP N q := by
  refine le_trans ?_ (le_sup' (s := Icc 0 q)
    (fun r => if r.Coprime q then |apError N 0 q r| else (0:ℝ))
    (show 0 ∈ Icc 0 q from mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩))
  split <;> simp

lemma ap_le_max {N q r : ℕ} (hq : 0 < q) (hr : r.Coprime q) :
    |apError N 0 q r| ≤ maxAP N q := by
  have hc : (r%q).Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one,(Nat.mod_modEq r q).gcd_eq]
    exact hr
  have he : apError N 0 q (r%q) = apError N 0 q r := by
    have he (n : ℕ) : n ≡ r%q [MOD q] ↔ n ≡ r [MOD q] :=
      ⟨fun h => h.trans (Nat.mod_modEq r q),fun h => h.trans (Nat.mod_modEq r q).symm⟩
    simp only [apError,APWeight.primeCount,he]
  have hw := le_sup' (s := Icc 0 q)
    (fun z => if z.Coprime q then |apError N 0 q z| else (0:ℝ))
    (show r%q ∈ Icc 0 q from mem_Icc.mpr ⟨Nat.zero_le _,(Nat.mod_lt _ hq).le⟩)
  rwa [ite_eq_left hc,he] at hw

lemma shift_count (N h : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    |(↑((Ico N (2*N)).filter (fun n => g (n+h))).card : ℝ) -
      ↑((Ico N (2*N)).filter g).card| ≤ h := by
  let f (n : ℕ) : ℝ := if g n then 1 else 0
  have he : (↑((Ico N (2*N)).filter (fun n => g (n+h))).card : ℝ) =
      ∑ n ∈ Ico N (2*N), f (n+h) := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he' : (↑((Ico N (2*N)).filter g).card : ℝ) = ∑ n ∈ Ico N (2*N), f n := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hb (m : ℕ) : 0 ≤ ∑ n ∈ Ico m (m+h), f n ∧ (∑ n ∈ Ico m (m+h), f n) ≤ h := by
    constructor
    · exact sum_nonneg fun n _ => by unfold f; split <;> simp
    · refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun n _ => ?_) (by simp)
      unfold f; split <;> simp
  rw [he,he',sum_Ico_add' f N (2*N) (c := h)]
  have heq : (∑ n ∈ Ico N (N+h), f n) + (∑ n ∈ Ico (N+h) (2*N+h), f n) =
      (∑ n ∈ Ico N (2*N), f n) + (∑ n ∈ Ico (2*N) (2*N+h), f n) := by
    rw [sum_Ico_consecutive f (by omega) (by omega),sum_Ico_consecutive f (by omega) (by omega)]
  exact abs_le.mpr ⟨by linarith [(hb N).2,(hb (2*N)).1],by linarith [(hb N).1,(hb (2*N)).2]⟩

lemma shifted_le {N h q r : ℕ} (hq : 0 < q) (hr : (r+h).Coprime q)
    (hh : h ∈ h34Set) : |apError N h q r| ≤ maxAP N q + 312 := by
  have h1 : |APWeight.primeCount N h (q,r) - APWeight.primeCount N 0 (q,r+h)| ≤ h := by
    have e (n : ℕ) : n+h ≡ r+h [MOD q] ↔ n ≡ r [MOD q] :=
      ⟨fun h' => h'.add_right_cancel' _, fun h' => h'.add_right _⟩
    simpa only [APWeight.primeCount,APWeight.primes,filter_filter,Nat.add_zero,e] using
      shift_count N h (fun n => n.Prime ∧ n ≡ r+h [MOD q])
  have h2 : |((APWeight.primes N h).card:ℝ) - (APWeight.primes N 0).card| ≤ h := by
    simpa only [APWeight.primes,Nat.add_zero] using shift_count N h Nat.Prime
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hd : |(APWeight.primes N h).card / (q.totient:ℝ) -
      (APWeight.primes N 0).card / (q.totient:ℝ)| ≤ h := by
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)]
    exact (div_le_self (abs_nonneg _) ht).trans h2
  have hu := ap_le_max (N := N) hq hr
  have hh' : (h:ℝ) ≤ 156 := by exact_mod_cast h34Set_le_156 h hh
  unfold apError at hu ⊢
  rw [abs_le] at hu h1 hd ⊢
  constructor <;> linarith

lemma ap_trivial {N h q r : ℕ} (hq : 0 < q) (hl : q ≤ N) :
    |apError N h q r| ≤ 2*N / (q.totient:ℝ) := by
  have ht := Nat.totient_pos.mpr hq
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hl' : (q:ℝ) ≤ N := by exact_mod_cast hl
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast ht
  have hphi' : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have he : APWeight.primeCount N h (q,r) ≤ (N:ℝ)/q + 1 := by
    have hs : ((APWeight.primes N h).filter (fun n => n ≡ r [MOD q])) ⊆
        ((Ico N (2*N)).filter (fun n => n ≡ r [MOD q])) :=
      filter_subset_filter _ (filter_subset _ _)
    refine le_trans (Nat.cast_le.mpr (card_le_card hs)) ?_
    linarith only [(abs_le.mp (APWeight.count_error N r q hq)).2]
  have hp : (APWeight.primes N h).card ≤ N := by
    simpa [show 2*N - N = N by omega] using card_le_card (show APWeight.primes N h ⊆ Ico N (2*N) from filter_subset _ _)
  have hc : 0 ≤ APWeight.primeCount N h (q,r) := Nat.cast_nonneg _
  have hu : APWeight.primeCount N h (q,r) ≤ 2*N / (q.totient:ℝ) := by
    refine he.trans (le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hphi hphi'))
    rw [mul_div_assoc]
    linarith only [(one_le_div hq').mpr hl']
  apply abs_le.mpr
  unfold apError
  constructor
  · have hi : ((APWeight.primes N h).card:ℝ) ≤ N := by exact_mod_cast hp
    have hb : (APWeight.primes N h).card / (q.totient:ℝ) ≤ 2*N / (q.totient:ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hphi.le
    linarith only [hc,hb]
  · exact (sub_le_self _ (by positivity)).trans hu

lemma signed_term {N : ℕ} {t : Finset ℕ} (ht : t ∈ splitSupport N)
    (U : ℝ) (hu : 0 ≤ U) (ha : ∀ h ∈ h34Set, ∀ z : ℕ, (z+h).Coprime (size t) →
      |apError N h (size t) z| ≤ U) :
    |B N t * classError N t| ≤ 34 * M N * amp (primesTo N)^2 * (99^t.card * U) := by
  have hs : ∀ p ∈ t, Nat.Prime p := fun p hp => primesTo_prime N p
    (mem_powerset.mp (split_subset ht) hp)
  have he (h : ℕ) (hh : h ∈ h34Set) :
      |shiftedCount N h t - (APWeight.primes N h).card *
        ∏ p ∈ t, ((residues p h).card:ℝ) / (p.totient:ℝ)| ≤ U * 33^t.card := by
    have hc : copies h t ≤ 33^t.card := by
      unfold copies
      rw [← prod_const]
      refine prod_le_prod (fun p _ => Nat.cast_nonneg _) ?_
      intro p hp
      have hm : h%p ∈ bad p := mem_image.mpr ⟨h,hh,rfl⟩
      rw [residues,card_erase_of_mem hm]
      exact_mod_cast (show (bad p).card - 1 ≤ 33 by have := (sizes (hs p hp)).2.2; omega)
    have hl := test_lower (N := N) (h := h) hs 1 0 (fun _ _ => Nat.coprime_one_left _)
      (Nat.coprime_one_right _) 1 U (by
        intro z hz; rw [one_mul] at hz ⊢; simpa using (abs_le.mp (ha h hh z hz)).1)
    have hr := test_lower (N := N) (h := h) hs 1 0 (fun _ _ => Nat.coprime_one_left _)
      (Nat.coprime_one_right _) (-1) U (by
        intro z hz; rw [one_mul] at hz ⊢; linarith [(abs_le.mp (ha h hh z hz)).2])
    simp only [test_eq_count hs,one_mul,totient_size hs,Nat.cast_prod] at hl hr
    rw [prod_div_distrib]
    refine le_trans (b := U * copies h t) ?_ (mul_le_mul_of_nonneg_left hc hu)
    unfold copies at hl hr ⊢
    simp only [div_eq_mul_inv] at hl hr ⊢
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hr]⟩
  have hv := (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul,h34Set_card,Nat.cast_ofNat] at hv
  rw [abs_mul]
  have hm := (sq_nonneg _).trans (M_lower N)
  refine (mul_le_mul (B_bound ht) hv (abs_nonneg _) (by positivity)).trans ?_
  rw [show (99:ℝ) = 3*33 by norm_num,mul_pow]
  exact le_of_eq (by ring)

end
#print axioms shifted_le
#print axioms signed_term
end TwinPrimes.H1Record156.Selberg
