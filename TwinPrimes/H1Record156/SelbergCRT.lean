import TwinPrimes.H1Record156.SelbergClasses

/-! # A one-sided estimate using only reduced progressions on the specified moduli -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def copies (h : ℕ) (t : Finset ℕ) : ℝ := ∏ p ∈ t, ((residues p h).card:ℝ)
def testSum (N h q r : ℕ) (t : Finset ℕ) :=
  ∑ n ∈ APWeight.primes N h, (if n ≡ r [MOD q] then (1:ℝ) else 0) *
    ∏ p ∈ t, ∑ b ∈ residues p h, if n ≡ p-b [MOD p] then (1:ℝ) else 0

def apError (N h q r : ℕ) :=
  APWeight.primeCount N h (q,r) - (APWeight.primes N h).card / (q.totient:ℝ)

lemma unit_residue {p h b : ℕ} (hp : p.Prime) (hb : b ∈ residues p h) :
    (p-b+h).Coprime p := by
  obtain ⟨hne,hr⟩ := mem_erase.mp hb
  have hl := bad_lt hp hr
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have he : p-b+h ≡ p-b+b [MOD p] := by
    rw [Nat.sub_add_cancel hl.le]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  have ht := he.add_left_cancel' (p-b)
  exact hne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hl] using ht.symm)

lemma crt_unit {q r p h b : ℕ} (hc : q.Coprime p) (hr : (r+h).Coprime q)
    (hp : p.Prime) (hb : b ∈ residues p h) :
    ((Nat.chineseRemainder hc r (p-b)).val + h).Coprime (q*p) := by
  obtain ⟨h1,h2⟩ := (Nat.chineseRemainder hc r (p-b)).property
  rw [Nat.coprime_mul_iff_right, Nat.coprime_iff_gcd_eq_one, (h1.add_right h).gcd_eq,
    Nat.coprime_iff_gcd_eq_one, (h2.add_right h).gcd_eq]
  exact ⟨hr,unit_residue hp hb⟩

set_option maxHeartbeats 800000 in
lemma testStep (N h q r : ℕ) {p : ℕ} {t : Finset ℕ} (hc : q.Coprime p) (hn : p ∉ t) :
    testSum N h q r (insert p t) =
      ∑ b ∈ residues p h, testSum N h (q*p) (Nat.chineseRemainder hc r (p-b)) t := by
  unfold testSum
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [prod_insert hn, sum_mul, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have he : n ≡ (Nat.chineseRemainder hc r (p-b)).val [MOD q*p] ↔
      n ≡ r [MOD q] ∧ n ≡ p-b [MOD p] := by
    refine ⟨fun h => ?_, fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2⟩
    obtain ⟨h1,h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
    exact ⟨h1.trans (Nat.chineseRemainder hc r (p-b)).property.1,
      h2.trans (Nat.chineseRemainder hc r (p-b)).property.2⟩
  simp only [he]
  by_cases a : n ≡ r [MOD q]
  · simp only [a,true_and,↓reduceIte,one_mul]
  · simp only [a,false_and,↓reduceIte,zero_mul]

set_option maxHeartbeats 800000 in
theorem test_lower {N h : ℕ} {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p)
    (q r : ℕ) (hc : ∀ p ∈ t, q.Coprime p) (hr : (r+h).Coprime q)
    (b u : ℝ)
    (ha : ∀ z : ℕ, (z+h).Coprime (q*size t) → -u ≤ b * apError N h (q*size t) z) :
    -u * copies h t ≤ b * (testSum N h q r t -
      copies h t * ((APWeight.primes N h).card / ((q*size t).totient:ℝ))) := by
  induction t using Finset.induction_on generalizing q r with
  | empty =>
    simp only [size,prod_empty,mul_one] at ha
    have hh := ha r hr
    simp only [testSum,copies,size,prod_empty,mul_one,one_mul,← sum_filter,sum_const,nsmul_eq_mul]
    exact hh
  | @insert p t hn ih =>
    have hp := ht p (mem_insert_self _ _)
    have hcp := hc p (mem_insert_self _ _)
    have hs : ∀ s ∈ t, Nat.Prime s := fun s h => ht s (mem_insert_of_mem h)
    have hc' : ∀ s ∈ t, (q*p).Coprime s := by
      intro s h
      exact (hc s (mem_insert_of_mem h)).mul_left
        ((Nat.coprime_primes hp (hs s h)).mpr (fun e => hn (e.symm ▸ h)))
    have he : q * size (insert p t) = q*p*size t := by
      rw [size,prod_insert hn,size,mul_assoc]
    rw [he] at ha
    have hh := sum_le_sum (s := residues p h) (fun i hi =>
      ih hs (q*p) (Nat.chineseRemainder hcp r (p-i)) hc' (crt_unit hcp hr hp hi) ha)
    rw [sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at hh
    rw [he,testStep _ _ _ _ hcp hn,copies,prod_insert hn]
    unfold copies at hh
    linarith only [hh]

lemma test_eq_count {N h : ℕ} {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) :
    testSum N h 1 0 t = shiftedCount N h t := by
  classical
  have he (n p : ℕ) (hp : p ∈ t) :
      (∑ b ∈ residues p h, if n ≡ p-b [MOD p] then (1:ℝ) else 0) =
        if matchesAt p h n then 1 else 0 := by
    by_cases hm : matchesAt p h n
    · rw [ite_eq_left hm]
      obtain ⟨b,hb,hr⟩ := hm
      rw [sum_eq_single_of_mem b hb,ite_eq_left hr]
      intro c hc hne
      refine ite_eq_right fun h' => ?_
      have hl := bad_lt (ht p hp) (mem_erase.mp hb).2
      have hl' := bad_lt (ht p hp) (mem_erase.mp hc).2
      have ht' : b ≡ c [MOD p] := by
        apply Nat.ModEq.add_left_cancel' (p-c)
        rw [Nat.sub_add_cancel hl'.le]
        exact ((h'.symm.trans hr).add_right b).trans (by rw [Nat.sub_add_cancel hl.le])
      exact hne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hl'] using ht'.symm)
    · rw [ite_eq_right hm]
      exact sum_eq_zero fun b hb => ite_eq_right fun ha => hm ⟨b,hb,ha⟩
  unfold testSum shiftedCount
  rw [show (↑((APWeight.primes N h).filter (fun n => ∀ p ∈ t, matchesAt p h n)).card : ℝ) =
      ∑ n ∈ APWeight.primes N h, if ∀ p ∈ t, matchesAt p h n then (1:ℝ) else 0 by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]]
  refine sum_congr rfl fun n _ => ?_
  rw [ite_eq_left Nat.modEq_one,one_mul,prod_congr rfl (he n)]
  by_cases ha : ∀ p ∈ t, matchesAt p h n
  · rw [ite_eq_left ha]
    exact prod_eq_one fun p hp => ite_eq_left (ha p hp)
  · rw [ite_eq_right ha]
    push Not at ha
    obtain ⟨p,hp,hn⟩ := ha
    exact prod_eq_zero hp (ite_eq_right hn)

lemma totient_size {t : Finset ℕ} (ht : ∀ p ∈ t, Nat.Prime p) :
    (size t).totient = ∏ p ∈ t, p.totient := by
  induction t using Finset.induction_on with
  | empty => simp [size]
  | @insert p t hn ih =>
    have hs : ∀ s ∈ t, Nat.Prime s := fun s h => ht s (mem_insert_of_mem h)
    have hc : p.Coprime (size t) := Nat.coprime_prod_right_iff.mpr fun s h =>
      (Nat.coprime_primes (ht p (mem_insert_self _ _)) (hs s h)).mpr (fun e => hn (e.symm ▸ h))
    rw [show size (insert p t) = p * size t from prod_insert hn, Nat.totient_mul hc, ih hs,prod_insert hn]

theorem signed_ap_lower {N : ℕ} (hN : 32 ≤ N) (u : Finset ℕ → ℕ → ℝ)
    (ha : ∀ t ∈ oddSupport N, ∀ h ∈ h34Set, ∀ z : ℕ, (z+h).Coprime (size t) →
      -u t h ≤ B N t * apError N h (size t) z) :
    -(∑ t ∈ oddSupport N, ∑ h ∈ h34Set, u t h * copies h t) ≤ signedError N := by
  rw [signed_classes hN,← sum_neg_distrib]
  refine sum_le_sum fun t ht => ?_
  have hs : ∀ p ∈ t, Nat.Prime p := fun p hp => support_prime (mem_filter.mp ht).1 hp
  rw [classError,mul_sum,← sum_neg_distrib]
  refine sum_le_sum fun h hh => ?_
  have hb := test_lower (N := N) (h := h) hs 1 0 (fun _ _ => Nat.coprime_one_left _)
    (Nat.coprime_one_right _) (B N t) (u t h) (by simpa only [one_mul] using ha t ht h hh)
  rw [test_eq_count hs,one_mul,totient_size hs,Nat.cast_prod] at hb
  unfold copies at hb ⊢
  rw [prod_div_distrib]
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

/-- The worst loss of the specified sign, over the reduced residues only.
Including the endpoint q repeats class zero and keeps the set nonempty. -/
def worst (N : ℕ) (t : Finset ℕ) (h : ℕ) : ℝ :=
  (Icc 0 (size t)).sup' ⟨0,mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩⟩
    (fun r => if (r+h).Coprime (size t) then -(B N t * apError N h (size t) r) else 0)

def charge (N : ℕ) :=
  ∑ t ∈ oddSupport N, ∑ h ∈ h34Set, worst N t h * copies h t

theorem signed_ge_charge {N : ℕ} (hN : 32 ≤ N) : -charge N ≤ signedError N := by
  apply signed_ap_lower hN (worst N)
  intro t ht h _ z hz
  let q := size t
  have hp := (mem_filter.mp ht).1
  have hq : 0 < q := prod_pos fun p ha => (support_prime hp ha).pos
  have hm : z % q ∈ Icc 0 (size t) := mem_Icc.mpr ⟨Nat.zero_le _,(Nat.mod_lt _ hq).le⟩
  have hc : (z%q+h).Coprime (size t) := by
    rw [Nat.coprime_iff_gcd_eq_one, ((Nat.mod_modEq z q).add_right h).gcd_eq]
    exact hz
  have he : apError N h (size t) (z%q) = apError N h (size t) z := by
    have hr (n : ℕ) : n ≡ z%q [MOD size t] ↔ n ≡ z [MOD size t] :=
      ⟨fun h => h.trans (Nat.mod_modEq z q), fun h => h.trans (Nat.mod_modEq z q).symm⟩
    simp only [apError,APWeight.primeCount,hr]
  have hw := le_sup' (s := Icc 0 (size t))
    (fun r => if (r+h).Coprime (size t) then -(B N t * apError N h (size t) r) else 0) hm
  rw [ite_eq_left hc,he] at hw
  exact neg_le.mp hw

theorem gap_of_charge
    (h : ∀ᶠ N in atTop, charge N < 3/400 * budget N) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply gap_of_signedError
  filter_upwards [h,eventually_ge_atTop 32] with N he hN
  rw [neg_mul]
  exact (neg_lt_neg he).trans_le (signed_ge_charge hN)

end
#print axioms signed_ap_lower
#print axioms signed_ge_charge
#print axioms gap_of_charge
end TwinPrimes.H1Record156.Selberg
