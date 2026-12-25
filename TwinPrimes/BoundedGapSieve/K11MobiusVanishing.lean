import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Exact Möbius vanishing of the filtered sieve weight `C(t)`

Formalizes the exact combinatorial identity and vanishing results for the
filtered weight `C(t)` on squarefree integers `t = r * p * q` (`p < q` the
two largest prime factors):

1. `C_eq_alt`: exact divisor-complement rewrite
   `C(B, Z, t) = 2^(ω(t) - 1) * ∑_{e ∣ t, e ≤ B} μ(e) - ∑_{d ∣ t, d ≤ Z} (μ(d) + F_B(d))`.
2. `C_eq_zero_of_rp_le`: `C(B, Z, r * p * q) = 0` whenever `r * p ≤ Z`.
3. `C_eq_zero_of_r_le`: `C(B, Z, r * p * q) = 0` whenever `r ≤ B` and `Z < r * p`.
4. `C_triple_primes`: for three primes `u < p < q`,
   `C(B, Z, u * p * q) = if B < u ∧ Z < u * p then 2 else 0`.
5. `C_semiprime`: for two primes `p < q`, `C(B, Z, p * q) = 0`.

Scope: pure finite arithmetic and divisor-sum identities; analytic error bounds
are external.

@domain BoundedGapSieve
@role exact-combinatorial-vanishing
@status proved
@requires none
@provides C_eq_alt, C_eq_zero_of_rp_le, C_eq_zero_of_r_le, C_triple_primes, C_semiprime
@combines-with K11DoubleInversion, K11ProjectionCauchy, K11ClippingMargin
-/

namespace TwinPrimes.BoundedGapSieve.K11MobiusVanishing

open scoped BigOperators
open ArithmeticFunction

/-- Number of distinct prime factors `ω(n)`. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- Truncated Möbius sum `R_Z(t) = - ∑_{d ∣ t, d ≤ Z} μ(d)`. -/
def R (Z t : ℕ) : ℤ :=
  - ∑ d ∈ t.divisors.filter (· ≤ Z), (moebius d : ℤ)

/-- Count of ordered factor pairs `(a, b')` with `a < b'`, `e * a * b' = t`,
`e * a > Z`, and `e * b' > Z`. -/
def pairCount (Z e t : ℕ) : ℕ :=
  ((t.divisors ×ˢ t.divisors).filter
    (fun p => p.1 < p.2 ∧ e * p.1 * p.2 = t ∧ Z < e * p.1 ∧ Z < e * p.2)).card

/-- Filtered weight `C(B, Z, t)`. -/
def C (B Z t : ℕ) : ℤ :=
  R Z t + ∑ e ∈ t.divisors.filter (· ≤ B), (-2 : ℤ) ^ omega e * (pairCount Z e t : ℤ)

/-- Auxiliary weight `F_B(d) = ∑_{e ∣ d, e ≤ B} (-2)^ω(e)`. -/
def FB (B d : ℕ) : ℤ :=
  ∑ e ∈ d.divisors.filter (· ≤ B), (-2 : ℤ) ^ omega e

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS_primes : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_prime (hS_primes q hq)).mpr (fun heq => hp (heq ▸ hq))
    rw [Finset.prod_insert hp, hcop.primeFactors_mul, hp_prime.primeFactors, ih hS_primes]
    simp

lemma omega_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    omega (a * b) = omega a + omega b := by
  unfold omega
  rw [hab.primeFactors_mul, Finset.card_union_of_disjoint hab.disjoint_primeFactors]

lemma cardFactors_eq_omega_of_squarefree : ∀ n : ℕ, Squarefree n → cardFactors n = omega n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hn0 : n ≠ 0 := hn.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp [omega]
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hm_mul : p * m = n := Nat.mul_div_cancel' hpd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul (hm_mul ▸ hn0)
      have hpm_not : ¬ p ∣ m := by
        intro hpm
        have hp2 : p * p ∣ n := hm_mul ▸ mul_dvd_mul_left p hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hn p hp2))
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_not
      have hm_sf : Squarefree m := hn.squarefree_of_dvd (hm_mul ▸ dvd_mul_left m p)
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have hcf_mul : cardFactors (p * m) = cardFactors p + cardFactors m :=
        ArithmeticFunction.cardFactors_mul hp.ne_zero hm0
      have hom_mul : omega (p * m) = omega p + omega m := omega_mul_of_coprime hcop
      have hcf_p : cardFactors p = 1 := ArithmeticFunction.cardFactors_apply_prime hp
      have hom_p : omega p = 1 := by unfold omega; rw [hp.primeFactors, Finset.card_singleton]
      rw [← hm_mul, hcf_mul, hom_mul, hcf_p, hom_p, ih m hm_lt hm_sf]

lemma moebius_eq_neg_one_pow_omega {n : ℕ} (hn : Squarefree n) :
    (moebius n : ℤ) = (-1 : ℤ) ^ omega n := by
  rw [moebius_apply_of_squarefree hn, cardFactors_eq_omega_of_squarefree n hn]

lemma sum_pow_omega_divisors (c : ℤ) {d : ℕ} (hd : Squarefree d) :
    ∑ e ∈ d.divisors, c ^ omega e = (1 + c) ^ omega d := by
  have hpow : ∑ T ∈ d.primeFactors.powerset, c ^ T.card = (1 + c) ^ omega d := by
    have h1 := Finset.prod_one_add (s := d.primeFactors) (f := fun _ => c)
    have h2 : ∏ _p ∈ d.primeFactors, (1 + c) = (1 + c) ^ omega d := by
      rw [omega, Finset.prod_const]
    rw [h2] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const]
  rw [← hpow]
  refine Finset.sum_bij (fun e _ => e.primeFactors) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) hd.ne_zero
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := Nat.prod_primeFactors_of_squarefree
      (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors he₁))
    have h2 := Nat.prod_primeFactors_of_squarefree
      (hd.squarefree_of_dvd (Nat.dvd_of_mem_divisors he₂))
    rw [← h1, ← h2, heq]
  · intro T hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
    refine ⟨∏ p ∈ T, p, ?_, primeFactors_prod_primes hTp⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, hd.ne_zero⟩
    have hsub : ∏ p ∈ T, p ∣ ∏ p ∈ d.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset T d.primeFactors (fun p => p) (Finset.mem_powerset.mp hT)
    rwa [Nat.prod_primeFactors_of_squarefree hd] at hsub
  · intro _ _
    rfl

lemma sum_moebius_divisors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h1 : ∑ d ∈ n.divisors, (moebius d : ℤ) = ∑ d ∈ n.divisors, (-1 : ℤ) ^ omega d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    exact moebius_eq_neg_one_pow_omega (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  rw [h1, sum_pow_omega_divisors (-1) hn]
  norm_num
  by_cases hn1 : n = 1
  · subst hn1; simp [omega]
  · have hpos : 0 < omega n := by
      unfold omega
      rw [Finset.card_pos]
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne_zero⟩⟩
    simp [hn1, zero_pow hpos.ne']

lemma sum_neg_two_pow_omega_divisors {d : ℕ} (hd : Squarefree d) :
    ∑ e ∈ d.divisors, (-2 : ℤ) ^ omega e = (moebius d : ℤ) := by
  rw [sum_pow_omega_divisors (-2) hd, moebius_eq_neg_one_pow_omega hd]
  norm_num

lemma FB_eq_moebius_of_le {B d : ℕ} (hd : Squarefree d) (hdB : d ≤ B) :
    FB B d = (moebius d : ℤ) := by
  unfold FB
  have hfilt : d.divisors.filter (· ≤ B) = d.divisors := by
    rw [Finset.filter_eq_self]
    intro e he
    exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) (Nat.dvd_of_mem_divisors he)) hdB
  rw [hfilt]
  exact sum_neg_two_pow_omega_divisors hd

lemma FB_coprime_factor {B u h : ℕ} (huh : Squarefree (u * h)) (huB : u ≤ B)
    (hh : ∀ p ∈ h.primeFactors, B < p) :
    FB B (u * h) = (moebius u : ℤ) := by
  have hu : Squarefree u := huh.squarefree_of_dvd (dvd_mul_right u h)
  have hfilt : (u * h).divisors.filter (· ≤ B) = u.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hed, huh0⟩, heB⟩
      refine ⟨?_, hu.ne_zero⟩
      have hcop : Nat.Coprime e h := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hpe : p ∣ e := hp_dvd.trans (Nat.gcd_dvd_left e h)
        have hph : p ∣ h := hp_dvd.trans (Nat.gcd_dvd_right e h)
        have hp_mem : p ∈ h.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_prime, hph, right_ne_zero_of_mul huh0⟩
        have hBp := hh p hp_mem
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero huh0)
        have hpe_le : p ≤ e := Nat.le_of_dvd he_pos hpe
        omega
      exact hcop.dvd_of_dvd_mul_right hed
    · rintro ⟨heu, _⟩
      refine ⟨⟨heu.trans (dvd_mul_right u h), huh.ne_zero⟩, ?_⟩
      exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hu.ne_zero) heu) huB
  unfold FB
  rw [hfilt]
  exact sum_neg_two_pow_omega_divisors hu

/-- Exact count of ordered divisor pairs `(a, b')` with `a < b'` and `a * b' = m`
for squarefree `m > 1`. -/
lemma all_ordered_pairs_card {m : ℕ} (hm : Squarefree m) (hm1 : 1 < m) :
    ((m.divisors ×ˢ m.divisors).filter (fun p => p.1 < p.2 ∧ p.1 * p.2 = m)).card =
      2 ^ (omega m - 1) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  set allP := (m.divisors ×ˢ m.divisors).filter (fun p => p.1 < p.2 ∧ p.1 * p.2 = m)
  set revP := (m.divisors ×ˢ m.divisors).filter (fun p => p.2 < p.1 ∧ p.1 * p.2 = m)
  set allEq := (m.divisors ×ˢ m.divisors).filter (fun p => p.1 * p.2 = m)
  have hrev_card : revP.card = allP.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [revP, allP, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, mul_comm p.1 p.2 ▸ hp.2.2⟩
    · intro p q _ _ h
      exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
    · intro p hp
      simp only [revP, allP, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, mul_comm p.1 p.2 ▸ hp.2.2⟩, rfl⟩
  have hpart : allEq = allP ∪ revP := by
    ext p
    simp only [allEq, allP, revP, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hp, hmul⟩
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · left; exact ⟨hp, hlt, hmul⟩
      · exfalso
        have hsq : p.1 * p.1 = m := by
          calc p.1 * p.1 = p.1 * p.2 := by rw [heq]
            _ = m := hmul
        have hp1 : IsUnit p.1 := hm p.1 (by rw [hsq])
        rw [Nat.isUnit_iff] at hp1
        rw [hp1, one_mul] at hsq
        omega
      · right; exact ⟨hp, hgt, hmul⟩
    · rintro (⟨hp, _, hmul⟩ | ⟨hp, _, hmul⟩) <;> exact ⟨hp, hmul⟩
  have hdisj : Disjoint allP revP := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [allP, revP, Finset.mem_filter] at hp1 hp2
    omega
  have hallEq_card : allEq.card = 2 ^ omega m := by
    have hbij : allEq.card = m.divisors.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p hp q hq heq
        rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_mul⟩
        rcases Finset.mem_filter.mp hq with ⟨hq_prod, hq_mul⟩
        have hp1 : 0 < p.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hp_prod).1
        have hp2 : p.2 = m / p.1 := by rw [← hp_mul, Nat.mul_div_cancel_left _ hp1]
        have hq2 : q.2 = m / q.1 := by rw [← hq_mul, Nat.mul_div_cancel_left _ (heq ▸ hp1)]
        exact Prod.ext heq (by rw [hp2, hq2, heq])
      · intro a ha
        have had : a ∣ m := Nat.dvd_of_mem_divisors ha
        refine ⟨(a, m / a), ?_, rfl⟩
        simp only [allEq, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨⟨had, hm0⟩, ⟨Nat.div_dvd_of_dvd had, hm0⟩⟩, Nat.mul_div_cancel' had⟩
    rw [hbij]
    have hdiv_card : m.divisors.card = m.primeFactors.powerset.card := by
      refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_powerset]
        exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm0
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := Nat.prod_primeFactors_of_squarefree
          (hm.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁))
        have h2 := Nat.prod_primeFactors_of_squarefree
          (hm.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂))
        rw [← h1, ← h2, heq]
      · intro S hS
        have hTp : ∀ p ∈ S, Nat.Prime p := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
        refine ⟨∏ p ∈ S, p, ?_, primeFactors_prod_primes hTp⟩
        rw [Nat.mem_divisors]
        refine ⟨?_, hm0⟩
        have hsub : ∏ p ∈ S, p ∣ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p) (Finset.mem_powerset.mp hS)
        rwa [Nat.prod_primeFactors_of_squarefree hm] at hsub
    rw [hdiv_card, Finset.card_powerset, omega]
  have hom_pos : 1 ≤ omega m := by
    unfold omega
    rw [Finset.one_le_card]
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1.ne'
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩⟩
  have h2 : 2 * allP.card = 2 ^ omega m := by
    rw [← hallEq_card, hpart, Finset.card_union_of_disjoint hdisj, hrev_card, two_mul]
  have hpow : 2 ^ omega m = 2 * 2 ^ (omega m - 1) := by
    conv_lhs => rw [show omega m = (omega m - 1) + 1 by omega, pow_succ']
  omega

/-- Exact count of surviving pairs `pairCount Z e t` as `2^(ω(t) - ω(e) - 1)`
minus divisors `d ∣ t` with `e ∣ d` and `d ≤ Z`. -/
lemma pairCount_eq_sub {B Z e t : ℕ} (ht : Squarefree t) (hBt : B < t) (hZt : Z ^ 2 < t)
    (he : e ∈ t.divisors.filter (· ≤ B)) :
    (pairCount Z e t : ℤ) =
      (2 : ℤ) ^ (omega t - omega e - 1) -
        ((t.divisors.filter (fun d => e ∣ d ∧ d ≤ Z)).card : ℤ) := by
  have he_mem := Finset.mem_filter.mp he
  have he_dvd : e ∣ t := Nat.dvd_of_mem_divisors he_mem.1
  have heB : e ≤ B := he_mem.2
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he_mem.1
  have ht0 : t ≠ 0 := ht.ne_zero
  set m := t / e
  have hm_mul : e * m = t := Nat.mul_div_cancel' he_dvd
  have hm1 : 1 < m := by
    have : e < t := lt_of_le_of_lt heB hBt
    nlinarith
  have hm_sf : Squarefree m := ht.squarefree_of_dvd (Nat.div_dvd_of_dvd he_dvd)
  have hcop : Nat.Coprime e m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hpe : p ∣ e := hp_dvd.trans (Nat.gcd_dvd_left e m)
    have hpm : p ∣ m := hp_dvd.trans (Nat.gcd_dvd_right e m)
    have hp2 : p * p ∣ t := by rw [← hm_mul]; exact mul_dvd_mul hpe hpm
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (ht p hp2))
  have hom_eq : omega t - omega e = omega m := by
    have h1 := omega_mul_of_coprime hcop
    rw [hm_mul] at h1
    omega
  set allP := (m.divisors ×ˢ m.divisors).filter (fun p => p.1 < p.2 ∧ p.1 * p.2 = m)
  set goodP := (t.divisors ×ˢ t.divisors).filter
    (fun p => p.1 < p.2 ∧ e * p.1 * p.2 = t ∧ Z < e * p.1 ∧ Z < e * p.2)
  set badP := allP.filter (fun p => e * p.1 ≤ Z)
  have hgood_eq : goodP = allP.filter (fun p => Z < e * p.1) := by
    ext p
    simp only [goodP, allP, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hlt, hmul, hZ1, _⟩
      have h1 : p.1 * p.2 = m := by
        apply Nat.mul_left_cancel he_pos
        rw [hm_mul, ← mul_assoc]; exact hmul
      refine ⟨⟨⟨⟨?_, hm_sf.ne_zero⟩, ⟨?_, hm_sf.ne_zero⟩⟩, hlt, h1⟩, hZ1⟩
      · exact ⟨p.2, h1.symm⟩
      · exact ⟨p.1, by rw [mul_comm]; exact h1.symm⟩
    · rintro ⟨⟨⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩, hlt, h1⟩, hZ1⟩
      have hmul : e * p.1 * p.2 = t := by rw [mul_assoc, h1, hm_mul]
      have hZ2 : Z < e * p.2 := lt_of_lt_of_le hZ1 (Nat.mul_le_mul_left e (le_of_lt hlt))
      exact ⟨⟨⟨hp1.trans (Nat.div_dvd_of_dvd he_dvd), ht0⟩,
        ⟨hp2.trans (Nat.div_dvd_of_dvd he_dvd), ht0⟩⟩, hlt, hmul, hZ1, hZ2⟩
  have hpart : allP.card = goodP.card + badP.card := by
    rw [hgood_eq]
    have hsplit := Finset.card_filter_add_card_filter_not (s := allP) (p := fun p => Z < e * p.1)
    have hnot : allP.filter (fun p => ¬ Z < e * p.1) = badP := by
      ext p; simp [badP]
    rw [hnot] at hsplit
    exact hsplit.symm
  have hbad_card : badP.card = (t.divisors.filter (fun d => e ∣ d ∧ d ≤ Z)).card := by
    refine Finset.card_bij (fun p _ => e * p.1) ?_ ?_ ?_
    · intro p hp
      simp only [badP, allP, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨?_, ht0⟩, dvd_mul_right e p.1, hp.2⟩
      rw [← hm_mul, ← hp.1.2.2, ← mul_assoc]
      exact dvd_mul_right (e * p.1) p.2
    · intro p hp q hq heq
      have hp1 : p.1 = q.1 := Nat.mul_left_cancel he_pos heq
      rcases Finset.mem_filter.mp hp with ⟨hp_all, _⟩
      rcases Finset.mem_filter.mp hq with ⟨hq_all, _⟩
      rcases Finset.mem_filter.mp hp_all with ⟨hp_prod, _, hp_mul⟩
      rcases Finset.mem_filter.mp hq_all with ⟨hq_prod, _, hq_mul⟩
      have hp1_pos : 0 < p.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp hp_prod).1
      have hp2 : p.2 = q.2 := by
        apply Nat.mul_left_cancel hp1_pos
        rw [hp_mul, hp1, hq_mul]
      exact Prod.ext hp1 hp2
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hdt, _⟩, hed, hdZ⟩
      obtain ⟨a, rfl⟩ := hed
      have had : a ∣ m := by
        apply (Nat.mul_dvd_mul_iff_left he_pos).mp
        rw [hm_mul]; exact hdt
      have hm_a : m / a > a := by
        have hmul_ea : (e * a) * (e * (m / a)) = e * t := by
          calc (e * a) * (e * (m / a)) = e * (e * (a * (m / a))) := by ring
            _ = e * (e * m) := by rw [Nat.mul_div_cancel' had]
            _ = e * t := by rw [hm_mul]
        have hZ_lt : Z ^ 2 < e * t := lt_of_lt_of_le hZt (Nat.le_mul_of_pos_left t he_pos)
        have hgt : Z < e * (m / a) := by
          by_contra hle
          have hle' : e * (m / a) ≤ Z := not_lt.mp hle
          have : (e * a) * (e * (m / a)) ≤ Z * Z := Nat.mul_le_mul hdZ hle'
          rw [hmul_ea, ← sq] at this
          omega
        have hlt_ea : e * a < e * (m / a) := lt_of_le_of_lt hdZ hgt
        exact (Nat.mul_lt_mul_left he_pos).mp hlt_ea
      refine ⟨(a, m / a), ?_, rfl⟩
      simp only [badP, allP, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨⟨had, hm_sf.ne_zero⟩, ⟨Nat.div_dvd_of_dvd had, hm_sf.ne_zero⟩⟩,
        hm_a, Nat.mul_div_cancel' had⟩, hdZ⟩
  have hall_card := all_ordered_pairs_card hm_sf hm1
  rw [← hom_eq] at hall_card
  have heq : (goodP.card : ℤ) = (allP.card : ℤ) - (badP.card : ℤ) := by omega
  unfold pairCount
  change (goodP.card : ℤ) = _
  rw [heq, hall_card, hbad_card]
  norm_cast

/-- Exact divisor-sum rewrite of the filtered sieve weight `C(B, Z, t)`. -/
theorem C_eq_alt (B Z t : ℕ) (ht : Squarefree t) (hBt : B < t) (hZt : Z ^ 2 < t) :
    C B Z t =
      (2 : ℤ) ^ (omega t - 1) * ∑ e ∈ t.divisors.filter (· ≤ B), (moebius e : ℤ) -
        ∑ d ∈ t.divisors.filter (· ≤ Z), ((moebius d : ℤ) + FB B d) := by
  unfold C R
  have hterm : ∀ e ∈ t.divisors.filter (· ≤ B),
      (-2 : ℤ) ^ omega e * (pairCount Z e t : ℤ) =
        (2 : ℤ) ^ (omega t - 1) * (moebius e : ℤ) -
          (-2 : ℤ) ^ omega e * ((t.divisors.filter (fun d => e ∣ d ∧ d ≤ Z)).card : ℤ) := by
    intro e he
    rw [pairCount_eq_sub ht hBt hZt he]
    have he_sf : Squarefree e := ht.squarefree_of_dvd
      (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1)
    have he_dvd : e ∣ t := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have hle_B : e ≤ B := (Finset.mem_filter.mp he).2
    have hom_lt : omega e < omega t := by
      have hm_sf : Squarefree (t / e) := ht.squarefree_of_dvd (Nat.div_dvd_of_dvd he_dvd)
      have he_pos : 0 < e := Nat.pos_of_ne_zero he_sf.ne_zero
      have _ : e < t := lt_of_le_of_lt hle_B hBt
      have hm1 : 1 < t / e := by
        have := Nat.mul_div_cancel' he_dvd
        nlinarith
      have hcop : Nat.Coprime e (t / e) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hp2 : p * p ∣ t := by
          rw [← Nat.mul_div_cancel' he_dvd]
          exact mul_dvd_mul (hp_dvd.trans (Nat.gcd_dvd_left _ _))
            (hp_dvd.trans (Nat.gcd_dvd_right _ _))
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (ht p hp2))
      have hadd := omega_mul_of_coprime hcop
      rw [Nat.mul_div_cancel' he_dvd] at hadd
      have hpos_m : 0 < omega (t / e) := by
        unfold omega
        rw [Finset.card_pos]
        obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1.ne'
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm_sf.ne_zero⟩⟩
      omega
    have hpow : (-2 : ℤ) ^ omega e * (2 : ℤ) ^ (omega t - omega e - 1) =
        (2 : ℤ) ^ (omega t - 1) * (moebius e : ℤ) := by
      rw [moebius_eq_neg_one_pow_omega he_sf]
      have hneg2 : (-2 : ℤ) ^ omega e = (-1 : ℤ) ^ omega e * (2 : ℤ) ^ omega e := by
        rw [← mul_pow]; norm_num
      rw [hneg2, mul_assoc, ← pow_add]
      have hexp : omega e + (omega t - omega e - 1) = omega t - 1 := by omega
      rw [hexp, mul_comm]
    rw [mul_sub, hpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap :
      (∑ e ∈ t.divisors.filter (· ≤ B),
        (-2 : ℤ) ^ omega e * ((t.divisors.filter (fun d => e ∣ d ∧ d ≤ Z)).card : ℤ)) =
      ∑ d ∈ t.divisors.filter (· ≤ Z), FB B d := by
    have hlhs : ∀ e ∈ t.divisors.filter (· ≤ B),
        (-2 : ℤ) ^ omega e * ((t.divisors.filter (fun d => e ∣ d ∧ d ≤ Z)).card : ℤ) =
        ∑ d ∈ t.divisors.filter (· ≤ Z), if e ∣ d then (-2 : ℤ) ^ omega e else 0 := by
      intro e _
      have hcard : (t.divisors.filter (fun d => e ∣ d ∧ d ≤ Z)).card =
          ((t.divisors.filter (· ≤ Z)).filter (fun d => e ∣ d)).card := by
        congr 1
        ext d
        simp only [Finset.mem_filter]
        tauto
      rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp [mul_comm]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ t := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    unfold FB
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨het, _⟩, heB⟩, hed⟩
      exact ⟨⟨hed, ne_zero_of_dvd_ne_zero ht.ne_zero hd_dvd⟩, heB⟩
    · rintro ⟨⟨hed, _⟩, heB⟩
      exact ⟨⟨⟨hed.trans hd_dvd, ht.ne_zero⟩, heB⟩, hed⟩
  rw [hswap, Finset.sum_add_distrib]
  ring

/-- **Exact vanishing (case `r * p ≤ Z`)**:
for squarefree `t = r * p * q` with primes `p < q`, `B ≤ Z`, `Z^2 < t`, and `r * p ≤ Z`,
we have `C B Z t = 0`. -/
theorem C_eq_zero_of_rp_le {B Z r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hBZ : B ≤ Z) (hZt : Z ^ 2 < r * p * q) (hrp : r * p ≤ Z) :
    C B Z (r * p * q) = 0 := by
  have _ : p < q := hpq
  have hZq : Z < q := by
    by_contra hqZ
    have hle : q ≤ Z := not_lt.mp hqZ
    have : r * p * q ≤ Z * Z := Nat.mul_le_mul hrp hle
    rw [← sq] at this
    omega
  have hrp_sf : Squarefree (r * p) := ht.squarefree_of_dvd (dvd_mul_right (r * p) q)
  have hrp_pos : 0 < r * p := Nat.pos_of_ne_zero hrp_sf.ne_zero
  have hrp1 : r * p ≠ 1 := by
    have : 2 ≤ p := hp.two_le
    have hr_pos : 0 < r := Nat.pos_of_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul ht.ne_zero))
    nlinarith
  have hR_zero : R Z (r * p * q) = 0 := by
    unfold R
    have hfilt : (r * p * q).divisors.filter (· ≤ Z) = (r * p).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hdZ⟩
        refine ⟨?_, hrp_pos.ne'⟩
        have hcop : Nat.Coprime d q := by
          refine Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr ?_)
          intro hqd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero ht.ne_zero)
          have := Nat.le_of_dvd hd_pos hqd
          omega
        exact hcop.dvd_of_dvd_mul_right hd
      · rintro ⟨hd, _⟩
        refine ⟨⟨hd.trans (dvd_mul_right _ q), ht.ne_zero⟩, ?_⟩
        exact le_trans (Nat.le_of_dvd hrp_pos hd) hrp
    rw [hfilt, sum_moebius_divisors_of_squarefree hrp_sf]
    simp [hrp1]
  have hpair_zero : ∀ e ∈ (r * p * q).divisors.filter (· ≤ B), pairCount Z e (r * p * q) = 0 := by
    intro e he
    rw [pairCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨_, _, hmul, hZa, hZb⟩
    have heB : e ≤ B := (Finset.mem_filter.mp he).2
    have hq_not_e : ¬ q ∣ e := by
      intro hqe
      have hq_le : q ≤ e := Nat.le_of_dvd (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1) hqe
      omega
    have hq_dvd_ab : q ∣ ab.1 * ab.2 := by
      have h1 : q ∣ e * (ab.1 * ab.2) := by
        rw [← mul_assoc, hmul]
        exact dvd_mul_left q (r * p)
      exact (hq.dvd_mul.mp h1).resolve_left hq_not_e
    rcases hq.dvd_mul.mp hq_dvd_ab with hqa | hqb
    · have h_eb : e * ab.2 ∣ r * p := by
        obtain ⟨k, hk⟩ := hqa
        have hk' : e * ab.2 * k * q = r * p * q := by
          calc e * ab.2 * k * q = e * (q * k) * ab.2 := by ring
            _ = e * ab.1 * ab.2 := by rw [← hk]
            _ = r * p * q := hmul
        have := Nat.mul_right_cancel hq.pos hk'
        exact ⟨k, this.symm⟩
      have h_le : e * ab.2 ≤ r * p := Nat.le_of_dvd hrp_pos h_eb
      omega
    · have h_ea : e * ab.1 ∣ r * p := by
        obtain ⟨k, hk⟩ := hqb
        have hk' : e * ab.1 * k * q = r * p * q := by
          calc e * ab.1 * k * q = e * ab.1 * (q * k) := by ring
            _ = e * ab.1 * ab.2 := by rw [← hk]
            _ = r * p * q := hmul
        have := Nat.mul_right_cancel hq.pos hk'
        exact ⟨k, this.symm⟩
      have h_le : e * ab.1 ≤ r * p := Nat.le_of_dvd hrp_pos h_ea
      omega
  unfold C
  rw [hR_zero, zero_add]
  exact Finset.sum_eq_zero fun e he => by rw [hpair_zero e he]; simp

/-- **Exact vanishing (case `r ≤ B` and `Z < r * p`)**:
for squarefree `t = r * p * q` with primes `p < q`, `1 ≤ B`, `B^2 < Z`, `Z^2 < t`,
`r ≤ B`, and `Z < r * p`, we have `C B Z t = 0`. -/
theorem C_eq_zero_of_r_le {B Z r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hB1 : 1 ≤ B) (hBZ : B ^ 2 < Z) (hZt : Z ^ 2 < r * p * q)
    (hrB : r ≤ B) (hZrp : Z < r * p) :
    C B Z (r * p * q) = 0 := by
  have hB_lt_Z : B < Z := by
    have : B ≤ B ^ 2 := by nlinarith
    omega
  have hB_lt_t : B < r * p * q := by
    have : Z ≤ Z ^ 2 := by nlinarith
    omega
  have hBp : B < p := by
    by_contra hpB
    have hle : p ≤ B := not_lt.mp hpB
    have : r * p ≤ B * B := Nat.mul_le_mul hrB hle
    rw [← sq] at this
    omega
  have hBq : B < q := lt_trans hBp hpq
  have hr_sf : Squarefree r := ht.squarefree_of_dvd ((dvd_mul_right r p).trans (dvd_mul_right _ q))
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sf.ne_zero
  have hcop_rpq : Nat.Coprime r (p * q) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨s, hs_prime, hs_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hs2 : s * s ∣ r * p * q := by
      rw [mul_assoc]
      exact mul_dvd_mul (hs_dvd.trans (Nat.gcd_dvd_left _ _))
        (hs_dvd.trans (Nat.gcd_dvd_right _ _))
    exact hs_prime.ne_one (Nat.isUnit_iff.mp (ht s hs2))
  have hZ_lt_pq : Z < p * q := by
    have h1 : Z ^ 2 < B * (p * q) := by
      calc Z ^ 2 < r * p * q := hZt
        _ = r * (p * q) := mul_assoc _ _ _
        _ ≤ B * (p * q) := Nat.mul_le_mul_right (p * q) hrB
    nlinarith
  rw [C_eq_alt B Z (r * p * q) ht hB_lt_t hZt]
  have hfiltB : (r * p * q).divisors.filter (· ≤ B) = r.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨he, _⟩, heB⟩
      refine ⟨?_, hr_pos.ne'⟩
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero ht.ne_zero)
      have hcop_e_pq : Nat.Coprime e (p * q) := by
        apply Nat.Coprime.mul_right
        · refine Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)
          intro hpe
          have := Nat.le_of_dvd he_pos hpe
          omega
        · refine Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr ?_)
          intro hqe
          have := Nat.le_of_dvd he_pos hqe
          omega
      rw [mul_assoc] at he
      exact hcop_e_pq.dvd_of_dvd_mul_right he
    · rintro ⟨he, _⟩
      refine ⟨⟨he.trans ((dvd_mul_right r p).trans (dvd_mul_right _ q)), ht.ne_zero⟩, ?_⟩
      exact le_trans (Nat.le_of_dvd hr_pos he) hrB
  rw [hfiltB]
  have hsumZ : ∑ d ∈ (r * p * q).divisors.filter (· ≤ Z), ((moebius d : ℤ) + FB B d) =
      ∑ u ∈ r.divisors, (2 : ℤ) * (moebius u : ℤ) := by
    have hbij : ∑ d ∈ (r * p * q).divisors.filter (· ≤ Z), ((moebius d : ℤ) + FB B d) =
        ∑ uh ∈ (r.divisors ×ˢ ({1, p, q} : Finset ℕ)).filter (fun x => x.1 * x.2 ≤ Z),
          ((moebius (uh.1 * uh.2) : ℤ) + FB B (uh.1 * uh.2)) := by
      symm
      refine Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
          Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        refine ⟨⟨?_, ht.ne_zero⟩, hx.2⟩
        rw [mul_assoc]
        apply mul_dvd_mul hx.1.1.1
        rcases hx.1.2 with h | h | h <;> rw [h]
        · exact one_dvd _
        · exact dvd_mul_right p q
        · exact dvd_mul_left q p
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
          Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        have hu1 : x₁.1 = Nat.gcd (x₁.1 * x₁.2) r := by
          have hcop1 : Nat.Coprime x₁.2 r := by
            refine Nat.Coprime.symm (hcop_rpq.coprime_dvd_right ?_)
            rcases hx₁.1.2 with h | h | h <;> rw [h]
            · exact one_dvd _
            · exact dvd_mul_right p q
            · exact dvd_mul_left q p
          rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel x₁.1 hcop1, Nat.gcd_eq_left hx₁.1.1.1]
        have hu2 : x₂.1 = Nat.gcd (x₂.1 * x₂.2) r := by
          have hcop2 : Nat.Coprime x₂.2 r := by
            refine Nat.Coprime.symm (hcop_rpq.coprime_dvd_right ?_)
            rcases hx₂.1.2 with h | h | h <;> rw [h]
            · exact one_dvd _
            · exact dvd_mul_right p q
            · exact dvd_mul_left q p
          rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel x₂.1 hcop2, Nat.gcd_eq_left hx₂.1.1.1]
        have h_fst : x₁.1 = x₂.1 := by rw [hu1, hu2, heq]
        have h_pos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hx₁.1.1.1 hr_pos
        have h_snd : x₁.2 = x₂.2 := Nat.mul_left_cancel h_pos (by rw [← h_fst] at heq; exact heq)
        exact Prod.ext h_fst h_snd
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        rcases hd with ⟨⟨hdt, _⟩, hdZ⟩
        rw [mul_assoc] at hdt
        obtain ⟨u', h', hu', hh', heq_d⟩ := Nat.dvd_mul.mp hdt
        have hh_dvd_pq : h' = 1 ∨ h' = p ∨ h' = q := by
          obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hh'
          rcases (Nat.dvd_prime hp).mp ha with ha1 | hap <;>
            rcases (Nat.dvd_prime hq).mp hb with hb1 | hbq
          · left; rw [← hab, ha1, hb1, mul_one]
          · right; right; rw [← hab, ha1, hbq, one_mul]
          · right; left; rw [← hab, hap, hb1, mul_one]
          · exfalso
            have hu'_pos : 0 < u' := Nat.pos_of_dvd_of_pos hu' hr_pos
            have h_pq_eq : h' = p * q := by rw [← hab, hap, hbq]
            have : p * q ≤ u' * (p * q) := Nat.le_mul_of_pos_left _ hu'_pos
            rw [← h_pq_eq, heq_d] at this
            omega
        have hh_in : h' ∈ ({1, p, q} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hh_dvd_pq
        refine ⟨(u', h'), ?_, heq_d⟩
        simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨⟨hu', hr_pos.ne'⟩, hh_in⟩, heq_d ▸ hdZ⟩
    rw [hbij]
    have hterm_uh : ∀ uh ∈ (r.divisors ×ˢ ({1, p, q} : Finset ℕ)).filter (fun x => x.1 * x.2 ≤ Z),
        ((moebius (uh.1 * uh.2) : ℤ) + FB B (uh.1 * uh.2)) =
          if uh.2 = 1 then (2 : ℤ) * (moebius uh.1 : ℤ) else 0 := by
      intro uh huh
      simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
        Finset.mem_insert, Finset.mem_singleton] at huh
      rcases huh with ⟨⟨⟨hur, _⟩, hh_mem⟩, _⟩
      have huh_sf : Squarefree (uh.1 * uh.2) := by
        apply ht.squarefree_of_dvd
        rw [mul_assoc]
        apply mul_dvd_mul hur
        rcases hh_mem with h | h | h <;> rw [h]
        · exact one_dvd _
        · exact dvd_mul_right p q
        · exact dvd_mul_left q p
      have hcop_uh : Nat.Coprime uh.1 uh.2 := by
        refine hcop_rpq.coprime_dvd_left hur |>.coprime_dvd_right ?_
        rcases hh_mem with h | h | h <;> rw [h]
        · exact one_dvd _
        · exact dvd_mul_right p q
        · exact dvd_mul_left q p
      have huB : uh.1 ≤ B := le_trans (Nat.le_of_dvd hr_pos hur) hrB
      have hhB : ∀ s ∈ uh.2.primeFactors, B < s := by
        intro s hs
        rcases hh_mem with h | h | h
        · rw [h] at hs; simp at hs
        · rw [h, hp.primeFactors, Finset.mem_singleton] at hs; subst hs; exact hBp
        · rw [h, hq.primeFactors, Finset.mem_singleton] at hs; subst hs; exact hBq
      rw [FB_coprime_factor huh_sf huB hhB]
      have hmob_mul : (moebius (uh.1 * uh.2) : ℤ) = (moebius uh.1 : ℤ) * (moebius uh.2 : ℤ) := by
        rw [moebius_eq_neg_one_pow_omega huh_sf,
          moebius_eq_neg_one_pow_omega (huh_sf.squarefree_of_dvd (dvd_mul_right _ _)),
          moebius_eq_neg_one_pow_omega (huh_sf.squarefree_of_dvd (dvd_mul_left _ _)),
          omega_mul_of_coprime hcop_uh, pow_add]
      rw [hmob_mul]
      rcases hh_mem with h | h | h <;> rw [h]
      · simp; ring
      · have hmp : (moebius p : ℤ) = -1 := by simp [moebius_apply_prime hp]
        simp [hp.ne_one, hmp]
      · have hmq : (moebius q : ℤ) = -1 := by simp [moebius_apply_prime hq]
        simp [hq.ne_one, hmq]
    rw [Finset.sum_congr rfl hterm_uh, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁.2 = 1 := (Finset.mem_filter.mp hx₁).2
      have h2 : x₂.2 = 1 := (Finset.mem_filter.mp hx₂).2
      exact Prod.ext heq (h1.trans h2.symm)
    · intro u hu
      refine ⟨(u, 1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      have huZ : u * 1 ≤ Z := by
        have := Nat.le_of_dvd hr_pos (Nat.dvd_of_mem_divisors hu)
        omega
      exact ⟨⟨⟨hu, by simp⟩, huZ⟩, by simp⟩
  rw [hsumZ, ← Finset.mul_sum]
  by_cases hr1 : r = 1
  · subst hr1
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
    have hom : omega (1 * p * q) = 2 := by
      rw [one_mul, omega_mul_of_coprime hcop_pq]
      unfold omega
      rw [hp.primeFactors, hq.primeFactors]
      simp
    rw [hom]
    simp
  · rw [sum_moebius_divisors_of_squarefree hr_sf]
    simp [hr1]

/-- **Triple-prime evaluation**: for primes `u < p < q` with `1 ≤ B`, `B ≤ Z`,
`B^2 < Z`, and `Z^2 < u * p * q`, we have
`C B Z (u * p * q) = if B < u ∧ Z < u * p then 2 else 0`. -/
theorem C_triple_primes {B Z u p q : ℕ}
    (hu : Nat.Prime u) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hup : u < p) (hpq : p < q)
    (hB1 : 1 ≤ B) (hBZ : B ≤ Z) (hB2Z : B ^ 2 < Z) (hZt : Z ^ 2 < u * p * q) :
    C B Z (u * p * q) = if B < u ∧ Z < u * p then 2 else 0 := by
  have hcop_up : Nat.Coprime u p := (Nat.coprime_primes hu hp).mpr hup.ne
  have hcop_uq : Nat.Coprime u q := (Nat.coprime_primes hu hq).mpr (lt_trans hup hpq).ne
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have ht_sf : Squarefree (u * p * q) := by
    rw [Nat.squarefree_mul (Nat.Coprime.mul_left hcop_uq hcop_pq)]
    refine ⟨?_, hq.squarefree⟩
    exact (Nat.squarefree_mul hcop_up).mpr ⟨hu.squarefree, hp.squarefree⟩
  split_ifs with h
  · rcases h with ⟨hBu, hZup⟩
    have hZ1 : 1 ≤ Z := by nlinarith
    have hBt : B < u * p * q := by
      have : Z ≤ Z ^ 2 := by nlinarith
      omega
    rw [C_eq_alt B Z (u * p * q) ht_sf hBt hZt]
    have hom3 : omega (u * p * q) = 3 := by
      rw [omega_mul_of_coprime (Nat.Coprime.mul_left hcop_uq hcop_pq),
        omega_mul_of_coprime hcop_up]
      unfold omega
      rw [hu.primeFactors, hp.primeFactors, hq.primeFactors]
      simp
    have hBp : B < p := lt_trans hBu hup
    have hBq : B < q := lt_trans hBp hpq
    have hfiltB : (u * p * q).divisors.filter (· ≤ B) = {1} := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hed, ht0⟩, heB⟩
        by_contra he1
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero ht0)
        obtain ⟨s, hs_prime, hse⟩ := Nat.exists_prime_and_dvd he1
        have hst : s ∣ u * p * q := hse.trans hed
        have hs_in : s = u ∨ s = p ∨ s = q := by
          rcases hs_prime.dvd_mul.mp hst with hup_d | hq_d
          · rcases hs_prime.dvd_mul.mp hup_d with hu_d | hp_d
            · left; exact (Nat.prime_dvd_prime_iff_eq hs_prime hu).mp hu_d
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hs_prime hp).mp hp_d
          · right; right; exact (Nat.prime_dvd_prime_iff_eq hs_prime hq).mp hq_d
        have hs_le : s ≤ e := Nat.le_of_dvd he_pos hse
        rcases hs_in with rfl | rfl | rfl <;> omega
      · rintro rfl
        exact ⟨⟨one_dvd _, ht_sf.ne_zero⟩, hB1⟩
    have hFB_all : ∀ d, d ∣ u * p * q → FB B d = 1 := by
      intro d hd
      unfold FB
      have hfd : d.divisors.filter (· ≤ B) = {1} := by
        ext e
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hed, hd0⟩, heB⟩
          by_contra he1
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero hd0)
          obtain ⟨s, hs_prime, hse⟩ := Nat.exists_prime_and_dvd he1
          have hst : s ∣ u * p * q := hse.trans (hed.trans hd)
          have hs_in : s = u ∨ s = p ∨ s = q := by
            rcases hs_prime.dvd_mul.mp hst with hup_d | hq_d
            · rcases hs_prime.dvd_mul.mp hup_d with hu_d | hp_d
              · left; exact (Nat.prime_dvd_prime_iff_eq hs_prime hu).mp hu_d
              · right; left; exact (Nat.prime_dvd_prime_iff_eq hs_prime hp).mp hp_d
            · right; right; exact (Nat.prime_dvd_prime_iff_eq hs_prime hq).mp hq_d
          have hs_le : s ≤ e := Nat.le_of_dvd he_pos hse
          rcases hs_in with rfl | rfl | rfl <;> omega
        · rintro rfl
          exact ⟨⟨one_dvd _, ne_zero_of_dvd_ne_zero ht_sf.ne_zero hd⟩, hB1⟩
      rw [hfd]
      simp [omega]
    have hsubZ : (u * p * q).divisors.filter (· ≤ Z) ⊆ {1, u, p, q} := by
      intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hd_dvd, _⟩, hdZ⟩
      obtain ⟨ab, c, hab, hc, hd_eq⟩ := Nat.dvd_mul.mp hd_dvd
      obtain ⟨a, b, ha, hb, hab_eq⟩ := Nat.dvd_mul.mp hab
      rcases (Nat.dvd_prime hu).mp ha with ha1 | hau <;>
        rcases (Nat.dvd_prime hp).mp hb with hb1 | hbp <;>
        rcases (Nat.dvd_prime hq).mp hc with hc1 | hcq <;>
        simp only [Finset.mem_insert, Finset.mem_singleton]
      · left; rw [← hd_eq, ← hab_eq, ha1, hb1, hc1, mul_one, mul_one]
      · right; right; right; rw [← hd_eq, ← hab_eq, ha1, hb1, hcq, mul_one, one_mul]
      · right; right; left; rw [← hd_eq, ← hab_eq, ha1, hbp, hc1, one_mul, mul_one]
      · exfalso
        have hdpq : d = p * q := by rw [← hd_eq, ← hab_eq, ha1, hbp, hcq, one_mul]
        have : u * p < p * q := by
          rw [mul_comm p q]
          exact (Nat.mul_lt_mul_right hp.pos).mpr (lt_trans hup hpq)
        omega
      · right; left; rw [← hd_eq, ← hab_eq, hau, hb1, hc1, mul_one, mul_one]
      · exfalso
        have hduq : d = u * q := by rw [← hd_eq, ← hab_eq, hau, hb1, hcq, mul_one]
        have : u * p < u * q := (Nat.mul_lt_mul_left hu.pos).mpr hpq
        omega
      · exfalso
        have hdup : d = u * p := by rw [← hd_eq, ← hab_eq, hau, hbp, hc1, mul_one]
        omega
      · exfalso
        have hdupq : d = u * p * q := by rw [← hd_eq, ← hab_eq, hau, hbp, hcq]
        have : u * p ≤ u * p * q := Nat.le_mul_of_pos_right _ hq.pos
        omega
    have hsumZ : ∑ d ∈ (u * p * q).divisors.filter (· ≤ Z), ((moebius d : ℤ) + FB B d) = 2 := by
      have hterm : ∀ d ∈ (u * p * q).divisors.filter (· ≤ Z),
          ((moebius d : ℤ) + FB B d) = if d = 1 then 2 else 0 := by
        intro d hd
        have hd_dvd : d ∣ u * p * q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
        rw [hFB_all d hd_dvd]
        have hd_sub := hsubZ hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_sub
        rcases hd_sub with rfl | rfl | rfl | rfl
        · simp
        · simp only [hu.ne_one, ↓reduceIte, moebius_apply_prime hu]; norm_num
        · simp only [hp.ne_one, ↓reduceIte, moebius_apply_prime hp]; norm_num
        · simp only [hq.ne_one, ↓reduceIte, moebius_apply_prime hq]; norm_num
      rw [Finset.sum_congr rfl hterm]
      have h1_mem : 1 ∈ (u * p * q).divisors.filter (· ≤ Z) := by
        simp only [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨one_dvd _, ht_sf.ne_zero⟩, hZ1⟩
      simp [h1_mem]
    rw [hom3, hfiltB, hsumZ]
    simp
  · rw [not_and_or] at h
    rcases h with hle | hle
    · by_cases hZup : Z < u * p
      · exact C_eq_zero_of_r_le ht_sf hp hq hpq hB1 hB2Z hZt (not_lt.mp hle) hZup
      · exact C_eq_zero_of_rp_le ht_sf hp hq hpq hBZ hZt (not_lt.mp hZup)
    · exact C_eq_zero_of_rp_le ht_sf hp hq hpq hBZ hZt (not_lt.mp hle)

/-- **Semiprime vanishing**: for primes `p < q` with `1 ≤ B`, `B ≤ Z`,
`B^2 < Z`, and `Z^2 < p * q`, we have `C B Z (p * q) = 0`. -/
theorem C_semiprime {B Z p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hB1 : 1 ≤ B) (hBZ : B ≤ Z) (hB2Z : B ^ 2 < Z) (hZt : Z ^ 2 < p * q) :
    C B Z (p * q) = 0 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have ht_sf : Squarefree (1 * p * q) := by
    rw [one_mul]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hq.squarefree⟩
  by_cases hpZ : 1 * p ≤ Z
  · simpa only [one_mul] using C_eq_zero_of_rp_le ht_sf hp hq hpq hBZ (by simpa using hZt) hpZ
  · simpa only [one_mul] using C_eq_zero_of_r_le ht_sf hp hq hpq hB1 hB2Z (by simpa using hZt) hB1
      (not_le.mp hpZ)

#print axioms C_eq_alt
#print axioms C_eq_zero_of_rp_le
#print axioms C_eq_zero_of_r_le
#print axioms C_triple_primes
#print axioms C_semiprime

end TwinPrimes.BoundedGapSieve.K11MobiusVanishing
