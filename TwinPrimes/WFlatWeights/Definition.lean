import TwinPrimes.SignedSumReduction.SignedSum
import TwinPrimes.SignedSumReduction.PublishedInstances
import TwinPrimes.SignedSumReduction.Lambda2

/-!
# Réduction optimale `W_flat` annulant les tri-premiers sans carré de `C₃` (vague W19-S4, résultat `W19-R1`)

Extension de `TwinPrimes.SignedSumReduction.SignedSum`, `TwinPrimes.SignedSumReduction.PublishedInstances` et `TwinPrimes.SignedSumReduction.Lambda2` :
* Définition de `Wflat(n) = 1 + (1/2) ∑_{d ∣ n, d² < n} μ(d)` et `SWflat(u, x)`.
* Identités algébriques exactes sans logarithme ni coupure `p < x / (log x)³` :
  - `Wflat q = 3/2` pour tout premier `q` ;
  - `Wflat (q₁ * q₂) = 1` pour tout semi-premier sans carré `q₁ < q₂` ;
  - `Wflat (q₁ * q₂ * q₃) = 0` pour tout tri-premier sans carré `q₁ q₂ q₃` (premiers distincts,
    équilibré) de `sifted u x` (`u < 4`) ; les éléments de `C₃` à facteur répété (`45 = 3² · 5`)
    ne sont pas annulés et relèvent du terme d'erreur non sans-carré.
* Minoration exacte `SWflat_lower_bound` (erreur `o(Π₂)` provenant uniquement des non sans-carré).
* Théorème abstrait `twin_primes_of_Wflat_hypotheses` et instance Lichtman `u = 3,99`
  `twin_primes_of_Lichtman_Wflat_bound` (`δ = 0,571610`, annulation `CM-1+` abaissée de
  `78,47 %` (`Λ₂`) à `73,91 %`, sans aucun artéfact `W_c`).

@domain WFlatWeights
@role wflat-weight-reduction
@status conditional
@requires SignedSum, PublishedInstances, Lambda2
@provides Wflat, SWflat, HSWflat, Wflat_prime, Wflat_semiprime, Wflat_triprime, twin_primes_of_Wflat_hypotheses, twin_primes_of_Lichtman_Wflat_bound
@combines-with HypersurfaceCeiling, SiegelCharacters, SignedSum, PublishedInstances, Lambda2
-/

open Filter

namespace TwinSp

noncomputable section

/-- Poids plat annulant les tri-premiers sans carré équilibrés de `C₃` : `Wflat(n) = 1 + (1/2) ∑_{d ∣ n, d² < n} μ(d)`. -/
def Wflat (n : ℕ) : ℝ :=
  1 + (1 / 2 : ℝ) * ∑ d ∈ n.divisors.filter (fun d => d * d < n),
    (ArithmeticFunction.moebius d : ℝ)

/-- Somme pondérée `S_{W_flat}(u, x) = ∑_{p ∈ sifted u x} λ(p+2) Wflat(p+2)`. -/
def SWflat (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, lam (p + 2) * Wflat (p + 2)

/-- Hypothèse `HSWflat` : `limsup SWflat(u, x) / Π₂(K, x) ≤ δ`. -/
def HSWflat (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SWflat u x ≤ (δ + ε) * Pi2 K x

/-! ## Identités algébriques exactes sur `Wflat` -/

theorem Wflat_prime {q : ℕ} (hq : q.Prime) : Wflat q = 3 / 2 := by
  unfold Wflat
  have hfilt : q.divisors.filter (fun d => d * d < q) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases hq.eq_one_or_self_of_dvd d hdvd with hd | hd
      · exact hd
      · rw [hd] at hsq
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
    · intro hd; rw [hd]
      exact ⟨⟨one_dvd q, hq.ne_zero⟩, by have := hq.two_le; nlinarith⟩
  rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
  norm_num

theorem Wflat_semiprime {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    Wflat (q₁ * q₂) = 1 := by
  unfold Wflat
  have h1ne : (1 : ℕ) ≠ q₁ := hq1.ne_one.symm
  have hfilt : (q₁ * q₂).divisors.filter (fun d => d * d < q₁ * q₂) = {1, q₁} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases (Nat.dvd_mul.mp hdvd) with ⟨a, b, ha, hb, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd a ha with ha1 | ha2 <;>
      rcases hq2.eq_one_or_self_of_dvd b hb with hb1 | hb2
      · rw [ha1, hb1]; left; norm_num
      · rw [ha1, hb2] at hsq; exfalso; simp only [one_mul] at hsq; nlinarith [hq1.two_le, hq2.two_le]
      · rw [ha2, hb1]; right; norm_num
      · rw [ha2, hb2] at hsq; exfalso; nlinarith [hq1.two_le, hq2.two_le]
    · rintro (hd | hd) <;> rw [hd]
      · refine ⟨⟨one_dvd _, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, ?_⟩
        nlinarith [hq1.two_le, hq2.two_le]
      · refine ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, ?_⟩
        nlinarith [hq1.pos]
  rw [hfilt, Finset.sum_pair h1ne, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hq1]
  norm_num

theorem Wflat_triprime {q₁ q₂ q₃ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂) :
    Wflat (q₁ * q₂ * q₃) = 0 := by
  unfold Wflat
  have hne0 : q₁ * q₂ * q₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  have hfilt : (q₁ * q₂ * q₃).divisors.filter (fun d => d * d < q₁ * q₂ * q₃) =
      {1, q₁, q₂, q₃} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨ab, c, hab, hc, rfl⟩
      rcases Nat.dvd_mul.mp hab with ⟨a, b, ha, hb, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd a ha with ha1 | ha2 <;>
      rcases hq2.eq_one_or_self_of_dvd b hb with hb1 | hb2 <;>
      rcases hq3.eq_one_or_self_of_dvd c hc with hc1 | hc2
      · rw [ha1, hb1, hc1]; left; norm_num
      · rw [ha1, hb1, hc2]; right; right; right; norm_num
      · rw [ha1, hb2, hc1]; right; right; left; norm_num
      · rw [ha1, hb2, hc2] at hsq; exfalso; simp only [one_mul] at hsq
        have hpos : 0 < q₂ * q₃ := mul_pos hq2.pos hq3.pos
        have : q₁ * (q₂ * q₃) < (q₂ * q₃) * (q₂ * q₃) := by nlinarith
        nlinarith
      · rw [ha2, hb1, hc1]; right; left; norm_num
      · rw [ha2, hb1, hc2] at hsq; exfalso; simp only [mul_one] at hsq
        have hpos : 0 < q₁ * q₃ := mul_pos hq1.pos hq3.pos
        have : q₂ * (q₁ * q₃) < (q₁ * q₃) * (q₁ * q₃) := by nlinarith
        nlinarith
      · rw [ha2, hb2, hc1] at hsq; exfalso; simp only [mul_one] at hsq
        have hpos : 0 < q₁ * q₂ := mul_pos hq1.pos hq2.pos
        have : q₃ * (q₁ * q₂) < (q₁ * q₂) * (q₁ * q₂) := by nlinarith
        nlinarith
      · rw [ha2, hb2, hc2] at hsq; exfalso
        have hgt1 : 1 < q₁ * q₂ * q₃ := by nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
        nlinarith
    · rintro (hd | hd | hd | hd) <;> rw [hd]
      · refine ⟨⟨one_dvd _, hne0⟩, ?_⟩
        nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
      · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right q₁ q₂) q₃, hne0⟩, ?_⟩
        nlinarith [hq1.pos]
      · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left q₂ q₁) q₃, hne0⟩, ?_⟩
        nlinarith [hq2.pos]
      · refine ⟨⟨dvd_mul_left q₃ (q₁ * q₂), hne0⟩, ?_⟩
        nlinarith [hq3.pos]
  rw [hfilt]
  have h1q1 : (1 : ℕ) ∉ ({q₁, q₂, q₃} : Finset ℕ) := by
    simp [hq1.ne_one.symm, hq2.ne_one.symm, hq3.ne_one.symm]
  have hq1_23 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp [h12, h13]
  have hq2_3 : q₂ ∉ ({q₃} : Finset ℕ) := by simp [h23]
  rw [Finset.sum_insert h1q1, Finset.sum_insert hq1_23, Finset.sum_insert hq2_3,
      Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hq1,
      ArithmeticFunction.moebius_apply_prime hq2,
      ArithmeticFunction.moebius_apply_prime hq3]
  norm_num

/-! ## Bornes auxiliaires sur `sifted u x` pour `u ∈ (5/2, 4)` -/

private lemma card_divisors_le_two_pow_cf (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ (ArithmeticFunction.cardFactors n) := by
  rw [Nat.card_divisors hn, ArithmeticFunction.cardFactors_eq_sum_factorization]
  rw [Finsupp.sum, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro p _
  exact Nat.lt_two_pow_self

private lemma abs_Wflat_le_5 {n : ℕ} (hn : n ≠ 0)
    (hcf : ArithmeticFunction.cardFactors n ≤ 3) :
    |Wflat n| ≤ 5 := by
  unfold Wflat
  have hdiv : (n.divisors.filter (fun d => d * d < n)).card ≤ 8 := by
    calc (n.divisors.filter (fun d => d * d < n)).card
        ≤ n.divisors.card := Finset.card_filter_le _ _
      _ ≤ 2 ^ ArithmeticFunction.cardFactors n := card_divisors_le_two_pow_cf n hn
      _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hcf
      _ = 8 := by norm_num
  have hsum : |∑ d ∈ n.divisors.filter (fun d => d * d < n),
      (ArithmeticFunction.moebius d : ℝ)| ≤ 8 := by
    calc |∑ d ∈ n.divisors.filter (fun d => d * d < n), (ArithmeticFunction.moebius d : ℝ)|
        ≤ ∑ d ∈ n.divisors.filter (fun d => d * d < n), |(ArithmeticFunction.moebius d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ n.divisors.filter (fun d => d * d < n), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro d _
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ = ((n.divisors.filter (fun d => d * d < n)).card : ℝ) := by simp
      _ ≤ 8 := by exact_mod_cast hdiv
  have habs := abs_add_le (1 : ℝ) ((1 / 2 : ℝ) * ∑ d ∈ n.divisors.filter (fun d => d * d < n),
    (ArithmeticFunction.moebius d : ℝ))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_one] at habs
  linarith

private lemma list_prod_cast_ge' {L : List ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hmem : ∀ q ∈ L, c ≤ (q : ℝ)) :
    c ^ L.length ≤ ((L.prod : ℕ) : ℝ) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    have hq : c ≤ (q : ℝ) := hmem q (by simp)
    have hih : c ^ L.length ≤ ((L.prod : ℕ) : ℝ) := ih (fun r hr => hmem r (by simp [hr]))
    exact mul_le_mul hq hih (pow_nonneg hc _) (le_trans hc hq)

private lemma eventually_rpow_four_div_gt' {u : ℝ} (hu0 : 0 < u) (hu4 : u < 4) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) + 2 < (x : ℝ) ^ (4 / u) := by
  have hexp : 0 < 4 / u - 1 := by
    rw [sub_pos, lt_div_iff₀ hu0]
    linarith
  have hlim : Tendsto (fun x : ℝ => x ^ (4 / u - 1)) atTop atTop :=
    tendsto_rpow_atTop hexp
  have hbig : ∀ᶠ x : ℝ in atTop, 3 ≤ x ^ (4 / u - 1) := hlim.eventually_ge_atTop 3
  have hx1 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x := eventually_ge_atTop 2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hbig.and hx1)] with x ⟨hxpow, hxge2⟩
  have hxpos : (0 : ℝ) < x := by linarith
  have hmul : 3 * (x : ℝ) ≤ (x : ℝ) ^ (4 / u) := by
    calc 3 * (x : ℝ) ≤ (x : ℝ) ^ (4 / u - 1) * (x : ℝ) :=
          mul_le_mul_of_nonneg_right hxpow hxpos.le
      _ = (x : ℝ) ^ (4 / u - 1 + 1) := by
          rw [Real.rpow_add hxpos, Real.rpow_one]
      _ = (x : ℝ) ^ (4 / u) := by ring_nf
  linarith

private lemma cardFactors_sifted_bounds' {u : ℝ} (hu0 : 0 < u) (hu4 : u < 4) :
    ∀ᶠ x : ℕ in atTop, ∀ p ∈ sifted u x,
      1 ≤ ArithmeticFunction.cardFactors (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) ≤ 3 := by
  filter_upwards [eventually_ge_atTop 2, eventually_rpow_four_div_gt' hu0 hu4] with x hx2 hpow
  intro p hp
  simp only [sifted, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hpx, hprime, hmin⟩
  have hp2gt1 : 1 < p + 2 := by have := hprime.two_le; omega
  have hpos : 1 ≤ ArithmeticFunction.cardFactors (p + 2) :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hp2gt1
  refine ⟨hpos, ?_⟩
  rw [ArithmeticFunction.cardFactors_apply]
  by_contra hlt
  have h4le : 4 ≤ (p + 2).primeFactorsList.length := by omega
  have hxge1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hxpos : (0 : ℝ) < x := by linarith
  have hc0 : 0 ≤ (x : ℝ) ^ (1 / u) := Real.rpow_nonneg hxpos.le _
  have hmem : ∀ q ∈ (p + 2).primeFactorsList, (x : ℝ) ^ (1 / u) ≤ (q : ℝ) := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ p + 2 := Nat.dvd_of_mem_primeFactorsList hq
    have hmf : (p + 2).minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le hqd
    exact le_trans hmin (by exact_mod_cast hmf)
  have hprod : ((x : ℝ) ^ (1 / u)) ^ (p + 2).primeFactorsList.length ≤ ((p + 2 : ℕ) : ℝ) := by
    have hp2ne : p + 2 ≠ 0 := by omega
    calc ((x : ℝ) ^ (1 / u)) ^ (p + 2).primeFactorsList.length
        ≤ (((p + 2).primeFactorsList.prod : ℕ) : ℝ) := list_prod_cast_ge' hc0 hmem
      _ = ((p + 2 : ℕ) : ℝ) := by rw [Nat.prod_primeFactorsList hp2ne]
  have hpow_le : (x : ℝ) ^ (4 / u) ≤ ((x : ℝ) ^ (1 / u)) ^ (p + 2).primeFactorsList.length := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hxge1
    have hlen : (4 : ℝ) ≤ ((p + 2).primeFactorsList.length : ℝ) := by exact_mod_cast h4le
    calc 4 / u = 1 / u * 4 := by ring
      _ ≤ 1 / u * ((p + 2).primeFactorsList.length : ℝ) := by
          apply mul_le_mul_of_nonneg_left hlen (by positivity)
  have hpxR : ((p + 2 : ℕ) : ℝ) ≤ (x : ℝ) + 2 := by
    have : p ≤ x := Nat.lt_succ_iff.mp hpx
    exact_mod_cast (by omega : p + 2 ≤ x + 2)
  linarith

private lemma primeFactorsList_eq_two_sqfree {n : ℕ} (hsq : Squarefree n)
    (hcf : ArithmeticFunction.cardFactors n = 2) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ n = q₁ * q₂ := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hcf
  have hnodup : n.primeFactorsList.Nodup := hsq.nodup_primeFactorsList
  rw [ArithmeticFunction.cardFactors_apply] at hcf
  rcases hL : n.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp [hL] at hcf
  · simp [hL] at hcf
  · have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hne : a ≠ b := by
      rw [hL] at hnodup
      intro h; exact (List.nodup_cons.mp hnodup).1 (by simp [h])
    have hprod : n = a * b := by
      calc n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList hn0).symm
        _ = a * b := by rw [hL]; simp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b, ha, hb, hlt, hprod⟩
    · exact ⟨b, a, hb, ha, hgt, by rw [hprod, mul_comm]⟩
  · simp [hL] at hcf

private lemma primeFactorsList_eq_three_sqfree {n : ℕ} (hsq : Squarefree n)
    (hcf : ArithmeticFunction.cardFactors n = 3) :
    ∃ q₁ q₂ q₃ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      n = q₁ * q₂ * q₃ := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hcf
  have hnodup : n.primeFactorsList.Nodup := hsq.nodup_primeFactorsList
  rw [ArithmeticFunction.cardFactors_apply] at hcf
  rcases hL : n.primeFactorsList with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩⟩
  · simp [hL] at hcf
  · simp [hL] at hcf
  · simp [hL] at hcf
  · have hq1 : q₁.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hq2 : q₂.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hq3 : q₃.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    rw [hL] at hnodup
    have h12 : q₁ ≠ q₂ := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
    have h13 : q₁ ≠ q₃ := fun h => (List.nodup_cons.mp hnodup).1 (by simp [h])
    have h23 : q₂ ≠ q₃ := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [h])
    have hprod : n = q₁ * q₂ * q₃ := by
      calc n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList hn0).symm
        _ = q₁ * q₂ * q₃ := by rw [hL]; simp [mul_assoc]
    exact ⟨q₁, q₂, q₃, hq1, hq2, hq3, h12, h13, h23, hprod⟩
  · simp [hL] at hcf

/-- Identité ponctuelle exacte sur tout élément sans carré de `sifted u x` (dès que `x + 2 < x^(4/u)`). -/
private lemma Wflat_pointwise_exact {u : ℝ} (hu0 : 0 < u) (hu4 : u < 4) :
    ∀ᶠ x : ℕ in atTop, ∀ p ∈ sifted u x, Squarefree (p + 2) →
      lam (p + 2) * Wflat (p + 2) =
        (if (p + 2).Prime then -(3 / 2 : ℝ)
         else if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then 0
         else 1) := by
  filter_upwards [eventually_ge_atTop 2, eventually_rpow_four_div_gt' hu0 hu4,
                  cardFactors_sifted_bounds' hu0 hu4] with x hx2 hpow hcf
  intro p hp hsq
  have hmem := hp
  simp only [sifted, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hpx, _, hmin⟩
  rcases hcf p hmem with ⟨hcf1, hcf3⟩
  have hcase : ArithmeticFunction.cardFactors (p + 2) = 1 ∨
      ArithmeticFunction.cardFactors (p + 2) = 2 ∨
      ArithmeticFunction.cardFactors (p + 2) = 3 := by omega
  rcases hcase with h1 | h2 | h3
  · -- Ω = 1 : premier
    have hp2p : (p + 2).Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h1
    have hlam : lam (p + 2) = -1 := by rw [lam_eq]; simp [h1]
    simp only [hp2p, ↓reduceIte]
    rw [hlam, Wflat_prime hp2p]
    norm_num
  · -- Ω = 2 : semi-premier sans carré
    rcases primeFactorsList_eq_two_sqfree hsq h2 with ⟨q₁, q₂, hq1, hq2, hlt, hprod⟩
    have hnotp : ¬ (p + 2).Prime := by
      rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]; omega
    have hneven : ¬ Odd (ArithmeticFunction.cardFactors (p + 2)) := by rw [h2]; decide
    simp only [hnotp, hneven, and_false, ↓reduceIte]
    have hlam : lam (p + 2) = 1 := by rw [lam_eq]; simp [hneven]
    rw [hlam, hprod, Wflat_semiprime hq1 hq2 hlt]
    norm_num
  · -- Ω = 3 : tri-premier sans carré avec qᵢ ≥ x^(1/u) et q₁ q₂ q₃ ≤ x + 2 < x^(4/u)
    rcases primeFactorsList_eq_three_sqfree hsq h3 with
      ⟨q₁, q₂, q₃, hq1, hq2, hq3, h12, h13, h23, hprod⟩
    have hnotp : ¬ (p + 2).Prime := by
      rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]; omega
    have hodd : Odd (ArithmeticFunction.cardFactors (p + 2)) := by rw [h3]; decide
    simp only [hnotp, hodd, not_false_eq_true, and_self, ↓reduceIte]
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hq_ge : ∀ q : ℕ, q.Prime → q ∣ p + 2 → (x : ℝ) ^ (1 / u) ≤ (q : ℝ) := by
      intro q hqp hqd
      exact le_trans hmin (by exact_mod_cast Nat.minFac_le_of_dvd hqp.two_le hqd)
    have hq1_ge : (x : ℝ) ^ (1 / u) ≤ (q₁ : ℝ) :=
      hq_ge q₁ hq1 (by rw [hprod]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have hq2_ge : (x : ℝ) ^ (1 / u) ≤ (q₂ : ℝ) :=
      hq_ge q₂ hq2 (by rw [hprod]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hq3_ge : (x : ℝ) ^ (1 / u) ≤ (q₃ : ℝ) :=
      hq_ge q₃ hq3 (by rw [hprod]; exact dvd_mul_left _ _)
    have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) < (x : ℝ) ^ (4 / u) := by
      have hp2_le : ((p + 2 : ℕ) : ℝ) ≤ (x : ℝ) + 2 := by
        have : p ≤ x := Nat.lt_succ_iff.mp hpx
        exact_mod_cast (by omega : p + 2 ≤ x + 2)
      have hcast : ((p + 2 : ℕ) : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (q₃ : ℝ) := by
        rw [hprod]; push_cast; ring
      linarith
    have hrpow4 : ((x : ℝ) ^ (1 / u)) ^ 4 = (x : ℝ) ^ (4 / u) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      congr 1; ring
    have hrpow_pos : 0 < (x : ℝ) ^ (1 / u) := Real.rpow_pos_of_pos hxpos _
    have hpair_lt : ∀ a b c : ℝ,
        (x : ℝ) ^ (1 / u) ≤ b → (x : ℝ) ^ (1 / u) ≤ c →
        a * b * c < ((x : ℝ) ^ (1 / u)) ^ 4 → a < b * c := by
      intro a b c hb hc hlt4
      have hbc : ((x : ℝ) ^ (1 / u)) ^ 2 ≤ b * c := by nlinarith
      have hbc_pos : 0 < b * c := by nlinarith
      have hsq : ((x : ℝ) ^ (1 / u)) ^ 4 ≤ (b * c) * (b * c) := by nlinarith
      nlinarith
    have hb1 : q₁ < q₂ * q₃ := by
      have hR : (q₁ : ℝ) < (q₂ : ℝ) * (q₃ : ℝ) :=
        hpair_lt q₁ q₂ q₃ hq2_ge hq3_ge (by linarith)
      exact_mod_cast hR
    have hb2 : q₂ < q₁ * q₃ := by
      have hR : (q₂ : ℝ) < (q₁ : ℝ) * (q₃ : ℝ) :=
        hpair_lt q₂ q₁ q₃ hq1_ge hq3_ge (by linarith)
      exact_mod_cast hR
    have hb3 : q₃ < q₁ * q₂ := by
      have hR : (q₃ : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) :=
        hpair_lt q₃ q₁ q₂ hq1_ge hq2_ge (by linarith)
      exact_mod_cast hR
    rw [hprod, Wflat_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3, mul_zero]

private lemma telescoping_inv_sub' (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ q ∈ Finset.Ico M N, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
      1 / ((M : ℝ) - 1) - 1 / ((N : ℝ) - 1) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast le_trans hM hk
    push_cast; ring

private lemma sum_inv_sq_Ico_le' (M N : ℕ) (hM : 2 ≤ M) :
    ∑ q ∈ Finset.Ico M N, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 / (M : ℝ) := by
  have hle : ∑ q ∈ Finset.Ico M N, (1 : ℝ) / (q : ℝ) ^ 2 ≤
      ∑ q ∈ Finset.Ico M N, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
    apply Finset.sum_le_sum
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast le_trans hM hq.1
    have hqpos : (0 : ℝ) < q := by linarith
    have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hsub : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * (q : ℝ)) := by
      field_simp; ring
    rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hqpos) (mul_pos hqm1 hqpos)]
    nlinarith
  have htele : ∑ q ∈ Finset.Ico M N, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) ≤ 1 / ((M : ℝ) - 1) := by
    by_cases hMN : M ≤ N
    · rw [telescoping_inv_sub' M N hM hMN]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_trans hM hMN
      have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hMN), Finset.sum_empty]
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have : (0 : ℝ) < (M : ℝ) - 1 := by linarith
      positivity
  have hMm1 : 1 / ((M : ℝ) - 1) ≤ 2 / (M : ℝ) := by
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  exact le_trans (le_trans hle htele) hMm1

private lemma non_squarefree_le_eps_Pi2 {K : ℝ} (hK : 0 < K) {u : ℝ} (hu : 0 < u) :
    ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      (((sifted u x).filter (fun p => ¬ Squarefree (p + 2))).card : ℝ) ≤ ε * Pi2 K x := by
  intro ε hε
  have hr : 0 < 1 / (2 * u) := by positivity
  have hlog_o := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hlog_sq : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ (1 / u)) atTop (nhds 0) := by
    have hcongr : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / (2 * u))) ^ 2) atTop (nhds 0) := by
      simpa using hlog_o.pow 2
    refine hcongr.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / (2 * u))) 2, ← Real.rpow_mul hx.le]
    ring_nf
  have hratio : Tendsto (fun x : ℝ => (x + 2) / x) atTop (nhds 1) := by
    have hinv : Tendsto (fun x : ℝ => 1 + 2 * x⁻¹) atTop (nhds (1 + 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    refine (by simpa using hinv : Tendsto (fun x : ℝ => 1 + 2 * x⁻¹) atTop (nhds 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  have hlim : Tendsto (fun x : ℝ => ((x + 2) / x) * ((Real.log x) ^ 2 / x ^ (1 / u)) / K)
      atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => ((x + 2) / x) * ((Real.log x) ^ 2 / x ^ (1 / u)) / K)
        atTop (nhds (1 * 0 / K)) :=
      (hratio.mul hlog_sq).div_const K
    simpa using h0
  have hev := tendsto_natCast_atTop_atTop.eventually (hlim.eventually (Iio_mem_nhds hε))
  have hrpow2 : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (1 / u) :=
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (by positivity : 0 < 1 / u)).eventually_ge_atTop 2)
  filter_upwards [hev, hrpow2, eventually_ge_atTop 4] with x hxbound hxp2 hx4
  set B := (sifted u x).filter (fun p => ¬ Squarefree (p + 2))
  set M := Nat.ceil ((x : ℝ) ^ (1 / u))
  have hM2 : 2 ≤ M := by exact_mod_cast le_trans hxp2 (Nat.le_ceil _)
  have hMx : (x : ℝ) ^ (1 / u) ≤ (M : ℝ) := Nat.le_ceil _
  have hsub : B ⊆ (Finset.Ico M (x + 3)).biUnion
      (fun q => (Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)) := by
    intro p hp
    simp only [B, sifted, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hpx, _, hmin⟩, hnsq⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    rcases hnsq with ⟨q, hqp, hqdvd⟩
    have hq_min : (p + 2).minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le (dvd_trans (dvd_mul_left q q) hqdvd)
    have hqM : M ≤ q := Nat.ceil_le.mpr (le_trans hmin (by exact_mod_cast hq_min))
    have hqq_le : q * q ≤ p + 2 := Nat.le_of_dvd (by omega) hqdvd
    have hqx : q < x + 3 := by
      have : q ≤ q * q := Nat.le_mul_self q
      omega
    rw [Finset.mem_biUnion]
    exact ⟨q, Finset.mem_Ico.mpr ⟨hqM, hqx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpx, hqdvd⟩⟩
  have hcard_each : ∀ q ∈ Finset.Ico M (x + 3),
      (((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).card : ℝ) ≤
        ((x : ℝ) + 2) / (q : ℝ) ^ 2 := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hqpos : 0 < q := by omega
    have hqqpos : 0 < q * q := mul_pos hqpos hqpos
    have hinj : Set.InjOn (fun p => (p + 2) / (q * q))
        ((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2) : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have e1 : p₁ + 2 = (p₁ + 2) / (q * q) * (q * q) := (Nat.div_mul_cancel hp₁.2).symm
      have e2 : p₂ + 2 = (p₂ + 2) / (q * q) * (q * q) := (Nat.div_mul_cancel hp₂.2).symm
      dsimp only at heq
      rw [heq] at e1
      omega
    have himg : ((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).image
        (fun p => (p + 2) / (q * q)) ⊆ Finset.Icc 1 ((x + 2) / (q * q)) := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨p, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_Icc]
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hp.2) hqqpos, Nat.div_le_div_right (by omega)⟩
    have hc1 : ((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).card ≤ (x + 2) / (q * q) := by
      calc ((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).card
          = (((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).image
              (fun p => (p + 2) / (q * q))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ((x + 2) / (q * q))).card := Finset.card_le_card himg
        _ = (x + 2) / (q * q) := by simp
    calc (((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).card : ℝ)
        ≤ (((x + 2) / (q * q) : ℕ) : ℝ) := by exact_mod_cast hc1
      _ ≤ ((x + 2 : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := Nat.cast_div_le
      _ = ((x : ℝ) + 2) / (q : ℝ) ^ 2 := by push_cast; ring
  have hB_le : (B.card : ℝ) ≤ 2 * ((x : ℝ) + 2) / (x : ℝ) ^ (1 / u) := by
    have h1 : B.card ≤ ∑ q ∈ Finset.Ico M (x + 3),
        ((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h2 : (B.card : ℝ) ≤ ∑ q ∈ Finset.Ico M (x + 3), ((x : ℝ) + 2) / (q : ℝ) ^ 2 := by
      calc (B.card : ℝ)
          ≤ ∑ q ∈ Finset.Ico M (x + 3),
              (((Finset.range (x + 1)).filter (fun p => q * q ∣ p + 2)).card : ℝ) := by
            exact_mod_cast h1
        _ ≤ ∑ q ∈ Finset.Ico M (x + 3), ((x : ℝ) + 2) / (q : ℝ) ^ 2 :=
            Finset.sum_le_sum hcard_each
    have h3 : ∑ q ∈ Finset.Ico M (x + 3), ((x : ℝ) + 2) / (q : ℝ) ^ 2 =
        ((x : ℝ) + 2) * ∑ q ∈ Finset.Ico M (x + 3), (1 : ℝ) / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
    have h4 := sum_inv_sq_Ico_le' M (x + 3) hM2
    have h5 : 2 / (M : ℝ) ≤ 2 / (x : ℝ) ^ (1 / u) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hMx
    calc (B.card : ℝ)
        ≤ ((x : ℝ) + 2) * (2 / (x : ℝ) ^ (1 / u)) := by
          rw [h3] at h2
          exact le_trans h2 (mul_le_mul_of_nonneg_left (le_trans h4 h5) (by positivity))
      _ = 2 * ((x : ℝ) + 2) / (x : ℝ) ^ (1 / u) := by ring
  have hPi : 0 < Pi2 K x := by
    have : 1 < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
    have : 0 < Real.log x := Real.log_pos this
    unfold Pi2; positivity
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hquot : (2 * ((x : ℝ) + 2) / (x : ℝ) ^ (1 / u)) / Pi2 K x =
      (((x : ℝ) + 2) / (x : ℝ)) * ((Real.log x) ^ 2 / (x : ℝ) ^ (1 / u)) / K := by
    unfold Pi2; field_simp
  rw [← div_le_iff₀ hPi]
  calc (B.card : ℝ) / Pi2 K x
      ≤ (2 * ((x : ℝ) + 2) / (x : ℝ) ^ (1 / u)) / Pi2 K x :=
        div_le_div_of_nonneg_right hB_le hPi.le
    _ = (((x : ℝ) + 2) / (x : ℝ)) * ((Real.log x) ^ 2 / (x : ℝ) ^ (1 / u)) / K := hquot
    _ ≤ ε := le_of_lt hxbound

private lemma SWflat_lower_bound {K u ε : ℝ} (hK : 0 < K) (hu0 : 0 < u) (hu4 : u < 4)
    (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (Npos u x - C3 u x) - (5 / 2 : ℝ) * Tw u x - ε * Pi2 K x ≤ SWflat u x := by
  have hbad := non_squarefree_le_eps_Pi2 hK hu0 (ε / 7) (by positivity)
  have hpt := Wflat_pointwise_exact hu0 hu4
  have hcf := cardFactors_sifted_bounds' hu0 hu4
  filter_upwards [hbad, hpt, hcf] with x hbx hpx hcfs
  let f : ℕ → ℝ := fun p => lam (p + 2) * Wflat (p + 2)
  let g : ℕ → ℝ := fun p =>
    if (p + 2).Prime then -(3 / 2 : ℝ)
    else if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then 0
    else 1
  have hsum_g : ∑ p ∈ sifted u x, g p = (Npos u x - C3 u x) - (5 / 2 : ℝ) * Tw u x := by
    have hg_eq : ∀ p : ℕ, g p =
        (1 - if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then (1 : ℝ) else 0) -
        (5 / 2 : ℝ) * (if (p + 2).Prime then (1 : ℝ) else 0) := by
      intro p
      by_cases hp : (p + 2).Prime
      · simp [g, hp]; norm_num
      · by_cases ho : Odd (ArithmeticFunction.cardFactors (p + 2))
        · simp [g, hp, ho]
        · simp [g, hp, ho]
    calc ∑ p ∈ sifted u x, g p
        = ∑ p ∈ sifted u x,
            ((1 - if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then (1 : ℝ) else 0) -
             (5 / 2 : ℝ) * (if (p + 2).Prime then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl (fun p _ => hg_eq p)
      _ = (Npos u x - C3 u x) - (5 / 2 : ℝ) * Tw u x := by
          unfold Npos C3 Tw
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.card_filter, Finset.card_filter]
          simp [Finset.sum_const]
  set bad := (sifted u x).filter (fun p => ¬ Squarefree (p + 2))
  have hdiff_le : ∑ p ∈ sifted u x, (g p - f p) ≤ 7 * (bad.card : ℝ) := by
    have hpt_diff : ∀ p ∈ sifted u x, g p - f p ≤ if p ∈ bad then (7 : ℝ) else 0 := by
      intro p hp
      by_cases hpb : p ∈ bad
      · simp only [hpb, ↓reduceIte]
        have hlam_abs : |lam (p + 2)| = 1 := by rw [lam_eq]; split_ifs <;> simp
        have hwf_abs : |Wflat (p + 2)| ≤ 5 := abs_Wflat_le_5 (by omega) (hcfs p hp).2
        have hf_abs : |f p| ≤ 5 := by
          dsimp [f]; rw [abs_mul, hlam_abs, one_mul]; exact hwf_abs
        have hf_lb : -5 ≤ f p := (abs_le.mp hf_abs).1
        have hg_ub : g p ≤ 1 := by dsimp [g]; split_ifs <;> norm_num
        linarith
      · simp only [hpb, ↓reduceIte]
        have hsq : Squarefree (p + 2) := by
          simp only [bad, Finset.mem_filter, not_and, not_not] at hpb
          exact hpb hp
        have heq := hpx p hp hsq
        dsimp [f, g]
        linarith
    calc ∑ p ∈ sifted u x, (g p - f p)
        ≤ ∑ p ∈ sifted u x, (if p ∈ bad then (7 : ℝ) else 0) := Finset.sum_le_sum hpt_diff
      _ = 7 * (bad.card : ℝ) := by
          rw [← Finset.sum_filter]
          have hbf : (sifted u x).filter (fun p => p ∈ bad) = bad := by ext p; simp [bad]
          rw [hbf, Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_sub : ∑ p ∈ sifted u x, (g p - f p) = ∑ p ∈ sifted u x, g p - SWflat u x := by
    rw [Finset.sum_sub_distrib]; rfl
  have hbad_bound : 7 * (bad.card : ℝ) ≤ ε * Pi2 K x := by linarith
  linarith

private lemma twin_primes_of_Tw_lb' {u K c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hTw : ∀ᶠ x : ℕ in atTop, c * Pi2 K x ≤ Tw u x) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  intro N
  by_contra hcon
  push Not at hcon
  have hcnt : ∀ x : ℕ, twinCount x ≤ N + 1 := by
    intro x
    unfold twinCount
    calc _ ≤ (Finset.range (N + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          by_contra hc'
          exact hcon p (by omega) hp.2.1 hp.2.2
      _ = N + 1 := Finset.card_range _
  have hlim := (Pi2_tendsto hK).const_mul_atTop hc
  have hbig := hlim.eventually_ge_atTop ((N : ℝ) + 2)
  obtain ⟨x, hx1, hx2⟩ := (hTw.and hbig).exists
  have h3 := Tw_le_twinCount u x
  have h4 := hcnt x
  have h5 : (twinCount x : ℝ) ≤ N + 1 := by exact_mod_cast h4
  linarith

private lemma Npos_lb' {K u η : ℝ} (hu0 : 0 < u) (hu1 : 5 / 2 < u) (hu2 : u ≤ 7)
    (hBFI : HBFI K) (hPasc : HPasc K u) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (Lbound u - 2 * η) * Pi2 K x ≤ Npos u x := by
  have hlogdiv : Real.log (3 / (2 * u - 5)) = Real.log 3 - Real.log (2 * u - 5) :=
    Real.log_div (by norm_num) (by linarith)
  filter_upwards [hBFI η hη, hPasc η hη] with x h1 h2
  have e1 := buchstab_split u hu0 hu2 x
  have hL : Lbound u = 3 / 2 * Real.log 3 - 4 * Real.log 2 + 2 * Real.log (2 * u - 5) := rfl
  rw [hlogdiv] at h2
  rw [hL]
  linarith

/-! ## Théorèmes principaux `W19-R1` (`W_flat`) -/

theorem twin_primes_of_Wflat_hypotheses
    (K : ℝ) (hK : 0 < K) (u κ δ I : ℝ) (hu1 : 5 / 2 < u) (hu2 : u < 4)
    (hBFI : HBFI K) (hPasc : HPasc K u) (hC3 : HC3 K u κ) (hSWflat : HSWflat K u δ)
    (hκ : 0 ≤ κ) (hI : I3 u ≤ I)
    (hnum : δ < Lbound u - κ * I) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hu0 : 0 < u := by linarith
  have hu7 : u ≤ 7 := by linarith
  set m : ℝ := (Lbound u - κ * I) - δ with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  have hc : 0 < m / 10 := by positivity
  refine twin_primes_of_Tw_lb' hK hc (u := u) ?_
  have hN := Npos_lb' hu0 hu1 hu7 hBFI hPasc hη
  have hLb := SWflat_lower_bound hK hu0 hu2 hη
  filter_upwards [hN, hC3 η hη, hSWflat η hη, hLb] with x hNx hC3x hSWx hLbx
  have hP := Pi2_nonneg hK.le x
  have hκI : κ * I3 u * Pi2 K x ≤ κ * I * Pi2 K x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI hκ) hP
  have htw52 : (m / 4) * Pi2 K x ≤ (5 / 2 : ℝ) * Tw u x := by
    have hm_eq : m * Pi2 K x = ((Lbound u - κ * I) - δ) * Pi2 K x := by rw [hm]
    have hη_eq : 5 * η = 5 * m / 8 := by simp only [η]; ring
    nlinarith
  linarith

/-- **Instance Lichtman `W_flat` (u = 3,99, κ = 3,36448, δ = 0,571610).**
Abaisse le seuil d'annulation `CM-1+` de `78,47 %` (`Λ₂`) à `73,91 %` (zéro artéfact `W_c`). -/
theorem twin_primes_of_Lichtman_Wflat_bound
    (K : ℝ) (hK : 0 < K)
    (hBFI : HBFI K) (hPasc : HPasc K (399 / 100))
    (hC3 : HC3 K (399 / 100) (10514 / 3125))
    (hSWflat : HSWflat K (399 / 100) (571610 / 1000000))
    (hI3num : I3 (399 / 100) ≤ 144915 / 1000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_Wflat_hypotheses K hK (399 / 100) (10514 / 3125)
    (571610 / 1000000) (144915 / 1000000) (by norm_num) (by norm_num)
    hBFI hPasc hC3 hSWflat (by norm_num) hI3num ?_
  have h1 := log3_lb
  have h2 := log_298_100_lb
  have h3 := log2_ub
  unfold Lbound
  have e : (2 * (399 / 100 : ℝ) - 5) = 298 / 100 := by norm_num
  rw [e]
  norm_num at h1 h2 h3 ⊢
  linarith

end

end TwinSp

#print axioms TwinSp.Wflat_prime
#print axioms TwinSp.Wflat_semiprime
#print axioms TwinSp.Wflat_triprime
#print axioms TwinSp.twin_primes_of_Wflat_hypotheses
#print axioms TwinSp.twin_primes_of_Lichtman_Wflat_bound
