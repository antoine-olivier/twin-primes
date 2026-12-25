import TwinPrimes.SignedSumReduction.SignedSum
import TwinPrimes.SignedSumReduction.PublishedInstances
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Réduction par poids de Selberg `Λ₂` (vague W16)

Extension de `TwinPrimes.SignedSumReduction.SignedSum` et `TwinPrimes.SignedSumReduction.PublishedInstances` :
* Définition de `Lambda2`, `SLam2`, `alpha`, `SWc`, `HSLam2`, `HSWc`.
* Identités algébriques exactes : `Lambda2_prime`, `Lambda2_semiprime`, `Lambda2_triprime`.
  **Portée de l'annulation** : `Lambda2_triprime` ne vaut que pour un produit de **trois premiers
  deux à deux distincts**. L'ensemble `C3 u x` (non premier, `Ω` impair) contient aussi des
  composés impairs à facteur répété, par exemple `45 = 3² · 5` avec
  `Λ₂(45) = 2 log 3 log 5 ≠ 0` : `Λ₂` n'est donc **pas** nul identiquement sur `C3`. Ces termes
  sont rangés dans l'ensemble `bad` de `SLam2_lower_bound` (non sans-carré, majoré par
  `bad2_le_eps_Pi2`, soit `o(Π₂)`), et non annulés.
* Minoration quadratique élémentaire `two_mul_ge_alpha`.
* Décomposition directe sur `sifted u x` (prouvant directement `o(Π₂)` pour `p < x / (log x)³`
  et pour les non sans-carré) et théorème abstrait `twin_primes_of_Lambda2_hypotheses`.
* Instance Lichtman `u = 3,99` (`twin_primes_of_Lichtman_Lambda2_bound`) avec `log_298_100_lb`.
* Théorème `twin_primes_of_Wc_bound` éliminant algébriquement `HC3` et `I3`.

@domain SignedSumReduction
@role selberg-lambda2-reduction
@status conditional
@requires SignedSum, PublishedInstances
@provides Lambda2, SLam2, alpha, SWc, HSLam2, HSWc, Lambda2_prime, Lambda2_semiprime
@combines-with Definition, SignedSum, PublishedInstances
-/

open Filter

namespace TwinSp

noncomputable section

/-- Poids de Selberg `Λ₂(n) = Σ_{d ∣ n} μ(d) (log (n / d))²`. -/
def Lambda2 (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2

/-- Somme pondérée `S_{Λ₂}(u, x) = Σ_{p ∈ sifted u x} λ(p+2) Λ₂(p+2) / (log x)²`. -/
def SLam2 (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, lam (p + 2) * Lambda2 (p + 2) / (Real.log x) ^ 2

/-- Coefficient `α(u) = 2 (u - 1) / u²`. -/
def alpha (u : ℝ) : ℝ := 2 * (u - 1) / u ^ 2

/-- Combinaison dont la borne n'utilise pas le comptage `C₃` (aucune hypothèse `HC3`) : `SWc(u, x) = SLam2(u, x) - (α(u) / 2) * Sp(u, x)`. -/
def SWc (u : ℝ) (x : ℕ) : ℝ :=
  SLam2 u x - (alpha u / 2) * Sp u x

/-- Hypothèse `HSLam2` : `limsup SLam2(u, x) / Π₂(K, x) ≤ δ`. -/
def HSLam2 (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SLam2 u x ≤ (δ + ε) * Pi2 K x

/-- Hypothèse `HSWc` : `limsup SWc(u, x) / Π₂(K, x) ≤ δ`. -/
def HSWc (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SWc u x ≤ (δ + ε) * Pi2 K x

/-! ## Identités algébriques exactes sur `Λ₂` -/

private lemma sum_divisors_prime_mul {q n : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ n) (hn : n ≠ 0)
    (f : ℕ → ℝ) :
    ∑ d ∈ (q * n).divisors, f d = ∑ d ∈ n.divisors, f d + ∑ d ∈ n.divisors, f (q * d) := by
  have hdisj : Disjoint n.divisors (n.divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_image] at hd2
    rcases hd2 with ⟨e, _, rfl⟩
    exact hndvd (dvd_trans ⟨e, rfl⟩ (Nat.dvd_of_mem_divisors hd1))
  have heq : (q * n).divisors = n.divisors ∪ n.divisors.image (q * ·) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, _⟩
      by_cases hqd : q ∣ d
      · right
        rcases hqd with ⟨e, rfl⟩
        refine ⟨e, ⟨?_, hn⟩, rfl⟩
        exact Nat.dvd_of_mul_dvd_mul_left hq.pos hdvd
      · left
        refine ⟨?_, hn⟩
        exact (hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_left hdvd
    · rintro (⟨hdvd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hdvd q, mul_ne_zero hq.ne_zero hn⟩
      · exact ⟨mul_dvd_mul_left q he, mul_ne_zero hq.ne_zero hn⟩
  rw [heq, Finset.sum_union hdisj, Finset.sum_image]
  intro a _ b _ hab
  exact mul_left_cancel₀ hq.ne_zero hab

theorem Lambda2_prime {q : ℕ} (hq : q.Prime) :
    Lambda2 q = (Real.log q) ^ 2 := by
  unfold Lambda2
  rw [hq.divisors, Finset.sum_pair hq.ne_one.symm]
  simp [hq.ne_zero]

theorem Lambda2_semiprime {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hne : q₁ ≠ q₂) :
    Lambda2 (q₁ * q₂) = 2 * Real.log q₁ * Real.log q₂ := by
  unfold Lambda2
  have hndvd : ¬ q₁ ∣ q₂ := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h)
  rw [sum_divisors_prime_mul hq1 hndvd hq2.ne_zero]
  rw [hq2.divisors, Finset.sum_pair hq2.ne_one.symm, Finset.sum_pair hq2.ne_one.symm]
  have hcop : q₁.Coprime q₂ := hq1.coprime_iff_not_dvd.mpr hndvd
  have hmu1 : ArithmeticFunction.moebius q₁ = -1 := ArithmeticFunction.moebius_apply_prime hq1
  have hmu2 : ArithmeticFunction.moebius q₂ = -1 := ArithmeticFunction.moebius_apply_prime hq2
  have hmu12 : ArithmeticFunction.moebius (q₁ * q₂) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, hmu1, hmu2]
    ring
  have hd1 : q₁ * q₂ / 1 = q₁ * q₂ := Nat.div_one _
  have hdq2 : q₁ * q₂ / q₂ = q₁ := Nat.mul_div_cancel _ hq2.pos
  have hdq1 : q₁ * q₂ / q₁ = q₂ := Nat.mul_div_cancel_left _ hq1.pos
  have hdq12 : q₁ * q₂ / (q₁ * q₂) = 1 := Nat.div_self (mul_pos hq1.pos hq2.pos)
  simp only [mul_one]
  rw [hd1, hdq2, hdq1, hdq12, ArithmeticFunction.moebius_apply_one, hmu1, hmu2, hmu12]
  have hlog : Real.log (((q₁ * q₂ : ℕ) : ℝ)) = Real.log q₁ + Real.log q₂ := by
    push_cast
    exact Real.log_mul (by exact_mod_cast hq1.ne_zero) (by exact_mod_cast hq2.ne_zero)
  simp only [Nat.cast_one, Real.log_one, Int.cast_one, Int.cast_neg, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, hlog]
  ring

/-- `Λ₂(q₁ q₂ q₃) = 0` pour trois premiers **deux à deux distincts** (hypothèses `h12 h13 h23`
indispensables : `Λ₂(3² · 5) = 2 log 3 log 5 ≠ 0`). Ne s'applique donc pas à tout élément de `C3`. -/
theorem Lambda2_triprime {q₁ q₂ q₃ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    Lambda2 (q₁ * q₂ * q₃) = 0 := by
  unfold Lambda2
  rw [mul_assoc]
  have hndvd23 : ¬ q₂ ∣ q₃ := fun h => h23 ((Nat.prime_dvd_prime_iff_eq hq2 hq3).mp h)
  have hndvd123 : ¬ q₁ ∣ q₂ * q₃ := by
    rw [hq1.dvd_mul]
    rintro (h | h)
    · exact h12 ((Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h)
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hq1 hq3).mp h)
  have h23ne : q₂ * q₃ ≠ 0 := mul_ne_zero hq2.ne_zero hq3.ne_zero
  rw [sum_divisors_prime_mul hq1 hndvd123 h23ne]
  rw [sum_divisors_prime_mul hq2 hndvd23 hq3.ne_zero]
  rw [sum_divisors_prime_mul hq2 hndvd23 hq3.ne_zero]
  rw [hq3.divisors, Finset.sum_pair hq3.ne_one.symm, Finset.sum_pair hq3.ne_one.symm,
      Finset.sum_pair hq3.ne_one.symm, Finset.sum_pair hq3.ne_one.symm]
  have hcop12 : q₁.Coprime q₂ :=
    hq1.coprime_iff_not_dvd.mpr (fun h => h12 ((Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h))
  have hcop13 : q₁.Coprime q₃ :=
    hq1.coprime_iff_not_dvd.mpr (fun h => h13 ((Nat.prime_dvd_prime_iff_eq hq1 hq3).mp h))
  have hcop23 : q₂.Coprime q₃ := hq2.coprime_iff_not_dvd.mpr hndvd23
  have hcop123 : q₁.Coprime (q₂ * q₃) := hcop12.mul_right hcop13
  have hmu1 : ArithmeticFunction.moebius q₁ = -1 := ArithmeticFunction.moebius_apply_prime hq1
  have hmu2 : ArithmeticFunction.moebius q₂ = -1 := ArithmeticFunction.moebius_apply_prime hq2
  have hmu3 : ArithmeticFunction.moebius q₃ = -1 := ArithmeticFunction.moebius_apply_prime hq3
  have hmu12 : ArithmeticFunction.moebius (q₁ * q₂) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop12, hmu1, hmu2]; ring
  have hmu13 : ArithmeticFunction.moebius (q₁ * q₃) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop13, hmu1, hmu3]; ring
  have hmu23 : ArithmeticFunction.moebius (q₂ * q₃) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop23, hmu2, hmu3]; ring
  have hmu123 : ArithmeticFunction.moebius (q₁ * (q₂ * q₃)) = -1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop123, hmu1, hmu23]; ring
  have hq1_pos := hq1.pos
  have hq2_pos := hq2.pos
  have hq3_pos := hq3.pos
  have hd1 : q₁ * (q₂ * q₃) / 1 = q₁ * (q₂ * q₃) := Nat.div_one _
  have hdq3 : q₁ * (q₂ * q₃) / q₃ = q₁ * q₂ := by
    rw [← mul_assoc]; exact Nat.mul_div_cancel _ hq3_pos
  have hdq2 : q₁ * (q₂ * q₃) / q₂ = q₁ * q₃ := by
    rw [mul_left_comm]; exact Nat.mul_div_cancel_left _ hq2_pos
  have hdq23 : q₁ * (q₂ * q₃) / (q₂ * q₃) = q₁ := Nat.mul_div_cancel _ (mul_pos hq2_pos hq3_pos)
  have hdq1 : q₁ * (q₂ * q₃) / q₁ = q₂ * q₃ := Nat.mul_div_cancel_left _ hq1_pos
  have hdq13 : q₁ * (q₂ * q₃) / (q₁ * q₃) = q₂ := by
    have e : q₁ * (q₂ * q₃) = (q₁ * q₃) * q₂ := by ring
    rw [e]; exact Nat.mul_div_cancel_left _ (mul_pos hq1_pos hq3_pos)
  have hdq12 : q₁ * (q₂ * q₃) / (q₁ * q₂) = q₃ := by
    rw [← mul_assoc]; exact Nat.mul_div_cancel_left _ (mul_pos hq1_pos hq2_pos)
  have hdq123 : q₁ * (q₂ * q₃) / (q₁ * (q₂ * q₃)) = 1 :=
    Nat.div_self (mul_pos hq1_pos (mul_pos hq2_pos hq3_pos))
  simp only [mul_one]
  rw [hd1, hdq3, hdq2, hdq23, hdq1, hdq13, hdq12, hdq123]
  rw [ArithmeticFunction.moebius_apply_one, hmu1, hmu2, hmu3, hmu12, hmu13, hmu23, hmu123]
  have h1ne : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1.ne_zero
  have h2ne : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq2.ne_zero
  have h3ne : (q₃ : ℝ) ≠ 0 := by exact_mod_cast hq3.ne_zero
  have hl12 : Real.log ((q₁ * q₂ : ℕ) : ℝ) = Real.log q₁ + Real.log q₂ := by
    push_cast; exact Real.log_mul h1ne h2ne
  have hl13 : Real.log ((q₁ * q₃ : ℕ) : ℝ) = Real.log q₁ + Real.log q₃ := by
    push_cast; exact Real.log_mul h1ne h3ne
  have hl23 : Real.log ((q₂ * q₃ : ℕ) : ℝ) = Real.log q₂ + Real.log q₃ := by
    push_cast; exact Real.log_mul h2ne h3ne
  have hl123 : Real.log ((q₁ * (q₂ * q₃) : ℕ) : ℝ) = Real.log q₁ + (Real.log q₂ + Real.log q₃) := by
    push_cast; rw [Real.log_mul h1ne (mul_ne_zero h2ne h3ne), Real.log_mul h2ne h3ne]
  rw [hl12, hl13, hl23, hl123]
  simp only [Nat.cast_one, Real.log_one, Int.cast_one, Int.cast_neg, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  ring

/-! ## Minoration élémentaire de `2 t₁ t₂` -/

theorem two_mul_ge_alpha {u t₁ t₂ δ : ℝ} (hu : 0 < u)
    (ht1 : 1 / u ≤ t₁) (ht2 : 1 / u ≤ t₂) (hs : 1 - δ ≤ t₁ + t₂) :
    alpha u - 2 * δ / u ≤ 2 * t₁ * t₂ := by
  have h1 : 0 ≤ (t₁ - 1 / u) * (t₂ - 1 / u) :=
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2)
  have h2 : 0 ≤ (2 / u) * (t₁ + t₂ - (1 - δ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hs)
  unfold alpha
  have hexp : 2 * t₁ * t₂ - (2 * (u - 1) / u ^ 2 - 2 * δ / u) =
      2 * ((t₁ - 1 / u) * (t₂ - 1 / u)) + (2 / u) * (t₁ + t₂ - (1 - δ)) := by
    field_simp
    ring
  linarith

/-! ## Bornes auxiliaires sur `sifted u x` pour `u ∈ (5/2, 4)` -/

private lemma alpha_le_half {u : ℝ} (hu : u ≠ 0) : alpha u ≤ 1 / 2 := by
  unfold alpha
  have hsq : 0 ≤ (u - 2) ^ 2 := sq_nonneg _
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  rw [div_le_div_iff₀ hu2 (by norm_num)]
  linarith

private lemma alpha_pos {u : ℝ} (hu : 1 < u) : 0 < alpha u := by
  unfold alpha
  positivity

private lemma card_divisors_le_two_pow_cardFactors (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ (ArithmeticFunction.cardFactors n) := by
  rw [Nat.card_divisors hn, ArithmeticFunction.cardFactors_eq_sum_factorization]
  rw [Finsupp.sum, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro p _
  exact Nat.lt_two_pow_self

private lemma list_prod_cast_ge {L : List ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hmem : ∀ q ∈ L, c ≤ (q : ℝ)) :
    c ^ L.length ≤ ((L.prod : ℕ) : ℝ) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    have hq : c ≤ (q : ℝ) := hmem q (by simp)
    have hih : c ^ L.length ≤ ((L.prod : ℕ) : ℝ) := ih (fun r hr => hmem r (by simp [hr]))
    exact mul_le_mul hq hih (pow_nonneg hc _) (le_trans hc hq)

private lemma eventually_rpow_four_div_gt {u : ℝ} (hu0 : 0 < u) (hu4 : u < 4) :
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

private lemma cardFactors_sifted_bounds {u : ℝ} (hu0 : 0 < u) (hu4 : u < 4) :
    ∀ᶠ x : ℕ in atTop, ∀ p ∈ sifted u x,
      1 ≤ ArithmeticFunction.cardFactors (p + 2) ∧ ArithmeticFunction.cardFactors (p + 2) ≤ 3 := by
  filter_upwards [eventually_ge_atTop 2, eventually_rpow_four_div_gt hu0 hu4] with x hx2 hpow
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
        ≤ (((p + 2).primeFactorsList.prod : ℕ) : ℝ) := list_prod_cast_ge hc0 hmem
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

private lemma abs_summand_le_32 {x p : ℕ} (hx : 4 ≤ x) (hpx : p ≤ x)
    (hcf : ArithmeticFunction.cardFactors (p + 2) ≤ 3) :
    |lam (p + 2) * Lambda2 (p + 2) / (Real.log x) ^ 2| ≤ 32 := by
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hlog_sq_pos : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlog_pos
  have hlam : |lam (p + 2)| = 1 := by
    rw [lam_eq]
    split_ifs <;> simp
  rw [abs_div, abs_mul, hlam, one_mul, abs_of_pos hlog_sq_pos, div_le_iff₀ hlog_sq_pos]
  have hp2ne : p + 2 ≠ 0 := by omega
  have hdivcard : (p + 2).divisors.card ≤ 8 := by
    calc (p + 2).divisors.card ≤ 2 ^ ArithmeticFunction.cardFactors (p + 2) :=
          card_divisors_le_two_pow_cardFactors (p + 2) hp2ne
      _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hcf
      _ = 8 := by norm_num
  have hterm : ∀ d ∈ (p + 2).divisors,
      |(ArithmeticFunction.moebius d : ℝ) * (Real.log (((p + 2) / d : ℕ) : ℝ)) ^ 2| ≤
        4 * (Real.log x) ^ 2 := by
    intro d hd
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := d)
      exact_mod_cast h
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdle : d ≤ p + 2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    have hq1 : 1 ≤ (p + 2) / d := Nat.div_pos hdle hdpos
    have hqle : (p + 2) / d ≤ x ^ 2 := by
      calc (p + 2) / d ≤ p + 2 := Nat.div_le_self _ _
        _ ≤ x + 2 := by omega
        _ ≤ x * x := by nlinarith
        _ = x ^ 2 := by ring
    have hlogq0 : 0 ≤ Real.log (((p + 2) / d : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hq1)
    have hlogq_le : Real.log (((p + 2) / d : ℕ) : ℝ) ≤ 2 * Real.log x := by
      calc Real.log (((p + 2) / d : ℕ) : ℝ) ≤ Real.log (((x ^ 2 : ℕ) : ℝ)) := by
            apply Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqle)
        _ = 2 * Real.log x := by push_cast; rw [Real.log_pow]; ring
    have hsq_le : (Real.log (((p + 2) / d : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h1 : (Real.log (((p + 2) / d : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
        sq_le_sq' (by linarith) hlogq_le
      linarith
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log (((p + 2) / d : ℕ) : ℝ)))]
    calc |(ArithmeticFunction.moebius d : ℝ)| * (Real.log (((p + 2) / d : ℕ) : ℝ)) ^ 2
        ≤ 1 * (4 * (Real.log x) ^ 2) := mul_le_mul hmu hsq_le (sq_nonneg _) (by positivity)
      _ = 4 * (Real.log x) ^ 2 := one_mul _
  calc |Lambda2 (p + 2)|
      ≤ ∑ d ∈ (p + 2).divisors,
          |(ArithmeticFunction.moebius d : ℝ) * (Real.log (((p + 2) / d : ℕ) : ℝ)) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (p + 2).divisors, (4 * (Real.log x) ^ 2) := Finset.sum_le_sum hterm
    _ = ((p + 2).divisors.card : ℝ) * (4 * (Real.log x) ^ 2) := by simp
    _ ≤ 8 * (4 * (Real.log x) ^ 2) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hdivcard) (by positivity)
    _ = 32 * (Real.log x) ^ 2 := by ring

private lemma bad1_le_eps_Pi2 {K : ℝ} (hK : 0 < K) (u : ℝ) :
    ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      (((sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3)).card : ℝ) ≤
        ε * Pi2 K x := by
  intro ε hε
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hinv_log : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hrat : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsum : Tendsto (fun x : ℝ => ((Real.log x)⁻¹ + (Real.log x) ^ 2 / x) / (2 * K))
      atTop (nhds 0) := by
    have h0 := (hinv_log.add hrat).div_const (2 * K)
    simpa using h0
  have hev := tendsto_natCast_atTop_atTop.eventually (hsum.eventually (Iio_mem_nhds hε))
  filter_upwards [hev, eventually_ge_atTop 4] with x hxbound hx4
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  set B := (sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3)
  have hsub : B ⊆ Finset.range (Nat.ceil ((x : ℝ) / (Real.log x) ^ 3)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_range]
    exact Nat.lt_ceil.mpr hp.2
  have hcard : (B.card : ℝ) ≤ (x : ℝ) / (Real.log x) ^ 3 + 1 := by
    have hc : B.card ≤ Nat.ceil ((x : ℝ) / (Real.log x) ^ 3) := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have hceil : (Nat.ceil ((x : ℝ) / (Real.log x) ^ 3) : ℝ) < (x : ℝ) / (Real.log x) ^ 3 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [show (B.card : ℝ) ≤ Nat.ceil ((x : ℝ) / (Real.log x) ^ 3) by exact_mod_cast hc]
  have hPi : 0 < Pi2 K x := by unfold Pi2; positivity
  have hquot : ((x : ℝ) / (Real.log x) ^ 3 + 1) / Pi2 K x =
      ((Real.log x)⁻¹ + (Real.log x) ^ 2 / x) / (2 * K) := by
    unfold Pi2
    field_simp
  have hle : ((x : ℝ) / (Real.log x) ^ 3 + 1) ≤ ε * Pi2 K x := by
    rw [← div_le_iff₀ hPi, hquot]
    exact le_of_lt hxbound
  exact le_trans hcard hle

private lemma telescoping_inv_sub (M N : ℕ) (hM : 2 ≤ M) (hMN : M ≤ N) :
    ∑ q ∈ Finset.Ico M N, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) =
      1 / ((M : ℝ) - 1) - 1 / ((N : ℝ) - 1) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast le_trans hM hk
    push_cast
    ring

private lemma sum_inv_sq_Ico_le (M N : ℕ) (hM : 2 ≤ M) :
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
    · rw [telescoping_inv_sub M N hM hMN]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_trans hM hMN
      have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := by positivity
      linarith
    · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hMN), Finset.sum_empty]
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hMm1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
      positivity
  have hMm1 : 1 / ((M : ℝ) - 1) ≤ 2 / (M : ℝ) := by
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  exact le_trans (le_trans hle htele) hMm1

private lemma bad2_le_eps_Pi2 {K : ℝ} (hK : 0 < K) {u : ℝ} (hu : 0 < u) :
    ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      (((sifted u x).filter (fun p => ¬ Squarefree (p + 2))).card : ℝ) ≤ ε * Pi2 K x := by
  intro ε hε
  have hr : 0 < 1 / (2 * u) := by positivity
  have hlog_o := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hlog_sq : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ (1 / u)) atTop (nhds 0) := by
    have h2 := hlog_o.pow 2
    have hcongr : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / (2 * u))) ^ 2) atTop (nhds 0) := by
      simpa using h2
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
    have hqR : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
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
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    have h4 := sum_inv_sq_Ico_le M (x + 3) hM2
    have h5 : 2 / (M : ℝ) ≤ 2 / (x : ℝ) ^ (1 / u) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hMx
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
    unfold Pi2
    field_simp
  rw [← div_le_iff₀ hPi]
  calc (B.card : ℝ) / Pi2 K x
      ≤ (2 * ((x : ℝ) + 2) / (x : ℝ) ^ (1 / u)) / Pi2 K x :=
        div_le_div_of_nonneg_right hB_le hPi.le
    _ = (((x : ℝ) + 2) / (x : ℝ)) * ((Real.log x) ^ 2 / (x : ℝ) ^ (1 / u)) / K := hquot
    _ ≤ ε := le_of_lt hxbound

private lemma eventually_log_add_two_div_log_sq_le :
    ∀ δ > 0, ∀ᶠ x : ℕ in atTop, (Real.log ((x : ℝ) + 2) / Real.log x) ^ 2 ≤ 1 + δ := by
  intro δ hδ
  have h1 : Tendsto (fun x : ℝ => Real.log (1 + 2 / x) / Real.log x) atTop (nhds 0) := by
    have hnum : Tendsto (fun x : ℝ => Real.log (1 + 2 / x)) atTop (nhds (Real.log (1 + 0))) := by
      apply (Real.continuousAt_log (by norm_num)).tendsto.comp
      exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using hnum.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun x : ℝ => (1 + Real.log (1 + 2 / x) / Real.log x) ^ 2)
      atTop (nhds 1) := by
    have ht : Tendsto (fun x : ℝ => (1 + Real.log (1 + 2 / x) / Real.log x) ^ 2)
        atTop (nhds ((1 + 0) ^ 2)) := ((tendsto_const_nhds.add h1).pow 2)
    simpa using ht
  have hev := tendsto_natCast_atTop_atTop.eventually
    (h2.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ)))
  filter_upwards [hev, eventually_ge_atTop 4] with x hx hx4
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogpos : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hadd : Real.log ((x : ℝ) + 2) = Real.log x + Real.log (1 + 2 / (x : ℝ)) := by
    have e : (x : ℝ) + 2 = (x : ℝ) * (1 + 2 / (x : ℝ)) := by field_simp
    rw [e, Real.log_mul hxpos.ne' (by positivity)]
  have hdiv : Real.log ((x : ℝ) + 2) / Real.log x = 1 + Real.log (1 + 2 / (x : ℝ)) / Real.log x := by
    rw [hadd]
    field_simp
  rw [hdiv]
  exact le_of_lt hx

private lemma eventually_log_log_div_log_le :
    ∀ δ > 0, ∀ᶠ x : ℕ in atTop, 3 * Real.log (Real.log x) / Real.log x ≤ δ := by
  intro δ hδ
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ => 3 * (Real.log (Real.log x) / Real.log x)) atTop (nhds 0) := by
    have hcomp := (ho.comp Real.tendsto_log_atTop).const_mul 3
    simpa using hcomp
  have hev := tendsto_natCast_atTop_atTop.eventually (h1.eventually (Iio_mem_nhds hδ))
  filter_upwards [hev] with x hx
  have : 3 * Real.log (Real.log x) / Real.log x = 3 * (Real.log (Real.log x) / Real.log x) := by ring
  linarith

private lemma primeFactorsList_eq_two_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (hcf : ArithmeticFunction.cardFactors n = 2) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ n = q₁ * q₂ := by
  have hn0 : n ≠ 0 := by
    intro h
    simp [h] at hcf
  have hnodup : n.primeFactorsList.Nodup := hsq.nodup_primeFactorsList
  rw [ArithmeticFunction.cardFactors_apply] at hcf
  rcases hL : n.primeFactorsList with _ | ⟨q₁, _ | ⟨q₂, _ | _⟩⟩
  · simp [hL] at hcf
  · simp [hL] at hcf
  · have hq1 : q₁.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hq2 : q₂.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hne : q₁ ≠ q₂ := by
      rw [hL] at hnodup
      intro h
      exact (List.nodup_cons.mp hnodup).1 (by simp [h])
    have hprod : n = q₁ * q₂ := by
      calc n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList hn0).symm
        _ = q₁ * q₂ := by rw [hL]; simp
    exact ⟨q₁, q₂, hq1, hq2, hne, hprod⟩
  · simp [hL] at hcf

private lemma primeFactorsList_eq_three_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (hcf : ArithmeticFunction.cardFactors n = 3) :
    ∃ q₁ q₂ q₃ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
      n = q₁ * q₂ * q₃ := by
  have hn0 : n ≠ 0 := by
    intro h
    simp [h] at hcf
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

private lemma good_pointwise_lower_bound {u ε₀ : ℝ} (hu0 : 0 < u) (hu4 : u < 4) (hε₀ : 0 < ε₀) :
    ∀ᶠ x : ℕ in atTop, ∀ p ∈ sifted u x,
      (x : ℝ) / (Real.log x) ^ 3 ≤ (p : ℝ) → Squarefree (p + 2) →
      (if (p + 2).Prime then -(1 + ε₀)
       else if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then 0
       else alpha u - ε₀) ≤
      lam (p + 2) * Lambda2 (p + 2) / (Real.log x) ^ 2 := by
  have hev_log_top := eventually_log_add_two_div_log_sq_le ε₀ hε₀
  have hev_eta := eventually_log_log_div_log_le (u * ε₀ / 2) (by positivity)
  have hev_cf := cardFactors_sifted_bounds hu0 hu4
  have hev_logx := tendsto_natCast_atTop_atTop.eventually
    (Real.tendsto_log_atTop.eventually_gt_atTop 1)
  filter_upwards [hev_log_top, hev_eta, hev_cf, hev_logx, eventually_ge_atTop 4] with
    x hlog_ub heta hcf hlogx1 hx4
  intro p hp hplow hsq
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog_sq_pos : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlog_pos
  have hmem := hp
  simp only [sifted, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hpx, _, hmin⟩
  rcases hcf p hmem with ⟨hcf1, hcf3⟩
  have hcase : ArithmeticFunction.cardFactors (p + 2) = 1 ∨
      ArithmeticFunction.cardFactors (p + 2) = 2 ∨
      ArithmeticFunction.cardFactors (p + 2) = 3 := by omega
  rcases hcase with h1 | h2 | h3
  · -- Ω = 1 : p + 2 premier
    have hp2p : (p + 2).Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h1
    have hlam : lam (p + 2) = -1 := by rw [lam_eq]; simp [h1]
    simp only [hp2p, ↓reduceIte]
    rw [hlam, Lambda2_prime hp2p]
    have hle : ((p + 2 : ℕ) : ℝ) ≤ (x : ℝ) + 2 := by
      have : p ≤ x := Nat.lt_succ_iff.mp hpx
      exact_mod_cast (by omega : p + 2 ≤ x + 2)
    have hp2pos : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := by positivity
    have hp2ge1 : (1 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p + 2)
    have hlogp2_nonneg : 0 ≤ Real.log ((p + 2 : ℕ) : ℝ) := Real.log_nonneg hp2ge1
    have hlogp2_le : Real.log ((p + 2 : ℕ) : ℝ) ≤ Real.log ((x : ℝ) + 2) :=
      Real.log_le_log hp2pos hle
    have hsq_le : (Real.log ((p + 2 : ℕ) : ℝ)) ^ 2 / (Real.log x) ^ 2 ≤
        (Real.log ((x : ℝ) + 2) / Real.log x) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hlogp2_le) hlog_sq_pos.le
    have hneg : -1 * (Real.log ((p + 2 : ℕ) : ℝ)) ^ 2 / (Real.log x) ^ 2 =
        -((Real.log ((p + 2 : ℕ) : ℝ)) ^ 2 / (Real.log x) ^ 2) := by ring
    rw [hneg]
    linarith
  · -- Ω = 2 : p + 2 = q₁ * q₂ sans carré
    rcases primeFactorsList_eq_two_of_squarefree hsq h2 with ⟨q₁, q₂, hq1, hq2, hne, hprod⟩
    have hnotp : ¬ (p + 2).Prime := by
      rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]
      omega
    have hneven : ¬ Odd (ArithmeticFunction.cardFactors (p + 2)) := by
      rw [h2]; decide
    simp only [hnotp, hneven, and_false, ↓reduceIte]
    have hlam : lam (p + 2) = 1 := by rw [lam_eq]; simp [hneven]
    rw [hlam, one_mul, hprod, Lambda2_semiprime hq1 hq2 hne]
    set t₁ : ℝ := Real.log q₁ / Real.log x
    set t₂ : ℝ := Real.log q₂ / Real.log x
    have ht1 : 1 / u ≤ t₁ := by
      have hqd : q₁ ∣ p + 2 := by rw [hprod]; exact dvd_mul_right _ _
      have hmf : (p + 2).minFac ≤ q₁ := Nat.minFac_le_of_dvd hq1.two_le hqd
      have hq1_rpow : (x : ℝ) ^ (1 / u) ≤ (q₁ : ℝ) := le_trans hmin (by exact_mod_cast hmf)
      have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hlogq1 : Real.log ((x : ℝ) ^ (1 / u)) ≤ Real.log (q₁ : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hq1_rpow
      rw [Real.log_rpow hxpos] at hlogq1
      calc 1 / u = (1 / u * Real.log x) / Real.log x := by field_simp
        _ ≤ Real.log (q₁ : ℝ) / Real.log x := div_le_div_of_nonneg_right hlogq1 hlog_pos.le
    have ht2 : 1 / u ≤ t₂ := by
      have hqd : q₂ ∣ p + 2 := by rw [hprod]; exact dvd_mul_left _ _
      have hmf : (p + 2).minFac ≤ q₂ := Nat.minFac_le_of_dvd hq2.two_le hqd
      have hq2_rpow : (x : ℝ) ^ (1 / u) ≤ (q₂ : ℝ) := le_trans hmin (by exact_mod_cast hmf)
      have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hlogq2 : Real.log ((x : ℝ) ^ (1 / u)) ≤ Real.log (q₂ : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hq2_rpow
      rw [Real.log_rpow hxpos] at hlogq2
      calc 1 / u = (1 / u * Real.log x) / Real.log x := by field_simp
        _ ≤ Real.log (q₂ : ℝ) / Real.log x := div_le_div_of_nonneg_right hlogq2 hlog_pos.le
    set η : ℝ := 3 * Real.log (Real.log x) / Real.log x
    have hs : 1 - η ≤ t₁ + t₂ := by
      have h1ne : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1.ne_zero
      have h2ne : (q₂ : ℝ) ≠ 0 := by exact_mod_cast hq2.ne_zero
      have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hdivpos : 0 < (x : ℝ) / (Real.log x) ^ 3 := by positivity
      have hp2_ge : (x : ℝ) / (Real.log x) ^ 3 ≤ ((p + 2 : ℕ) : ℝ) := by
        have : (p : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hlog_sum : Real.log q₁ + Real.log q₂ = Real.log ((p + 2 : ℕ) : ℝ) := by
        rw [← Real.log_mul h1ne h2ne,
            ← show ((q₁ * q₂ : ℕ) : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) by push_cast; rfl, ← hprod]
      have hlog_lb : Real.log ((x : ℝ) / (Real.log x) ^ 3) ≤ Real.log ((p + 2 : ℕ) : ℝ) :=
        Real.log_le_log hdivpos hp2_ge
      rw [Real.log_div hxpos.ne' (by positivity), Real.log_pow] at hlog_lb
      have hsum_eq : t₁ + t₂ = Real.log ((p + 2 : ℕ) : ℝ) / Real.log x := by
        simp only [t₁, t₂, ← add_div, hlog_sum]
      rw [hsum_eq, le_div_iff₀ hlog_pos]
      have h1η : (1 - η) * Real.log x = Real.log x - 3 * Real.log (Real.log x) := by
        simp only [η]; field_simp
      rw [h1η]
      push_cast at hlog_lb ⊢
      linarith
    have h2t := two_mul_ge_alpha hu0 ht1 ht2 hs
    have h2t_eq : 2 * Real.log q₁ * Real.log q₂ / (Real.log x) ^ 2 = 2 * t₁ * t₂ := by
      simp only [t₁, t₂]; ring
    rw [h2t_eq]
    have heta_bound : 2 * η / u ≤ ε₀ := by
      rw [div_le_iff₀ hu0]
      linarith
    linarith
  · -- Ω = 3 : p + 2 = q₁ * q₂ * q₃ sans carré (qᵢ distincts) → Λ₂ = 0.
    -- Le cas Ω = 3 non sans-carré est exclu par `hsq` et traité dans `bad` (`SLam2_lower_bound`).
    rcases primeFactorsList_eq_three_of_squarefree hsq h3 with
      ⟨q₁, q₂, q₃, hq1, hq2, hq3, h12, h13, h23, hprod⟩
    have hnotp : ¬ (p + 2).Prime := by
      rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime]
      omega
    have hodd : Odd (ArithmeticFunction.cardFactors (p + 2)) := by
      rw [h3]; decide
    simp only [hnotp, hodd, not_false_eq_true, and_self, ↓reduceIte]
    rw [hprod, Lambda2_triprime hq1 hq2 hq3 h12 h13 h23]
    simp

private lemma SLam2_lower_bound {K u ε : ℝ} (hK : 0 < K) (hu1 : 1 < u) (hu4 : u < 4)
    (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    ∀ᶠ x : ℕ in atTop,
      (alpha u - ε) * (Npos u x - C3 u x) - (1 + alpha u) * Tw u x - ε * Pi2 K x ≤ SLam2 u x := by
  have hu0 : 0 < u := by linarith
  have hbad1 := bad1_le_eps_Pi2 hK u (ε / 68) (by positivity)
  have hbad2 := bad2_le_eps_Pi2 hK hu0 (ε / 68) (by positivity)
  have hgood := good_pointwise_lower_bound hu0 hu4 hε
  have hcf := cardFactors_sifted_bounds hu0 hu4
  filter_upwards [hbad1, hbad2, hgood, hcf, eventually_ge_atTop 4] with x hb1 hb2 hgp hcfs hx4
  let f : ℕ → ℝ := fun p => lam (p + 2) * Lambda2 (p + 2) / (Real.log x) ^ 2
  let g : ℕ → ℝ := fun p =>
    if (p + 2).Prime then -(1 + ε)
    else if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then 0
    else alpha u - ε
  have hsum_g : ∑ p ∈ sifted u x, g p =
      (alpha u - ε) * (Npos u x - C3 u x) - (1 + alpha u) * Tw u x := by
    have hg_eq : ∀ p : ℕ, g p =
        (alpha u - ε) * (1 - if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then (1 : ℝ) else 0) -
        (1 + alpha u) * (if (p + 2).Prime then (1 : ℝ) else 0) := by
      intro p
      by_cases hp : (p + 2).Prime
      · simp [g, hp]; ring
      · by_cases ho : Odd (ArithmeticFunction.cardFactors (p + 2))
        · simp [g, hp, ho]
        · simp [g, hp, ho]
    calc ∑ p ∈ sifted u x, g p
        = ∑ p ∈ sifted u x,
            ((alpha u - ε) * (1 - if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then (1 : ℝ) else 0) -
             (1 + alpha u) * (if (p + 2).Prime then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl (fun p _ => hg_eq p)
      _ = (alpha u - ε) * (Npos u x - C3 u x) - (1 + alpha u) * Tw u x := by
          unfold Npos C3 Tw
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter]
          simp [Finset.sum_const]
  set bad := (sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3 ∨ ¬ Squarefree (p + 2))
  have hbad_sub : bad ⊆
      (sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3) ∪
      (sifted u x).filter (fun p : ℕ => ¬ Squarefree (p + 2)) := by
    intro p hp
    simp only [bad, Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases hp with ⟨hm, h1 | h2⟩
    · left; exact ⟨hm, h1⟩
    · right; exact ⟨hm, h2⟩
  have hbad_card : (bad.card : ℝ) ≤
      (((sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3)).card : ℝ) +
      (((sifted u x).filter (fun p : ℕ => ¬ Squarefree (p + 2))).card : ℝ) := by
    have hc := le_trans (Finset.card_le_card hbad_sub) (Finset.card_union_le _ _)
    exact_mod_cast hc
  have hα_pos : 0 < alpha u := alpha_pos hu1
  have hα_half : alpha u ≤ 1 / 2 := alpha_le_half hu0.ne'
  have hdiff_le : ∑ p ∈ sifted u x, (g p - f p) ≤ 34 * (bad.card : ℝ) := by
    have hpt : ∀ p ∈ sifted u x, g p - f p ≤ if p ∈ bad then (34 : ℝ) else 0 := by
      intro p hp
      by_cases hpb : p ∈ bad
      · simp only [hpb, ↓reduceIte]
        have hpx : p ≤ x := by
          simp only [sifted, Finset.mem_filter, Finset.mem_range] at hp
          exact Nat.lt_succ_iff.mp hp.1
        have hf_abs : |f p| ≤ 32 := abs_summand_le_32 hx4 hpx (hcfs p hp).2
        have hf_lb : -32 ≤ f p := (abs_le.mp hf_abs).1
        have hg_ub : g p ≤ 1 := by
          dsimp [g]
          split_ifs <;> linarith
        linarith
      · simp only [hpb, ↓reduceIte]
        simp only [bad, Finset.mem_filter, not_and, not_or, not_lt, not_not] at hpb
        have hgood_p := hgp p hp (hpb hp).1 (hpb hp).2
        linarith
    calc ∑ p ∈ sifted u x, (g p - f p)
        ≤ ∑ p ∈ sifted u x, (if p ∈ bad then (34 : ℝ) else 0) := Finset.sum_le_sum hpt
      _ = 34 * (bad.card : ℝ) := by
          rw [← Finset.sum_filter]
          have hbf : (sifted u x).filter (fun p => p ∈ bad) = bad := by
            ext p; simp [bad]
          rw [hbf, Finset.sum_const, nsmul_eq_mul]
          ring
  have hsum_sub : ∑ p ∈ sifted u x, (g p - f p) = ∑ p ∈ sifted u x, g p - SLam2 u x := by
    rw [Finset.sum_sub_distrib]
    rfl
  have hbad_bound : 34 * (bad.card : ℝ) ≤ ε * Pi2 K x := by
    calc 34 * (bad.card : ℝ)
        ≤ 34 * ((ε / 68) * Pi2 K x + (ε / 68) * Pi2 K x) := by linarith
      _ = ε * Pi2 K x := by ring
  linarith

private lemma SWc_lower_bound {K u ε : ℝ} (hK : 0 < K) (hu1 : 1 < u) (hu4 : u < 4)
    (hε : 0 < ε) (_hε1 : ε ≤ 1) :
    ∀ᶠ x : ℕ in atTop,
      (alpha u / 2 - ε) * Npos u x - Tw u x - ε * Pi2 K x ≤ SWc u x := by
  have hu0 : 0 < u := by linarith
  have hbad1 := bad1_le_eps_Pi2 hK u (ε / 70) (by positivity)
  have hbad2 := bad2_le_eps_Pi2 hK hu0 (ε / 70) (by positivity)
  have hgood := good_pointwise_lower_bound hu0 hu4 hε
  have hcf := cardFactors_sifted_bounds hu0 hu4
  filter_upwards [hbad1, hbad2, hgood, hcf, eventually_ge_atTop 4] with x hb1 hb2 hgp hcfs hx4
  let fWc : ℕ → ℝ := fun p =>
    lam (p + 2) * Lambda2 (p + 2) / (Real.log x) ^ 2 - (alpha u / 2) * lam (p + 2)
  let gWc : ℕ → ℝ := fun p =>
    (alpha u / 2 - ε) - (if (p + 2).Prime then (1 : ℝ) else 0)
  have hsum_g : ∑ p ∈ sifted u x, gWc p = (alpha u / 2 - ε) * Npos u x - Tw u x := by
    unfold Npos Tw
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_filter]
    push_cast
    ring
  set bad := (sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3 ∨ ¬ Squarefree (p + 2))
  have hbad_sub : bad ⊆
      (sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3) ∪
      (sifted u x).filter (fun p : ℕ => ¬ Squarefree (p + 2)) := by
    intro p hp
    simp only [bad, Finset.mem_filter, Finset.mem_union] at hp ⊢
    rcases hp with ⟨hm, h1 | h2⟩
    · left; exact ⟨hm, h1⟩
    · right; exact ⟨hm, h2⟩
  have hbad_card : (bad.card : ℝ) ≤
      (((sifted u x).filter (fun p : ℕ => (p : ℝ) < (x : ℝ) / (Real.log x) ^ 3)).card : ℝ) +
      (((sifted u x).filter (fun p : ℕ => ¬ Squarefree (p + 2))).card : ℝ) := by
    have hc := le_trans (Finset.card_le_card hbad_sub) (Finset.card_union_le _ _)
    exact_mod_cast hc
  have hα_pos : 0 < alpha u := alpha_pos hu1
  have hα_half : alpha u ≤ 1 / 2 := alpha_le_half hu0.ne'
  have hdiff_le : ∑ p ∈ sifted u x, (gWc p - fWc p) ≤ 35 * (bad.card : ℝ) := by
    have hpt : ∀ p ∈ sifted u x, gWc p - fWc p ≤ if p ∈ bad then (35 : ℝ) else 0 := by
      intro p hp
      by_cases hpb : p ∈ bad
      · simp only [hpb, ↓reduceIte]
        have hpx : p ≤ x := by
          simp only [sifted, Finset.mem_filter, Finset.mem_range] at hp
          exact Nat.lt_succ_iff.mp hp.1
        have hf_abs : |lam (p + 2) * Lambda2 (p + 2) / (Real.log x) ^ 2| ≤ 32 :=
          abs_summand_le_32 hx4 hpx (hcfs p hp).2
        have hf_lb : -32 ≤ lam (p + 2) * Lambda2 (p + 2) / (Real.log x) ^ 2 :=
          (abs_le.mp hf_abs).1
        have hlam_abs : |lam (p + 2)| = 1 := by
          rw [lam_eq]; split_ifs <;> simp
        have hlam_ub : lam (p + 2) ≤ 1 := (abs_le.mp hlam_abs.le).2
        have hg_ub : gWc p ≤ 1 / 4 := by
          dsimp [gWc]
          split_ifs <;> linarith
        have hfWc_lb : -33 ≤ fWc p := by
          dsimp [fWc]
          nlinarith
        linarith
      · simp only [hpb, ↓reduceIte]
        simp only [bad, Finset.mem_filter, not_and, not_or, not_lt, not_not] at hpb
        have hgood_p := hgp p hp (hpb hp).1 (hpb hp).2
        dsimp [fWc, gWc]
        by_cases hp2 : (p + 2).Prime
        · have hlam : lam (p + 2) = -1 := by
            rw [lam_eq, ArithmeticFunction.cardFactors_apply_prime hp2]
            simp
          simp only [hp2, ↓reduceIte] at hgood_p ⊢
          rw [hlam] at hgood_p ⊢
          linarith
        · by_cases ho : Odd (ArithmeticFunction.cardFactors (p + 2))
          · have hlam : lam (p + 2) = -1 := by rw [lam_eq]; simp [ho]
            simp only [hp2, ho, not_false_eq_true, and_self, ↓reduceIte] at hgood_p ⊢
            rw [hlam] at hgood_p ⊢
            linarith
          · have hlam : lam (p + 2) = 1 := by rw [lam_eq]; simp [ho]
            simp only [hp2, ho, not_false_eq_true, and_false, ↓reduceIte] at hgood_p ⊢
            rw [hlam] at hgood_p ⊢
            linarith
    calc ∑ p ∈ sifted u x, (gWc p - fWc p)
        ≤ ∑ p ∈ sifted u x, (if p ∈ bad then (35 : ℝ) else 0) := Finset.sum_le_sum hpt
      _ = 35 * (bad.card : ℝ) := by
          rw [← Finset.sum_filter]
          have hbf : (sifted u x).filter (fun p => p ∈ bad) = bad := by
            ext p; simp [bad]
          rw [hbf, Finset.sum_const, nsmul_eq_mul]
          ring
  have hsum_sub : ∑ p ∈ sifted u x, (gWc p - fWc p) = ∑ p ∈ sifted u x, gWc p - SWc u x := by
    rw [Finset.sum_sub_distrib]
    unfold SWc SLam2 Sp
    simp only [fWc, Finset.sum_sub_distrib, Finset.mul_sum]
  have hbad_bound : 35 * (bad.card : ℝ) ≤ ε * Pi2 K x := by
    calc 35 * (bad.card : ℝ)
        ≤ 35 * ((ε / 70) * Pi2 K x + (ε / 70) * Pi2 K x) := by linarith
      _ = ε * Pi2 K x := by ring
  linarith

/-! ## Théorèmes principaux (abstrait, Lichtman Λ₂, et Wc sans C₃) -/

private lemma twin_primes_of_Tw_lower_bound {u K c : ℝ} (hK : 0 < K) (hc : 0 < c)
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

private lemma Npos_lower_bound {K u η : ℝ} (hu0 : 0 < u) (hu1 : 5 / 2 < u) (hu2 : u ≤ 7)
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

theorem twin_primes_of_Lambda2_hypotheses
    (K : ℝ) (hK : 0 < K) (u κ δ I : ℝ) (hu1 : 5 / 2 < u) (hu2 : u < 4)
    (hBFI : HBFI K) (hPasc : HPasc K u) (hC3 : HC3 K u κ) (hSLam2 : HSLam2 K u δ)
    (hκ : 0 ≤ κ) (hI : I3 u ≤ I)
    (hnum : δ < alpha u * (Lbound u - κ * I)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hu0 : 0 < u := by linarith
  have hu_gt1 : 1 < u := by linarith
  have hu7 : u ≤ 7 := by linarith
  have hα : 0 < alpha u := alpha_pos hu_gt1
  set m : ℝ := alpha u * (Lbound u - κ * I) - δ with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set A : ℝ := Lbound u - κ * I
  set η : ℝ := m / (16 * alpha u)
  have hη : 0 < η := by positivity
  set ε : ℝ := min (alpha u) (min 1 (m / (8 * (|A| + 3 * η + 1))))
  have hε : 0 < ε := by positivity
  have hε_le_α : ε ≤ alpha u := min_le_left _ _
  have hε_le_1 : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_m : ε ≤ m / (8 * (|A| + 3 * η + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hc : 0 < m / (4 * (1 + alpha u)) := by positivity
  refine twin_primes_of_Tw_lower_bound hK hc (u := u) ?_
  have hN := Npos_lower_bound hu0 hu1 hu7 hBFI hPasc hη
  have hLb := SLam2_lower_bound hK hu_gt1 hu2 hε hε_le_1
  have hm8 : 0 < m / 8 := by positivity
  filter_upwards [hN, hC3 η hη, hSLam2 (m / 8) hm8, hLb] with x hNx hC3x hSLx hLbx
  have hP := Pi2_nonneg hK.le x
  have hκI : κ * I3 u ≤ κ * I := mul_le_mul_of_nonneg_left hI hκ
  have hNC : (A - 3 * η) * Pi2 K x ≤ Npos u x - C3 u x := by
    have : κ * I3 u * Pi2 K x ≤ κ * I * Pi2 K x := mul_le_mul_of_nonneg_right hκI hP
    linarith
  have hαε_nn : 0 ≤ alpha u - ε := sub_nonneg.mpr hε_le_α
  have hmul : (alpha u - ε) * ((A - 3 * η) * Pi2 K x) ≤ (alpha u - ε) * (Npos u x - C3 u x) :=
    mul_le_mul_of_nonneg_left hNC hαε_nn
  have hcoeff : alpha u * A - m / 2 ≤ (alpha u - ε) * (A - 3 * η) := by
    have h1 : 3 * alpha u * η ≤ m / 4 := by
      simp only [η]; field_simp; linarith
    have h2 : ε * (A - 3 * η) ≤ m / 4 := by
      have habs : A - 3 * η ≤ |A| + 3 * η + 1 := by linarith [le_abs_self A]
      calc ε * (A - 3 * η) ≤ ε * (|A| + 3 * η + 1) := mul_le_mul_of_nonneg_left habs hε.le
        _ ≤ (m / (8 * (|A| + 3 * η + 1))) * (|A| + 3 * η + 1) :=
            mul_le_mul_of_nonneg_right hε_le_m (by positivity)
        _ = m / 8 := by field_simp
        _ ≤ m / 4 := by linarith
    have h3 : 0 ≤ 3 * ε * η := by positivity
    nlinarith
  have htw_prod : (m / 4) * Pi2 K x ≤ (1 + alpha u) * Tw u x := by
    have h1 : (alpha u * A - m / 2) * Pi2 K x ≤ (alpha u - ε) * (Npos u x - C3 u x) :=
      le_trans (mul_le_mul_of_nonneg_right hcoeff hP) (by linarith)
    have h2 : ε * Pi2 K x ≤ (m / 8) * Pi2 K x := by
      apply mul_le_mul_of_nonneg_right _ hP
      have h8 : |A| + 3 * η + 1 ≥ 1 := by linarith [abs_nonneg A]
      calc ε ≤ m / (8 * (|A| + 3 * η + 1)) := hε_le_m
        _ ≤ m / 8 := div_le_div_of_nonneg_left hmpos.le (by norm_num) (by linarith)
    have hm_eq : m * Pi2 K x = (alpha u * A - δ) * Pi2 K x := by rw [hm]
    linarith
  have htw : (m / (4 * (1 + alpha u))) * Pi2 K x ≤ Tw u x := by
    have h1a : 0 < 1 + alpha u := by linarith
    have heq : (m / (4 * (1 + alpha u))) * Pi2 K x * (1 + alpha u) = (m / 4) * Pi2 K x := by
      field_simp
    nlinarith
  exact htw

lemma log_298_100_lb : (10919232 / 10000000 : ℝ) ≤ Real.log (298 / 100) := by
  have h := log_ratio_lb (99 / 199) (by norm_num) (by norm_num) 12
  have e : ((1 + 99 / 199 : ℝ) / (1 - 99 / 199)) = 298 / 100 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- **Instance Lichtman `Λ₂` (u = 3,99, κ = 3,36448, δ = 0,214712).** -/
theorem twin_primes_of_Lichtman_Lambda2_bound
    (K : ℝ) (hK : 0 < K)
    (hBFI : HBFI K) (hPasc : HPasc K (399 / 100))
    (hC3 : HC3 K (399 / 100) (10514 / 3125))
    (hSLam2 : HSLam2 K (399 / 100) (214712 / 1000000))
    (hI3num : I3 (399 / 100) ≤ 144915 / 1000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_Lambda2_hypotheses K hK (399 / 100) (10514 / 3125)
    (214712 / 1000000) (144915 / 1000000) (by norm_num) (by norm_num)
    hBFI hPasc hC3 hSLam2 (by norm_num) hI3num ?_
  have h1 := log3_lb
  have h2 := log_298_100_lb
  have h3 := log2_ub
  unfold Lbound alpha
  have e : (2 * (399 / 100 : ℝ) - 5) = 298 / 100 := by norm_num
  rw [e]
  norm_num at h1 h2 h3 ⊢
  nlinarith

theorem twin_primes_of_Wc_hypotheses
    (K : ℝ) (hK : 0 < K) (u δ : ℝ) (hu1 : 5 / 2 < u) (hu2 : u < 4)
    (hBFI : HBFI K) (hPasc : HPasc K u) (hSWc : HSWc K u δ)
    (hnum : δ < (alpha u / 2) * Lbound u) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hu0 : 0 < u := by linarith
  have hu_gt1 : 1 < u := by linarith
  have hu7 : u ≤ 7 := by linarith
  have hα : 0 < alpha u := alpha_pos hu_gt1
  set m : ℝ := (alpha u / 2) * Lbound u - δ with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set A : ℝ := Lbound u
  set η : ℝ := m / (8 * alpha u)
  have hη : 0 < η := by positivity
  set ε : ℝ := min (alpha u / 2) (min 1 (m / (8 * (|A| + 2 * η + 1))))
  have hε : 0 < ε := by positivity
  have hε_le_α : ε ≤ alpha u / 2 := min_le_left _ _
  have hε_le_1 : ε ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_m : ε ≤ m / (8 * (|A| + 2 * η + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hc : 0 < m / 4 := by positivity
  refine twin_primes_of_Tw_lower_bound hK hc (u := u) ?_
  have hN := Npos_lower_bound hu0 hu1 hu7 hBFI hPasc hη
  have hLb := SWc_lower_bound hK hu_gt1 hu2 hε hε_le_1
  have hm8 : 0 < m / 8 := by positivity
  filter_upwards [hN, hSWc (m / 8) hm8, hLb] with x hNx hSWx hLbx
  have hP := Pi2_nonneg hK.le x
  have hαε_nn : 0 ≤ alpha u / 2 - ε := sub_nonneg.mpr hε_le_α
  have hmul : (alpha u / 2 - ε) * ((A - 2 * η) * Pi2 K x) ≤ (alpha u / 2 - ε) * Npos u x :=
    mul_le_mul_of_nonneg_left hNx hαε_nn
  have hcoeff : (alpha u / 2) * A - m / 2 ≤ (alpha u / 2 - ε) * (A - 2 * η) := by
    have h1 : alpha u * η ≤ m / 4 := by
      simp only [η]; field_simp; linarith
    have h2 : ε * (A - 2 * η) ≤ m / 4 := by
      have habs : A - 2 * η ≤ |A| + 2 * η + 1 := by linarith [le_abs_self A]
      calc ε * (A - 2 * η) ≤ ε * (|A| + 2 * η + 1) := mul_le_mul_of_nonneg_left habs hε.le
        _ ≤ (m / (8 * (|A| + 2 * η + 1))) * (|A| + 2 * η + 1) :=
            mul_le_mul_of_nonneg_right hε_le_m (by positivity)
        _ = m / 8 := by field_simp
        _ ≤ m / 4 := by linarith
    have h3 : 0 ≤ 2 * ε * η := by positivity
    nlinarith
  have h1 : ((alpha u / 2) * A - m / 2) * Pi2 K x ≤ (alpha u / 2 - ε) * Npos u x :=
    le_trans (mul_le_mul_of_nonneg_right hcoeff hP) (by linarith)
  have h2 : ε * Pi2 K x ≤ (m / 8) * Pi2 K x := by
    apply mul_le_mul_of_nonneg_right _ hP
    have h8 : |A| + 2 * η + 1 ≥ 1 := by linarith [abs_nonneg A]
    calc ε ≤ m / (8 * (|A| + 2 * η + 1)) := hε_le_m
      _ ≤ m / 8 := div_le_div_of_nonneg_left hmpos.le (by norm_num) (by linarith)
  have hm_eq : m * Pi2 K x = ((alpha u / 2) * A - δ) * Pi2 K x := by rw [hm]
  linarith

/-- **Bonus sans `HC3` ni `hI3num` (u = 3,99, δ = 0,1989).** -/
theorem twin_primes_of_Wc_bound
    (K : ℝ) (hK : 0 < K)
    (hBFI : HBFI K) (hPasc : HPasc K (399 / 100))
    (hSWc : HSWc K (399 / 100) (1989 / 10000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_Wc_hypotheses K hK (399 / 100) (1989 / 10000)
    (by norm_num) (by norm_num) hBFI hPasc hSWc ?_
  have h1 := log3_lb
  have h2 := log_298_100_lb
  have h3 := log2_ub
  unfold Lbound alpha
  have e : (2 * (399 / 100 : ℝ) - 5) = 298 / 100 := by norm_num
  rw [e]
  norm_num at h1 h2 h3 ⊢
  nlinarith

end

end TwinSp

#print axioms TwinSp.Lambda2_prime
#print axioms TwinSp.Lambda2_semiprime
#print axioms TwinSp.Lambda2_triprime
#print axioms TwinSp.two_mul_ge_alpha
#print axioms TwinSp.twin_primes_of_Lambda2_hypotheses
#print axioms TwinSp.twin_primes_of_Lichtman_Lambda2_bound
#print axioms TwinSp.twin_primes_of_Wc_hypotheses
#print axioms TwinSp.twin_primes_of_Wc_bound
