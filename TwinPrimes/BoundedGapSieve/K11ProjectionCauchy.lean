import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Orthogonal-projection Cauchy–Schwarz bound and Selberg weight norm

Formalizes the two structural lemmas for the orthogonal-projection signed-sum Cauchy bound:

1. **Finite-dimensional orthogonal-projection Cauchy–Schwarz lower bound**:
   for `U = C + F` and any orthogonal projection `P` (idempotent and symmetric),
   `⟪C, K⟫ ≥ ⟪U, K⟫ - ⟪P F, P K⟫ - ‖F - P F‖ * ‖K - P K‖`,
   together with the `P = 0` specialization `⟪C, K⟫ ≥ ⟪U, K⟫ - ‖F‖ * ‖K‖`, and
   the explicit weighted finite-sum version on `E : Finset ℕ`.
2. **Selberg weight identities and norm bound**:
   for `G = ∑_{j ≤ Z, (j, W) = 1} μ(j)^2 / φ(j)` and
   `λ_d = (μ(d) * d / (G * φ(d))) * ∑_{j ≤ Z/d, (j, dW) = 1} μ(j)^2 / φ(j)`:
   - `selbergLambda_one`: `λ_1 = 1` (for `1 ≤ Z`),
   - `abs_selbergLambda_le_one`: `|λ_d| ≤ 1` for all `d`,
   - `selberg_multiple_sum`: `∑_{d ≤ Z, r ∣ d} λ_d / d = μ(r) / (G * φ(r))`,
   - `selberg_diag_identity`: `∑_{d, f} λ_d * λ_f / [d, f] = 1 / G`,
   - `selberg_norm_bound`: `‖F‖^2 ≤ C₁ / G + err` from `‖F‖^2 ≤ C₁ * ∑ λ_d λ_f / [d, f] + err`.

Scope: pure algebraic and Hilbert-space bounds; asymptotic estimates for `G`
and sieve error terms are external.

@domain BoundedGapSieve
@role projection-cauchy-and-selberg-norm
@status proved
@requires none
@provides proj_cauchy_lower, zero_proj_cauchy_lower, weighted_proj_cauchy_lower, selbergLambda_one, abs_selbergLambda_le_one, selberg_multiple_sum, selberg_diag_identity, selberg_norm_bound
@combines-with K11DoubleInversion, K11ClippingMargin, SignedEnergyCauchy
-/

namespace TwinPrimes.BoundedGapSieve.K11ProjectionCauchy

open scoped BigOperators
open ArithmeticFunction

/-! ## 1. Orthogonal-projection Cauchy–Schwarz lower bound -/

/-- Abstract inner-product orthogonal-projection Cauchy–Schwarz lower bound:
if `U = C + F` and `P` is idempotent and symmetric, then
`inner ℝ U K - inner ℝ (P F) (P K) - ‖F - P F‖ * ‖K - P K‖ ≤ inner ℝ C K`. -/
theorem proj_cauchy_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C F K U : H) (hU : U = C + F) (P : H →ₗ[ℝ] H)
    (hP_idem : ∀ x, P (P x) = P x)
    (hP_symm : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) :
    inner ℝ U K - inner ℝ (P F) (P K) - ‖F - P F‖ * ‖K - P K‖ ≤ inner ℝ C K := by
  have h1 : inner ℝ (P F) (K - P K) = 0 := by
    rw [hP_symm, map_sub, hP_idem, sub_self, inner_zero_right]
  have h2 : inner ℝ (F - P F) (P K) = 0 := by
    rw [← hP_symm, map_sub, hP_idem, sub_self, inner_zero_left]
  have hsplit : inner ℝ F K = inner ℝ (P F) (P K) + inner ℝ (F - P F) (K - P K) := by
    have hF : F = P F + (F - P F) := (add_sub_cancel _ _).symm
    have hK : K = P K + (K - P K) := (add_sub_cancel _ _).symm
    calc inner ℝ F K
        = inner ℝ (P F + (F - P F)) (P K + (K - P K)) := by nth_rw 1 [hF, hK]
      _ = inner ℝ (P F) (P K) + inner ℝ (P F) (K - P K) +
          (inner ℝ (F - P F) (P K) + inner ℝ (F - P F) (K - P K)) := by
        rw [inner_add_left, inner_add_right, inner_add_right]
      _ = inner ℝ (P F) (P K) + inner ℝ (F - P F) (K - P K) := by rw [h1, h2]; ring
  have hcs : inner ℝ (F - P F) (K - P K) ≤ ‖F - P F‖ * ‖K - P K‖ :=
    le_trans (le_abs_self _) (abs_real_inner_le_norm (F - P F) (K - P K))
  have hC : inner ℝ C K = inner ℝ U K - inner ℝ F K := by
    have : C = U - F := eq_sub_of_add_eq hU.symm
    rw [this, inner_sub_left]
  linarith

/-- Specialization of `proj_cauchy_lower` to `P = 0`:
`inner ℝ U K - ‖F‖ * ‖K‖ ≤ inner ℝ C K`. -/
theorem zero_proj_cauchy_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C F K U : H) (hU : U = C + F) :
    inner ℝ U K - ‖F‖ * ‖K‖ ≤ inner ℝ C K := by
  have h := proj_cauchy_lower C F K U hU (0 : H →ₗ[ℝ] H) (fun _ => rfl) (fun _ _ => by simp)
  simpa using h

/-- Weighted finite inner product `⟨f, g⟩_w = ∑ t ∈ E, w t * f t * g t`. -/
def weightedInner (E : Finset ℕ) (w : ℕ → ℝ) (f g : ℕ → ℝ) : ℝ :=
  ∑ t ∈ E, w t * f t * g t

/-- Weighted finite squared norm `‖f‖_w^2 = ⟨f, f⟩_w`. -/
def weightedNormSq (E : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  weightedInner E w f f

/-- Weighted finite-sum version of the orthogonal-projection Cauchy–Schwarz bound. -/
theorem weighted_proj_cauchy_lower (E : Finset ℕ) (w C F K U : ℕ → ℝ)
    (hw : ∀ t ∈ E, 0 ≤ w t) (hU : ∀ t ∈ E, U t = C t + F t)
    (P : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))
    (hP_idem : ∀ f t, t ∈ E → P (P f) t = P f t)
    (hP_symm : ∀ f g, weightedInner E w (P f) g = weightedInner E w f (P g)) :
    weightedInner E w U K - weightedInner E w (P F) (P K) -
      Real.sqrt (weightedNormSq E w (F - P F)) *
        Real.sqrt (weightedNormSq E w (K - P K)) ≤
      weightedInner E w C K := by
  have hlin_add : ∀ a b c : ℕ → ℝ,
      weightedInner E w (a + b) c = weightedInner E w a c + weightedInner E w b c := by
    intro a b c
    unfold weightedInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by simp [add_mul, mul_add]
  have hlin_add_r : ∀ a b c : ℕ → ℝ,
      weightedInner E w a (b + c) = weightedInner E w a b + weightedInner E w a c := by
    intro a b c
    unfold weightedInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by simp [mul_add]
  have h1 : weightedInner E w (P F) (K - P K) = 0 := by
    rw [hP_symm]
    unfold weightedInner
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [Pi.sub_apply, map_sub, hP_idem K t ht, sub_self, mul_zero]
  have h2 : weightedInner E w (F - P F) (P K) = 0 := by
    rw [← hP_symm]
    unfold weightedInner
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [Pi.sub_apply, map_sub, hP_idem F t ht, sub_self, mul_zero, zero_mul]
  have hsplit : weightedInner E w F K =
      weightedInner E w (P F) (P K) + weightedInner E w (F - P F) (K - P K) := by
    have hF : F = P F + (F - P F) := (add_sub_cancel _ _).symm
    have hK : K = P K + (K - P K) := (add_sub_cancel _ _).symm
    calc weightedInner E w F K
        = weightedInner E w (P F + (F - P F)) (P K + (K - P K)) := by nth_rw 1 [hF, hK]
      _ = weightedInner E w (P F) (P K) + weightedInner E w (P F) (K - P K) +
          (weightedInner E w (F - P F) (P K) + weightedInner E w (F - P F) (K - P K)) := by
        rw [hlin_add, hlin_add_r, hlin_add_r]
      _ = weightedInner E w (P F) (P K) + weightedInner E w (F - P F) (K - P K) := by
        rw [h1, h2]; ring
  have hcs_sq : (weightedInner E w (F - P F) (K - P K)) ^ 2 ≤
      weightedNormSq E w (F - P F) * weightedNormSq E w (K - P K) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq E
      (fun t => Real.sqrt (w t) * (F - P F) t)
      (fun t => Real.sqrt (w t) * (K - P K) t)
    have hleft : (∑ t ∈ E, (Real.sqrt (w t) * (F - P F) t) * (Real.sqrt (w t) * (K - P K) t)) =
        weightedInner E w (F - P F) (K - P K) := by
      unfold weightedInner
      refine Finset.sum_congr rfl fun t ht => ?_
      have hwt := Real.mul_self_sqrt (hw t ht)
      calc (Real.sqrt (w t) * (F - P F) t) * (Real.sqrt (w t) * (K - P K) t)
          = (Real.sqrt (w t) * Real.sqrt (w t)) * (F - P F) t * (K - P K) t := by ring
        _ = w t * (F - P F) t * (K - P K) t := by rw [hwt]
    have hnormF : (∑ t ∈ E, (Real.sqrt (w t) * (F - P F) t) ^ 2) =
        weightedNormSq E w (F - P F) := by
      unfold weightedNormSq weightedInner
      refine Finset.sum_congr rfl fun t ht => ?_
      have hwt := Real.sq_sqrt (hw t ht)
      calc (Real.sqrt (w t) * (F - P F) t) ^ 2
          = Real.sqrt (w t) ^ 2 * (F - P F) t * (F - P F) t := by ring
        _ = w t * (F - P F) t * (F - P F) t := by rw [hwt]
    have hnormK : (∑ t ∈ E, (Real.sqrt (w t) * (K - P K) t) ^ 2) =
        weightedNormSq E w (K - P K) := by
      unfold weightedNormSq weightedInner
      refine Finset.sum_congr rfl fun t ht => ?_
      have hwt := Real.sq_sqrt (hw t ht)
      calc (Real.sqrt (w t) * (K - P K) t) ^ 2
          = Real.sqrt (w t) ^ 2 * (K - P K) t * (K - P K) t := by ring
        _ = w t * (K - P K) t * (K - P K) t := by rw [hwt]
    rwa [hleft, hnormF, hnormK] at hsq
  have hnnF : 0 ≤ weightedNormSq E w (F - P F) := by
    unfold weightedNormSq weightedInner
    exact Finset.sum_nonneg fun t ht => by
      have hwt := hw t ht
      nlinarith [sq_nonneg ((F - P F) t)]
  have hcs : weightedInner E w (F - P F) (K - P K) ≤
      Real.sqrt (weightedNormSq E w (F - P F)) * Real.sqrt (weightedNormSq E w (K - P K)) := by
    rw [← Real.sqrt_mul hnnF]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hUCF : weightedInner E w U K = weightedInner E w C K + weightedInner E w F K := by
    unfold weightedInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => by rw [hU t ht]; ring
  linarith

/-! ## 2. Selberg sieve weights and exact diagonalization -/

/-- Support of the Selberg weights: squarefree `j ∈ [1, Z]` coprime to `W`. -/
def selbergSupport (W Z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter (fun j => Squarefree j ∧ Nat.Coprime j W)

/-- Inner support for `λ_d`: squarefree `j ∈ [1, Z / d]` coprime to `d * W`. -/
def selbergInnerSupport (W Z d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Z / d)).filter (fun j => Squarefree j ∧ Nat.Coprime j (d * W))

/-- Selberg normalization sum `G = ∑_{j ≤ Z, (j, W) = 1} μ(j)^2 / φ(j)`. -/
noncomputable def selbergG (W Z : ℕ) : ℝ :=
  ∑ j ∈ selbergSupport W Z, (1 : ℝ) / (Nat.totient j : ℝ)

/-- Inner Selberg sum `∑_{j ≤ Z/d, (j, dW) = 1} μ(j)^2 / φ(j)`. -/
noncomputable def selbergInner (W Z d : ℕ) : ℝ :=
  ∑ j ∈ selbergInnerSupport W Z d, (1 : ℝ) / (Nat.totient j : ℝ)

/-- Selberg weights `λ_d`. -/
noncomputable def selbergLambda (W Z d : ℕ) : ℝ :=
  if d ∈ selbergSupport W Z then
    ((moebius d : ℝ) * (d : ℝ) / (selbergG W Z * (Nat.totient d : ℝ))) * selbergInner W Z d
  else 0

/-- Selberg majorant `F(t) = ∑_{d ∣ t} λ_d`. -/
noncomputable def selbergF (W Z t : ℕ) : ℝ :=
  ∑ d ∈ t.divisors, selbergLambda W Z d

lemma one_mem_selbergSupport {W Z : ℕ} (hZ : 1 ≤ Z) : 1 ∈ selbergSupport W Z := by
  simp [selbergSupport, hZ]

lemma selbergG_pos {W Z : ℕ} (hZ : 1 ≤ Z) : 0 < selbergG W Z := by
  unfold selbergG
  have h1 := one_mem_selbergSupport (W := W) hZ
  have hle : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤
      ∑ j ∈ selbergSupport W Z, (1 : ℝ) / (Nat.totient j : ℝ) :=
    Finset.single_le_sum (f := fun j => (1 : ℝ) / (Nat.totient j : ℝ))
      (fun j _ => by positivity) h1
  have hpos : (0 : ℝ) < 1 / (Nat.totient 1 : ℝ) := by norm_num
  exact lt_of_lt_of_le hpos hle

theorem selbergLambda_one {W Z : ℕ} (hZ : 1 ≤ Z) :
    selbergLambda W Z 1 = 1 := by
  unfold selbergLambda
  simp only [one_mem_selbergSupport hZ, ↓reduceIte]
  have hinner : selbergInner W Z 1 = selbergG W Z := by
    unfold selbergInner selbergG selbergInnerSupport selbergSupport
    simp
  have hG : selbergG W Z ≠ 0 := (selbergG_pos hZ).ne'
  rw [hinner]
  simp [hG]

private lemma primeFactors_prod_primes_pc {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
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

private lemma sum_moebius_divisors_real_of_sf {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have hmob : ∀ d ∈ n.divisors, (moebius d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
    intro d hd
    have hdsf : Squarefree d := hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    rw [moebius_apply_of_squarefree hdsf]
    -- `cardFactors d = d.primeFactors.card` for squarefree `d`:
    have hcf : cardFactors d = d.primeFactors.card := by
      clear hn hd
      induction d using Nat.strongRecOn with
      | ind d ih =>
        by_cases hd1 : d = 1
        · subst hd1; simp
        · set p := d.minFac
          have hp : Nat.Prime p := Nat.minFac_prime hd1
          have hpd : p ∣ d := Nat.minFac_dvd d
          set m := d / p
          have hm_mul : p * m = d := Nat.mul_div_cancel' hpd
          have hm0 : m ≠ 0 := right_ne_zero_of_mul (hm_mul ▸ hdsf.ne_zero)
          have hpm_not : ¬ p ∣ m := fun hpm =>
            hp.ne_one (Nat.isUnit_iff.mp (hdsf p (hm_mul ▸ mul_dvd_mul_left p hpm)))
          have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_not
          have hm_sf : Squarefree m := hdsf.squarefree_of_dvd (hm_mul ▸ dvd_mul_left m p)
          have hm_lt : m < d := Nat.div_lt_self (Nat.pos_of_ne_zero hdsf.ne_zero) hp.one_lt
          rw [← hm_mul, ArithmeticFunction.cardFactors_mul hp.ne_zero hm0,
            ArithmeticFunction.cardFactors_apply_prime hp,
            hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
            hp.primeFactors, Finset.card_singleton, ih m hm_lt hm_sf]
    rw [hcf]
    norm_cast
  rw [Finset.sum_congr rfl hmob]
  have hbij : ∑ d ∈ n.divisors, (-1 : ℝ) ^ d.primeFactors.card =
      ∑ T ∈ n.primeFactors.powerset, (-1 : ℝ) ^ T.card := by
    refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne_zero)
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.prod_primeFactors_of_squarefree
        (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁))
      have h2 := Nat.prod_primeFactors_of_squarefree
        (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂))
      rw [← h1, ← h2, heq]
    · intro T hT
      have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, hn.ne_zero⟩, primeFactors_prod_primes_pc hTp⟩
      have hsub : ∏ p ∈ T, p ∣ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset T n.primeFactors (fun p => p) (Finset.mem_powerset.mp hT)
      rwa [Nat.prod_primeFactors_of_squarefree hn] at hsub
  rw [hbij]
  have hprod : ∑ T ∈ n.primeFactors.powerset, (-1 : ℝ) ^ T.card =
      ∏ _p ∈ n.primeFactors, (1 + (-1 : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const]
  rw [hprod, Finset.prod_const]
  norm_num
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hpos : 0 < n.primeFactors.card := by
      rw [Finset.card_pos]
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne_zero⟩⟩
    simp [hn1, zero_pow hpos.ne']

private lemma sum_inv_totient_divisors {d : ℕ} (hd : Squarefree d) :
    ∑ h ∈ d.divisors, (1 : ℝ) / (Nat.totient h : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have htot_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd_pos
  have hsum : (∑ h ∈ d.divisors, (Nat.totient (d / h) : ℝ)) = (d : ℝ) := by
    have hbij : ∑ h ∈ d.divisors, Nat.totient (d / h) = ∑ h ∈ d.divisors, Nat.totient h := by
      refine Finset.sum_bij (fun h _ => d / h) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro h hh
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hh), hd.ne_zero⟩
      · intro h₁ hh₁ h₂ hh₂ heq
        have hd1 := Nat.dvd_of_mem_divisors hh₁
        have hd2 := Nat.dvd_of_mem_divisors hh₂
        have h1 : h₁ * (d / h₁) = h₂ * (d / h₂) := by
          rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
        rw [heq] at h1
        exact Nat.mul_right_cancel (Nat.div_pos (Nat.le_of_dvd hd_pos hd2)
          (Nat.pos_of_mem_divisors hh₂)) h1
      · intro k hk
        refine ⟨d / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hk),
          hd.ne_zero⟩, ?_⟩
        exact Nat.div_div_self (Nat.dvd_of_mem_divisors hk) hd.ne_zero
    have htot := Nat.sum_totient d
    exact_mod_cast hbij.trans htot
  rw [← hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hhd : h ∣ d := Nat.dvd_of_mem_divisors hh
  have hcop : Nat.Coprime h (d / h) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp2 : p * p ∣ d := by
      rw [← Nat.mul_div_cancel' hhd]
      exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))
    exact hp.ne_one (Nat.isUnit_iff.mp (hd p hp2))
  have hmul : Nat.totient d = Nat.totient h * Nat.totient (d / h) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hhd]
    exact Nat.totient_mul hcop
  have hφh_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hh)
  have hφdh_pos : (0 : ℝ) < (Nat.totient (d / h) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr
      (Nat.div_pos (Nat.le_of_dvd hd_pos hhd) (Nat.pos_of_mem_divisors hh))
  have hmul_r : (Nat.totient d : ℝ) = (Nat.totient h : ℝ) * (Nat.totient (d / h) : ℝ) := by
    exact_mod_cast hmul
  rw [hmul_r]
  field_simp

/-- Every Selberg weight satisfies `|λ_d| ≤ 1`. -/
theorem abs_selbergLambda_le_one {W Z d : ℕ} (hZ : 1 ≤ Z) :
    |selbergLambda W Z d| ≤ 1 := by
  unfold selbergLambda
  split_ifs with hd
  · have hd_mem := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd_mem.1).1
    have hd_sf : Squarefree d := hd_mem.2.1
    have hdW : Nat.Coprime d W := hd_mem.2.2
    have hG_pos : 0 < selbergG W Z := selbergG_pos hZ
    have hmob : |(moebius d : ℝ)| = 1 := by
      rw [moebius_apply_of_squarefree hd_sf]
      norm_cast
      simp
    have hinner_nn : 0 ≤ selbergInner W Z d := by
      unfold selbergInner
      exact Finset.sum_nonneg fun _ _ => by positivity
    have hφd_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hd_pos
    have habs : |((moebius d : ℝ) * (d : ℝ) / (selbergG W Z * (Nat.totient d : ℝ))) *
        selbergInner W Z d| =
        ((d : ℝ) / (Nat.totient d : ℝ) * selbergInner W Z d) / selbergG W Z := by
      rw [abs_mul, abs_div, abs_mul, hmob, one_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ selbergG W Z * (Nat.totient d : ℝ)),
        abs_of_nonneg hinner_nn]
      ring
    rw [habs, div_le_one hG_pos]
    rw [← sum_inv_totient_divisors hd_sf]
    unfold selbergInner
    rw [Finset.sum_mul]
    have hdouble : (∑ h ∈ d.divisors, (1 : ℝ) / (Nat.totient h : ℝ) *
        ∑ j ∈ selbergInnerSupport W Z d, (1 : ℝ) / (Nat.totient j : ℝ)) =
        ∑ x ∈ d.divisors ×ˢ selbergInnerSupport W Z d,
          (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_cop : Nat.Coprime j (d * W) := (Finset.mem_filter.mp hj).2.2
      have hhj_cop : Nat.Coprime h j :=
        (hj_cop.coprime_dvd_right (Nat.dvd_of_mem_divisors hh |>.trans (dvd_mul_right d W))).symm
      rw [Nat.totient_mul hhj_cop]
      push_cast
      ring
    rw [hdouble]
    unfold selbergG
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
        ↑(d.divisors ×ˢ selbergInnerSupport W Z d) := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors,
        selbergInnerSupport, Finset.mem_filter] at hx₁ hx₂
      have h1 : x₁.1 = Nat.gcd (x₁.1 * x₁.2) d := by
        have hcop1 : Nat.Coprime x₁.2 d :=
          hx₁.2.2.2.coprime_dvd_right (dvd_mul_right d W)
        rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel x₁.1 hcop1, Nat.gcd_eq_left hx₁.1.1]
      have h2 : x₂.1 = Nat.gcd (x₂.1 * x₂.2) d := by
        have hcop2 : Nat.Coprime x₂.2 d :=
          hx₂.2.2.2.coprime_dvd_right (dvd_mul_right d W)
        rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel x₂.1 hcop2, Nat.gcd_eq_left hx₂.1.1]
      have hf : x₁.1 = x₂.1 := by rw [h1, h2, heq]
      have hpos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hx₁.1.1 hd_pos
      have hsnd : x₁.2 = x₂.2 := Nat.mul_left_cancel hpos (by rw [← hf] at heq; exact heq)
      exact Prod.ext hf hsnd
    have himg : (d.divisors ×ˢ selbergInnerSupport W Z d).image (fun x => x.1 * x.2) ⊆
        selbergSupport W Z := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      simp only [Finset.mem_product, Nat.mem_divisors,
        selbergInnerSupport, Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hhd, _⟩, ⟨⟨hj1, hjZd⟩, hj_sf, hj_dW⟩⟩
      have hh_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hhd hd_pos
      have hh_le : x.1 ≤ d := Nat.le_of_dvd hd_pos hhd
      have hmul_le : x.1 * x.2 ≤ Z := by
        calc x.1 * x.2 ≤ d * (Z / d) := Nat.mul_le_mul hh_le hjZd
          _ ≤ Z := Nat.mul_div_le Z d
      have hcop_hj : Nat.Coprime x.1 x.2 :=
        (hj_dW.coprime_dvd_right (hhd.trans (dvd_mul_right d W))).symm
      have hsf_hj : Squarefree (x.1 * x.2) :=
        (Nat.squarefree_mul hcop_hj).mpr ⟨hd_sf.squarefree_of_dvd hhd, hj_sf⟩
      have hcop_W : Nat.Coprime (x.1 * x.2) W :=
        (hdW.coprime_dvd_left hhd).mul_left (hj_dW.coprime_dvd_right (dvd_mul_left W d))
      simp only [selbergSupport, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hh_pos hj1, hmul_le⟩, hsf_hj, hcop_W⟩
    calc ∑ x ∈ d.divisors ×ˢ selbergInnerSupport W Z d, (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ)
        = ∑ m ∈ (d.divisors ×ˢ selbergInnerSupport W Z d).image (fun x => x.1 * x.2),
            (1 : ℝ) / (Nat.totient m : ℝ) :=
          (Finset.sum_image (f := fun m => (1 : ℝ) / (Nat.totient m : ℝ)) hinj).symm
      _ ≤ ∑ j ∈ selbergSupport W Z, (1 : ℝ) / (Nat.totient j : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg himg ?_
          intro j _ _
          positivity
  · simp

/-- Exact Selberg multiple-sum inversion:
for `r ∈ selbergSupport W Z`, `∑_{d ≤ Z, r ∣ d} λ_d / d = μ(r) / (G * φ(r))`. -/
theorem selberg_multiple_sum {W Z r : ℕ} (hZ : 1 ≤ Z) (hr : r ∈ selbergSupport W Z) :
    ∑ d ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z d / (d : ℝ) =
      (moebius r : ℝ) / (selbergG W Z * (Nat.totient r : ℝ)) := by
  have hr_mem := Finset.mem_filter.mp hr
  have hr_pos : 0 < r := (Finset.mem_Icc.mp hr_mem.1).1
  have hr_sf : Squarefree r := hr_mem.2.1
  have hG_pos : 0 < selbergG W Z := selbergG_pos hZ
  have hterm : ∀ d ∈ (selbergSupport W Z).filter (r ∣ ·),
      selbergLambda W Z d / (d : ℝ) =
        ∑ j ∈ selbergInnerSupport W Z d,
          (moebius d : ℝ) / (selbergG W Z * (Nat.totient (d * j) : ℝ)) := by
    intro d hd
    have hd_supp : d ∈ selbergSupport W Z := (Finset.mem_filter.mp hd).1
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_supp).1).1
    unfold selbergLambda selbergInner
    simp only [hd_supp, ↓reduceIte]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_cop : Nat.Coprime d j :=
      ((Finset.mem_filter.mp hj).2.2.coprime_dvd_right (dvd_mul_right d W)).symm
    rw [Nat.totient_mul hj_cop]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hterm]
  -- Reindex `(d, j)` by `m = d * j` over `m ∈ (selbergSupport W Z).filter (r ∣ ·)`
  set S_dj := ((selbergSupport W Z).filter (r ∣ ·)).sigma (selbergInnerSupport W Z)
  have hsigma :
      (∑ d ∈ (selbergSupport W Z).filter (r ∣ ·),
        ∑ j ∈ selbergInnerSupport W Z d,
          (moebius d : ℝ) / (selbergG W Z * (Nat.totient (d * j) : ℝ))) =
      ∑ x ∈ S_dj, (moebius x.1 : ℝ) / (selbergG W Z * (Nat.totient (x.1 * x.2) : ℝ)) := by
    rw [Finset.sum_sigma']
  rw [hsigma]
  have hgroup :
      (∑ x ∈ S_dj, (moebius x.1 : ℝ) / (selbergG W Z * (Nat.totient (x.1 * x.2) : ℝ))) =
      ∑ m ∈ (selbergSupport W Z).filter (r ∣ ·),
        ∑ u ∈ (m / r).divisors,
          (moebius (r * u) : ℝ) / (selbergG W Z * (Nat.totient m : ℝ)) := by
    -- Biject `S_dj` with `((selbergSupport W Z).filter (r ∣ ·)).sigma (fun m => (m / r).divisors)`
    set T_mu := ((selbergSupport W Z).filter (r ∣ ·)).sigma (fun m => (m / r).divisors)
    have hT_sigma : (∑ m ∈ (selbergSupport W Z).filter (r ∣ ·),
        ∑ u ∈ (m / r).divisors, (moebius (r * u) : ℝ) / (selbergG W Z * (Nat.totient m : ℝ))) =
      ∑ y ∈ T_mu, (moebius (r * y.2) : ℝ) / (selbergG W Z * (Nat.totient y.1 : ℝ)) := by
      unfold T_mu
      rw [Finset.sum_sigma']
    rw [hT_sigma]
    refine Finset.sum_bij (fun x _ => ⟨x.1 * x.2, x.1 / r⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx ⊢
      rcases hx with ⟨hx1, hx2⟩
      have hd_supp := (Finset.mem_filter.mp hx1).1
      have hrd : r ∣ x.1 := (Finset.mem_filter.mp hx1).2
      have hd_mem := Finset.mem_filter.mp hd_supp
      have hd_pos : 0 < x.1 := (Finset.mem_Icc.mp hd_mem.1).1
      have hj_mem := Finset.mem_filter.mp hx2
      have hj_pos : 0 < x.2 := (Finset.mem_Icc.mp hj_mem.1).1
      have hj_le : x.2 ≤ Z / x.1 := (Finset.mem_Icc.mp hj_mem.1).2
      have hmul_le : x.1 * x.2 ≤ Z :=
        (Nat.mul_le_mul_left x.1 hj_le).trans (Nat.mul_div_le Z x.1)
      have hcop_dj : Nat.Coprime x.1 x.2 :=
        (hj_mem.2.2.coprime_dvd_right (dvd_mul_right x.1 W)).symm
      have hm_sf : Squarefree (x.1 * x.2) :=
        (Nat.squarefree_mul hcop_dj).mpr ⟨hd_mem.2.1, hj_mem.2.1⟩
      have hm_W : Nat.Coprime (x.1 * x.2) W :=
        hd_mem.2.2.mul_left (hj_mem.2.2.coprime_dvd_right (dvd_mul_left W x.1))
      have hm_supp : x.1 * x.2 ∈ (selbergSupport W Z).filter (r ∣ ·) := by
        simp only [Finset.mem_filter, selbergSupport, Finset.mem_Icc]
        exact ⟨⟨⟨Nat.mul_pos hd_pos hj_pos, hmul_le⟩, hm_sf, hm_W⟩,
          hrd.trans (dvd_mul_right x.1 x.2)⟩
      refine ⟨hm_supp, ?_⟩
      rw [Nat.mem_divisors]
      have hm_ne : x.1 * x.2 / r ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hd_pos hj_pos)
          (hrd.trans (dvd_mul_right x.1 x.2))) hr_pos).ne'
      refine ⟨?_, hm_ne⟩
      obtain ⟨u, hu⟩ := hrd
      rw [hu, mul_assoc, Nat.mul_div_cancel_left _ hr_pos, Nat.mul_div_cancel_left _ hr_pos]
      exact dvd_mul_right u x.2
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma] at hx₁ hx₂
      have hrd1 : r ∣ x₁.1 := (Finset.mem_filter.mp hx₁.1).2
      have hrd2 : r ∣ x₂.1 := (Finset.mem_filter.mp hx₂.1).2
      have hmul_eq : x₁.1 * x₁.2 = x₂.1 * x₂.2 := congrArg Sigma.fst heq
      have hu_eq : x₁.1 / r = x₂.1 / r := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hd_eq : x₁.1 = x₂.1 := by
        calc x₁.1 = r * (x₁.1 / r) := (Nat.mul_div_cancel' hrd1).symm
          _ = r * (x₂.1 / r) := by rw [hu_eq]
          _ = x₂.1 := Nat.mul_div_cancel' hrd2
      have hd1_pos : 0 < x₁.1 :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁.1).1).1).1
      have hj_eq : x₁.2 = x₂.2 := Nat.mul_left_cancel hd1_pos (by rw [← hd_eq] at hmul_eq; exact hmul_eq)
      ext <;> simp [hd_eq, hj_eq]
    · intro y hy
      rw [Finset.mem_sigma] at hy
      rcases hy with ⟨hy1, hy2⟩
      have hm_supp := (Finset.mem_filter.mp hy1).1
      have hrm : r ∣ y.1 := (Finset.mem_filter.mp hy1).2
      have hm_mem := Finset.mem_filter.mp hm_supp
      have hm_pos : 0 < y.1 := (Finset.mem_Icc.mp hm_mem.1).1
      have hm_le : y.1 ≤ Z := (Finset.mem_Icc.mp hm_mem.1).2
      have hm_sf : Squarefree y.1 := hm_mem.2.1
      have hm_W : Nat.Coprime y.1 W := hm_mem.2.2
      have hu_dvd : y.2 ∣ y.1 / r := Nat.dvd_of_mem_divisors hy2
      have hk_pos : 0 < y.1 / r := Nat.div_pos (Nat.le_of_dvd hm_pos hrm) hr_pos
      have hu_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hu_dvd hk_pos
      set d := r * y.2
      set j := (y.1 / r) / y.2
      have hdj_eq : d * j = y.1 := by
        calc d * j = r * (y.2 * ((y.1 / r) / y.2)) := by ring
          _ = r * (y.1 / r) := by rw [Nat.mul_div_cancel' hu_dvd]
          _ = y.1 := Nat.mul_div_cancel' hrm
      have hd_dvd_m : d ∣ y.1 := ⟨j, hdj_eq.symm⟩
      have hj_dvd_m : j ∣ y.1 := ⟨d, by rw [mul_comm, hdj_eq]⟩
      have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hj_dvd_m hm_pos
      have hd_pos : 0 < d := Nat.mul_pos hr_pos hu_pos
      have hd_mem : d ∈ (selbergSupport W Z).filter (r ∣ ·) := by
        simp only [Finset.mem_filter, selbergSupport, Finset.mem_Icc]
        exact ⟨⟨⟨hd_pos, le_trans (Nat.le_of_dvd hm_pos hd_dvd_m) hm_le⟩,
          hm_sf.squarefree_of_dvd hd_dvd_m, hm_W.coprime_dvd_left hd_dvd_m⟩, dvd_mul_right r y.2⟩
      have hcop_dj : Nat.Coprime j d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hp2 : p * p ∣ y.1 := by
          rw [← hdj_eq, mul_comm d j]
          exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))
        exact hp.ne_one (Nat.isUnit_iff.mp (hm_sf p hp2))
      have hj_mem : j ∈ selbergInnerSupport W Z d := by
        simp only [selbergInnerSupport, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hj_pos, ?_⟩, hm_sf.squarefree_of_dvd hj_dvd_m,
          hcop_dj.mul_right (hm_W.coprime_dvd_left hj_dvd_m)⟩
        exact Nat.le_div_iff_mul_le hd_pos |>.mpr (by rw [mul_comm, hdj_eq]; exact hm_le)
      refine ⟨⟨d, j⟩, Finset.mem_sigma.mpr ⟨hd_mem, hj_mem⟩, ?_⟩
      simp only [d, Nat.mul_div_cancel_left _ hr_pos, hdj_eq]
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hrd : r ∣ x.1 := (Finset.mem_filter.mp hx.1).2
      rw [Nat.mul_div_cancel' hrd]
  rw [hgroup]
  have hinner_m : ∀ m ∈ (selbergSupport W Z).filter (r ∣ ·),
      ∑ u ∈ (m / r).divisors, (moebius (r * u) : ℝ) / (selbergG W Z * (Nat.totient m : ℝ)) =
        if m = r then (moebius r : ℝ) / (selbergG W Z * (Nat.totient r : ℝ)) else 0 := by
    intro m hm
    have hm_supp := (Finset.mem_filter.mp hm).1
    have hrm : r ∣ m := (Finset.mem_filter.mp hm).2
    have hm_mem := Finset.mem_filter.mp hm_supp
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm_mem.1).1
    have hm_sf : Squarefree m := hm_mem.2.1
    have hk_pos : 0 < m / r := Nat.div_pos (Nat.le_of_dvd hm_pos hrm) hr_pos
    have hcop_rk : Nat.Coprime r (m / r) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hp2 : p * p ∣ m := by
        rw [← Nat.mul_div_cancel' hrm]
        exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))
      exact hp.ne_one (Nat.isUnit_iff.mp (hm_sf p hp2))
    have hsum_u : ∑ u ∈ (m / r).divisors, (moebius (r * u) : ℝ) =
        (moebius r : ℝ) * ∑ u ∈ (m / r).divisors, (moebius u : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hcop_ru : Nat.Coprime r u := hcop_rk.coprime_dvd_right (Nat.dvd_of_mem_divisors hu)
      have hmul := isMultiplicative_moebius.map_mul_of_coprime hcop_ru
      exact_mod_cast hmul
    have hm_div_sf : Squarefree (m / r) := hm_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hrm)
    rw [← Finset.sum_div, hsum_u, sum_moebius_divisors_real_of_sf hm_div_sf]
    have hk1_iff : m / r = 1 ↔ m = r := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hrm
        rw [h1, mul_one] at this
        exact this.symm
      · intro h1
        subst h1
        exact Nat.div_self hr_pos
    by_cases hm_eq : m = r
    · have hk1 : m / r = 1 := hk1_iff.mpr hm_eq
      subst hm_eq
      simp [hk1]
    · have hk1 : m / r ≠ 1 := fun h => hm_eq (hk1_iff.mp h)
      simp [hm_eq, hk1]
  rw [Finset.sum_congr rfl hinner_m]
  have hr_filt : r ∈ (selbergSupport W Z).filter (r ∣ ·) :=
    Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩
  simp [hr_filt]

/-- Exact Selberg quadratic-form diagonalization:
`∑_{d, f} λ_d * λ_f / [d, f] = 1 / G`. -/
theorem selberg_diag_identity {W Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ d ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z,
      selbergLambda W Z d * selbergLambda W Z f / (Nat.lcm d f : ℝ) =
      1 / selbergG W Z := by
  have hG_pos : 0 < selbergG W Z := selbergG_pos hZ
  have hrewrite : ∀ d ∈ selbergSupport W Z, ∀ f ∈ selbergSupport W Z,
      selbergLambda W Z d * selbergLambda W Z f / (Nat.lcm d f : ℝ) =
        ∑ r ∈ selbergSupport W Z,
          if r ∣ d ∧ r ∣ f then
            (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
          else 0 := by
    intro d hd f hf
    have hd_mem := Finset.mem_filter.mp hd
    have hf_mem := Finset.mem_filter.mp hf
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd_mem.1).1
    have hf_pos : 0 < f := (Finset.mem_Icc.mp hf_mem.1).1
    have hlcm_gcd : (Nat.lcm d f : ℝ) * (Nat.gcd d f : ℝ) = (d : ℝ) * (f : ℝ) := by
      exact_mod_cast Nat.lcm_mul_gcd d f
    have hlcm_pos : (0 : ℝ) < (Nat.lcm d f : ℝ) := by
      exact_mod_cast Nat.lcm_pos hd_pos hf_pos
    have hgcd_sum : (Nat.gcd d f : ℝ) = ∑ r ∈ selbergSupport W Z,
        if r ∣ d ∧ r ∣ f then (Nat.totient r : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hfilt : (selbergSupport W Z).filter (fun r => r ∣ d ∧ r ∣ f) = (Nat.gcd d f).divisors := by
        ext r
        simp only [Finset.mem_filter, selbergSupport, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _, _⟩, hrd, hrf⟩
          exact ⟨Nat.dvd_gcd hrd hrf, (Nat.gcd_pos_of_pos_left f hd_pos).ne'⟩
        · rintro ⟨hrg, _⟩
          have hrd : r ∣ d := hrg.trans (Nat.gcd_dvd_left d f)
          have hrf : r ∣ f := hrg.trans (Nat.gcd_dvd_right d f)
          have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrd hd_pos
          exact ⟨⟨⟨hr_pos, le_trans (Nat.le_of_dvd hd_pos hrd) (Finset.mem_Icc.mp hd_mem.1).2⟩,
            hd_mem.2.1.squarefree_of_dvd hrd, hd_mem.2.2.coprime_dvd_left hrd⟩, hrd, hrf⟩
      rw [hfilt]
      exact_mod_cast (Nat.sum_totient (Nat.gcd d f)).symm
    have hfrac : (1 : ℝ) / (Nat.lcm d f : ℝ) = (Nat.gcd d f : ℝ) / ((d : ℝ) * (f : ℝ)) := by
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hf_ne : (f : ℝ) ≠ 0 := by positivity
      rw [div_eq_div_iff hlcm_pos.ne' (mul_ne_zero hd_ne hf_ne), one_mul]
      linarith [hlcm_gcd]
    calc selbergLambda W Z d * selbergLambda W Z f / (Nat.lcm d f : ℝ)
        = (selbergLambda W Z d * selbergLambda W Z f) * (1 / (Nat.lcm d f : ℝ)) := by ring
      _ = (Nat.gcd d f : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ)) := by
        rw [hfrac]; field_simp [hd_pos.ne', hf_pos.ne']
      _ = ∑ r ∈ selbergSupport W Z,
          (if r ∣ d ∧ r ∣ f then (Nat.totient r : ℝ) else 0) *
            (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ)) := by
        rw [hgcd_sum, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ r ∈ selbergSupport W Z,
          if r ∣ d ∧ r ∣ f then
            (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
          else 0 := by
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  have hswap :
      (∑ d ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z,
        ∑ r ∈ selbergSupport W Z,
          if r ∣ d ∧ r ∣ f then
            (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
          else 0) =
      ∑ r ∈ selbergSupport W Z, (Nat.totient r : ℝ) *
        (∑ d ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z d / (d : ℝ)) *
        (∑ f ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z f / (f : ℝ)) := by
    calc (∑ d ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z, ∑ r ∈ selbergSupport W Z,
          if r ∣ d ∧ r ∣ f then
            (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
          else 0)
        = ∑ d ∈ selbergSupport W Z, ∑ r ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z,
          if r ∣ d ∧ r ∣ f then
            (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
          else 0 := by
          refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ r ∈ selbergSupport W Z, ∑ d ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z,
          if r ∣ d ∧ r ∣ f then
            (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
          else 0 := Finset.sum_comm
      _ = ∑ r ∈ selbergSupport W Z, (Nat.totient r : ℝ) *
          (∑ d ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z d / (d : ℝ)) *
          (∑ f ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z f / (f : ℝ)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hstep : ∀ d ∈ selbergSupport W Z,
            (∑ f ∈ selbergSupport W Z,
              if r ∣ d ∧ r ∣ f then
                (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
              else 0) =
            if r ∣ d then
              (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) *
                ∑ f ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z f / (f : ℝ)
            else 0 := by
          intro d _
          by_cases hrd : r ∣ d
          · simp only [hrd, true_and, ↓reduceIte, Finset.mul_sum, ← Finset.sum_filter]
          · simp only [hrd, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, ← Finset.sum_mul,
          ← Finset.mul_sum]
  calc ∑ d ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z,
        selbergLambda W Z d * selbergLambda W Z f / (Nat.lcm d f : ℝ)
      = ∑ d ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z, ∑ r ∈ selbergSupport W Z,
          if r ∣ d ∧ r ∣ f then
            (Nat.totient r : ℝ) * (selbergLambda W Z d / (d : ℝ)) * (selbergLambda W Z f / (f : ℝ))
          else 0 := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun f hf => hrewrite d hd f hf
    _ = ∑ r ∈ selbergSupport W Z, (Nat.totient r : ℝ) *
          (∑ d ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z d / (d : ℝ)) *
          (∑ f ∈ (selbergSupport W Z).filter (r ∣ ·), selbergLambda W Z f / (f : ℝ)) := hswap
    _ = ∑ r ∈ selbergSupport W Z, (Nat.totient r : ℝ) *
          ((moebius r : ℝ) / (selbergG W Z * (Nat.totient r : ℝ))) *
          ((moebius r : ℝ) / (selbergG W Z * (Nat.totient r : ℝ))) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [selberg_multiple_sum hZ hr]
    _ = (1 / selbergG W Z ^ 2) * ∑ r ∈ selbergSupport W Z, (1 : ℝ) / (Nat.totient r : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_mem := Finset.mem_filter.mp hr
        have hr_pos : 0 < r := (Finset.mem_Icc.mp hr_mem.1).1
        have hφ_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr hr_pos
        have hmob2 : (moebius r : ℝ) ^ 2 = 1 := by
          rw [moebius_apply_of_squarefree hr_mem.2.1]
          push_cast
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        calc (Nat.totient r : ℝ) * ((moebius r : ℝ) / (selbergG W Z * (Nat.totient r : ℝ))) *
              ((moebius r : ℝ) / (selbergG W Z * (Nat.totient r : ℝ)))
            = (moebius r : ℝ) ^ 2 * (Nat.totient r : ℝ) /
                (selbergG W Z ^ 2 * (Nat.totient r : ℝ) ^ 2) := by ring
          _ = 1 * (Nat.totient r : ℝ) / (selbergG W Z ^ 2 * (Nat.totient r : ℝ) ^ 2) := by
              rw [hmob2]
          _ = 1 / selbergG W Z ^ 2 * (1 / (Nat.totient r : ℝ)) := by
              field_simp [hG_pos.ne', hφ_pos.ne']
    _ = 1 / selbergG W Z := by
        change (1 / selbergG W Z ^ 2) * selbergG W Z = 1 / selbergG W Z
        field_simp [hG_pos.ne']

/-- Selberg weight norm bound: any bound `‖F‖^2 ≤ C₁ * ∑_{d,f} λ_d λ_f / [d, f] + err`
simplifies to `‖F‖^2 ≤ C₁ / G + err`. -/
theorem selberg_norm_bound {W Z : ℕ} (hZ : 1 ≤ Z) {C₁ err normSqF : ℝ}
    (hbound : normSqF ≤ C₁ * (∑ d ∈ selbergSupport W Z, ∑ f ∈ selbergSupport W Z,
      selbergLambda W Z d * selbergLambda W Z f / (Nat.lcm d f : ℝ)) + err) :
    normSqF ≤ C₁ / selbergG W Z + err := by
  rw [selberg_diag_identity hZ] at hbound
  linarith [show C₁ * (1 / selbergG W Z) = C₁ / selbergG W Z by ring]

#print axioms proj_cauchy_lower
#print axioms zero_proj_cauchy_lower
#print axioms weighted_proj_cauchy_lower
#print axioms selbergLambda_one
#print axioms abs_selbergLambda_le_one
#print axioms selberg_multiple_sum
#print axioms selberg_diag_identity
#print axioms selberg_norm_bound

end TwinPrimes.BoundedGapSieve.K11ProjectionCauchy
