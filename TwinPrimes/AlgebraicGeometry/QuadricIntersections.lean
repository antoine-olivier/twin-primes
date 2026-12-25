import TwinPrimes.WFlatWeights.Rigidity

/-!
# Résultats exacts de la vague W24 (`W24-R1`, `W24-R2`, `W24-R3`)

1. **`W24-R1` (Plafond universel `≤ 5/6 < 1` pour TOUTE intersection complète lisse de `r` quadriques dans `ℙⁿ`, toute dimension `n - r ≥ 1`)** :
   Par la formule de Benoist (2012) et le changement de variable `t = u / (1 + u)`, le degré total
   du discriminant d'une intersection complète de `r` quadriques dans `ℙⁿ` (`n ≥ 3, 2 ≤ r ≤ n - 1`)
   vaut exactement `r * 2^(r - 1) * C(n + 1, r)`. Par unimodalité du triangle de Pascal,
   `C(n + 2, 2) / (2^(r - 1) * C(n + 1, r)) ≤ 5 / 6 < 1` pour tout `n ≥ 3` et tout `2 ≤ r ≤ n - 1`,
   étendant `W23-R3` des courbes (`r = n - 1`) à toutes les dimensions `dim X = n - r ≥ 1`.
2. **`W24-R2` (Plafond universel `≤ 5/6 < 1` pour les courbes hyperelliptiques de genre `g ≥ 1`)** :
   Pour tout genre `g ≥ 1`, `(2 * g + 3) / (4 * g + 2) ≤ 5 / 6 < 1`, avec égalité unique à `g = 1`.
   Les trois modèles canoniques de courbes elliptiques (cubique plane `10/12`, intersection de
   deux quadriques dans `ℙ³` `20/24`, hyperelliptique `g = 1` `5/6`) atteignent tous exactement `5/6`.
3. **`W24-R3` (Identité combinatoire de `W_flat` sur `C₄`)** :
   Pour tout quadri-premier sans facteur carré `n = q₁ q₂ q₃ q₄` dans `ℛ_z` (`u < 6`, aucun triplet
   `< √n`), le nombre de diviseurs `d ∣ n` avec `d² < n` vaut `1` (degré 0), `4` (degré 1), `3`
   (degré 2, un par paire complémentaire) et `0` (degrés 3–4), d'où `1 - 4 + 3 = 0` et `W_flat = 1`.

@domain AlgebraicGeometry
@role quadric-ci-exponent-ceiling
@status proved
@requires Rigidity
@provides choose_two_le_choose, all_quadric_ci_exponent_nat, all_quadric_ci_exponent_le_five_sixths, hyperelliptic_family_exponent_le_five_sixths, hyperelliptic_g1_exponent_exact, hyperelliptic_family_exponent_lt_of_gt_one, Wflat_quadriprime
@combines-with Rigidity
-/

namespace TwinSp

/-! ## 1. Théorème `W24-R1` : toutes les intersections complètes de `r` quadriques dans `ℙⁿ` -/

/-- Lemme d'unimodalité auto-contenu : `C(N, 2) ≤ C(N, r)` pour tous `2 ≤ r ≤ N - 2`. -/
lemma choose_two_le_choose : ∀ {N r : ℕ}, 2 ≤ r → r + 2 ≤ N → Nat.choose N 2 ≤ Nat.choose N r
  | 0, _, _, hr2 => by omega
  | 1, _, _, hr2 => by omega
  | 2, _, _, hr2 => by omega
  | 3, _, _, hr2 => by omega
  | N + 1, r, hr1, hr2 => by
    by_cases h2 : r = 2
    · subst h2; exact le_rfl
    · by_cases htop : r = N - 1
      · subst htop
        have hsym : Nat.choose (N + 1) (N - 1) = Nat.choose (N + 1) 2 := by
          rw [← Nat.choose_symm (by omega)]
          congr 1; omega
        rw [hsym]
      · have hr_ge3 : 3 ≤ r := by omega
        have hr_le : r + 2 ≤ N := by omega
        have hstep_r : Nat.choose (N + 1) r = Nat.choose N (r - 1) + Nat.choose N r := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          exact Nat.choose_succ_succ N k
        have hstep_2 : Nat.choose (N + 1) 2 = Nat.choose N 1 + Nat.choose N 2 :=
          Nat.choose_succ_succ N 1
        rw [hstep_r, hstep_2, Nat.choose_one_right]
        have ih1 : Nat.choose N 2 ≤ Nat.choose N r := choose_two_le_choose hr1 hr_le
        have ih2 : Nat.choose N 2 ≤ Nat.choose N (r - 1) :=
          choose_two_le_choose (by omega) (by omega)
        have hN_le : N ≤ Nat.choose N 2 := by
          obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
          rw [Nat.choose_two_right]
          have hsub : m + 3 - 1 = m + 2 := by omega
          rw [hsub]
          have he : 2 ∣ (m + 3) * (m + 2) := by
            rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
            · exact ⟨(k + 2) * (2 * k + 3), by ring⟩
          have hm : 2 * ((m + 3) * (m + 2) / 2) = (m + 3) * (m + 2) := Nat.mul_div_cancel' he
          nlinarith
        omega

/-- Forme entière exacte : pour tout `n ≥ 3` et tout `2 ≤ r ≤ n - 1`,
`6 * C(n + 2, 2) ≤ 5 * 2^(r - 1) * C(n + 1, r)`. -/
theorem all_quadric_ci_exponent_nat {n r : ℕ} (hn : 3 ≤ n) (hr1 : 2 ≤ r) (hr2 : r + 1 ≤ n) :
    6 * Nat.choose (n + 2) 2 ≤ 5 * 2 ^ (r - 1) * Nat.choose (n + 1) r := by
  have hbase : 6 * Nat.choose (n + 2) 2 ≤ 10 * Nat.choose (n + 1) 2 := by
    rw [Nat.choose_two_right, Nat.choose_two_right]
    have he1 : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    have he2 : 2 ∣ (n + 1) * n := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(2 * k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    have hs1 : n + 2 - 1 = n + 1 := by omega
    have hs2 : n + 1 - 1 = n := by omega
    rw [hs1, hs2]
    have hm1 : 2 * ((n + 2) * (n + 1) / 2) = (n + 2) * (n + 1) := Nat.mul_div_cancel' he1
    have hm2 : 2 * ((n + 1) * n / 2) = (n + 1) * n := Nat.mul_div_cancel' he2
    nlinarith
  have hpow : 2 ≤ 2 ^ (r - 1) := by
    have h1 : 1 ≤ r - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) h1
  have hch : Nat.choose (n + 1) 2 ≤ Nat.choose (n + 1) r :=
    choose_two_le_choose hr1 (by omega)
  have hstep : 10 * Nat.choose (n + 1) 2 ≤ 5 * 2 ^ (r - 1) * Nat.choose (n + 1) r := by
    calc 10 * Nat.choose (n + 1) 2
        = 5 * 2 * Nat.choose (n + 1) 2 := by ring
      _ ≤ 5 * 2 ^ (r - 1) * Nat.choose (n + 1) 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hpow)
      _ ≤ 5 * 2 ^ (r - 1) * Nat.choose (n + 1) r :=
          Nat.mul_le_mul_left _ hch
  exact le_trans hbase hstep

/-- **Théorème `W24-R1` (forme réelle)** : pour toute intersection complète lisse de `r`
quadriques dans `ℙⁿ` (`n ≥ 3, 2 ≤ r ≤ n - 1`), l'exposant de famille est `≤ 5/6 < 1`. -/
theorem all_quadric_ci_exponent_le_five_sixths {n r : ℕ}
    (hn : 3 ≤ n) (hr1 : 2 ≤ r) (hr2 : r + 1 ≤ n) :
    (Nat.choose (n + 2) 2 : ℝ) / ((2 : ℝ) ^ (r - 1) * (Nat.choose (n + 1) r : ℝ)) ≤ 5 / 6 := by
  have hnat := all_quadric_ci_exponent_nat hn hr1 hr2
  have hch_pos : 0 < Nat.choose (n + 1) r := Nat.choose_pos (by omega)
  have hch_rpos : (0 : ℝ) < (Nat.choose (n + 1) r : ℝ) := by exact_mod_cast hch_pos
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) * (Nat.choose (n + 1) r : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hcast : ((6 * Nat.choose (n + 2) 2 : ℕ) : ℝ) ≤
      ((5 * 2 ^ (r - 1) * Nat.choose (n + 1) r : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast ⊢
  linarith

/-! ## 2. Théorème `W24-R2` : courbes hyperelliptiques de genre `g ≥ 1` -/

/-- Pour toute courbe hyperelliptique de genre `g ≥ 1`, `(2g + 3) / (4g + 2) ≤ 5/6 < 1`. -/
theorem hyperelliptic_family_exponent_le_five_sixths {g : ℕ} (hg : 1 ≤ g) :
    ((2 * g + 3 : ℕ) : ℝ) / ((4 * g + 2 : ℕ) : ℝ) ≤ 5 / 6 := by
  have hden_pos : (0 : ℝ) < ((4 * g + 2 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hgr : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  push_cast
  linarith

/-- Égalité exacte `5/6` en genre `g = 1` (courbe elliptique hyperelliptique). -/
theorem hyperelliptic_g1_exponent_exact :
    ((2 * 1 + 3 : ℕ) : ℝ) / ((4 * 1 + 2 : ℕ) : ℝ) = 5 / 6 := by
  norm_num

/-- Inégalité stricte `< 5/6` pour toute courbe hyperelliptique de genre `g ≥ 2` (unicité de `g = 1`). -/
theorem hyperelliptic_family_exponent_lt_of_gt_one {g : ℕ} (hg : 2 ≤ g) :
    ((2 * g + 3 : ℕ) : ℝ) / ((4 * g + 2 : ℕ) : ℝ) < 5 / 6 := by
  have hden : (0 : ℝ) < ((4 * g + 2 : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 6)]
  have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  push_cast
  linarith

/-! ## 3. Théorème `W24-R3` : identité exacte `Wflat (q₁ * q₂ * q₃ * q₄) = 1` sur `C₄` -/

private lemma prod_primes_ne_w24 {a b c d : ℕ} (ha : a.Prime) (_hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime) (hac : a ≠ c) (had : a ≠ d) : a * b ≠ c * d := by
  intro h
  have hdvd : a ∣ c * d := ⟨b, h.symm⟩
  rcases ha.dvd_mul.mp hdvd with h1 | h2
  · exact hac ((Nat.prime_dvd_prime_iff_eq ha hc).mp h1)
  · exact had ((Nat.prime_dvd_prime_iff_eq ha hd).mp h2)

private lemma moebius_mul_primes_w24 {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
    ArithmeticFunction.moebius (a * b) = 1 := by
  have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hne
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime ha,
      ArithmeticFunction.moebius_apply_prime hb]
  norm_num

private lemma prime_ne_mul_primes_w24 {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) : a * b ≠ c := by
  intro heq
  have hd : a ∣ c := ⟨b, heq.symm⟩
  rcases hc.eq_one_or_self_of_dvd a hd with ha1 | hac
  · exact ha.ne_one ha1
  · rw [hac] at heq
    have hmul : c * 2 ≤ c * b := Nat.mul_le_mul_left c hb.two_le
    have hcp := hc.pos
    omega

private lemma Wflat_of_eight_divs_w24 {n q₁ q₂ q₃ q₄ p5 q5 : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime)
    (hp5 : p5.Prime) (hq5 : q5.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (hpq : p5 < q5)
    (hne12 : p5 * q5 ≠ q₁ * q₂) (hne13 : p5 * q5 ≠ q₁ * q₃)
    (hset : n.divisors.filter (fun d => d * d < n) =
      {1, q₁, q₂, q₃, q₄, q₁ * q₂, q₁ * q₃, p5 * q5}) :
    Wflat n = 1 := by
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  unfold Wflat
  rw [hset]
  have hnot1 : (1 : ℕ) ∉ ({q₁, q₂, q₃, q₄, q₁ * q₂, q₁ * q₃, p5 * q5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    have h12ge : 4 ≤ q₁ * q₂ := Nat.mul_le_mul hq1.two_le hq2.two_le
    have h13ge : 4 ≤ q₁ * q₃ := Nat.mul_le_mul hq1.two_le hq3.two_le
    have h5ge : 4 ≤ p5 * q5 := Nat.mul_le_mul hp5.two_le hq5.two_le
    exact ⟨hq1.ne_one.symm, hq2.ne_one.symm, hq3.ne_one.symm, hq4.ne_one.symm,
      by omega, by omega, by omega⟩
  have hnotq1 : q₁ ∉ ({q₂, q₃, q₄, q₁ * q₂, q₁ * q₃, p5 * q5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt h12, ne_of_lt h13, ne_of_lt h14,
      (prime_ne_mul_primes_w24 hq1 hq2 hq1).symm,
      (prime_ne_mul_primes_w24 hq1 hq3 hq1).symm,
      (prime_ne_mul_primes_w24 hp5 hq5 hq1).symm⟩
  have hnotq2 : q₂ ∉ ({q₃, q₄, q₁ * q₂, q₁ * q₃, p5 * q5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt h23, ne_of_lt h24,
      (prime_ne_mul_primes_w24 hq1 hq2 hq2).symm,
      (prime_ne_mul_primes_w24 hq1 hq3 hq2).symm,
      (prime_ne_mul_primes_w24 hp5 hq5 hq2).symm⟩
  have hnotq3 : q₃ ∉ ({q₄, q₁ * q₂, q₁ * q₃, p5 * q5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt h34,
      (prime_ne_mul_primes_w24 hq1 hq2 hq3).symm,
      (prime_ne_mul_primes_w24 hq1 hq3 hq3).symm,
      (prime_ne_mul_primes_w24 hp5 hq5 hq3).symm⟩
  have hnotq4 : q₄ ∉ ({q₁ * q₂, q₁ * q₃, p5 * q5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(prime_ne_mul_primes_w24 hq1 hq2 hq4).symm,
      (prime_ne_mul_primes_w24 hq1 hq3 hq4).symm,
      (prime_ne_mul_primes_w24 hp5 hq5 hq4).symm⟩
  have hnot12 : q₁ * q₂ ∉ ({q₁ * q₃, p5 * q5} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt (Nat.mul_lt_mul_of_pos_left h23 hq1.pos), hne12.symm⟩
  have hnot13 : q₁ * q₃ ∉ ({p5 * q5} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact hne13.symm
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnotq1, Finset.sum_insert hnotq2,
      Finset.sum_insert hnotq3, Finset.sum_insert hnotq4, Finset.sum_insert hnot12,
      Finset.sum_insert hnot13, Finset.sum_singleton]
  rw [ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hq1,
      ArithmeticFunction.moebius_apply_prime hq2,
      ArithmeticFunction.moebius_apply_prime hq3,
      ArithmeticFunction.moebius_apply_prime hq4,
      moebius_mul_primes_w24 hq1 hq2 (ne_of_lt h12),
      moebius_mul_primes_w24 hq1 hq3 (ne_of_lt h13),
      moebius_mul_primes_w24 hp5 hq5 (ne_of_lt hpq)]
  norm_num

private lemma quadriprime_divisors_lt_sqrt_iff {q₁ q₂ q₃ q₄ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (hbal4 : q₄ < q₁ * q₂ * q₃) (d : ℕ) :
    d ∈ (q₁ * q₂ * q₃ * q₄).divisors.filter (fun d => d * d < q₁ * q₂ * q₃ * q₄) ↔
      (d = 1 ∨ d = q₁ ∨ d = q₂ ∨ d = q₃ ∨ d = q₄ ∨
        d = q₁ * q₂ ∨ d = q₁ * q₃ ∨
        (d = q₁ * q₄ ∧ q₁ * q₄ < q₂ * q₃) ∨
        (d = q₂ * q₃ ∧ q₂ * q₃ < q₁ * q₄)) := by
  set n := q₁ * q₂ * q₃ * q₄ with hn_def
  have hne0 : n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero) hq4.ne_zero
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have h12_lt_34 : q₁ * q₂ < q₃ * q₄ := Nat.mul_lt_mul'' h13 h24
  have h13_lt_24 : q₁ * q₃ < q₂ * q₄ := Nat.mul_lt_mul'' h12 h34
  have hq1_lt_234 : q₁ < q₂ * q₃ * q₄ := by
    calc q₁ < q₂ := h12
      _ ≤ q₂ * q₃ := Nat.le_mul_of_pos_right q₂ hq3.pos
      _ ≤ q₂ * q₃ * q₄ := Nat.le_mul_of_pos_right _ hq4.pos
  have hq2_lt_134 : q₂ < q₁ * q₃ * q₄ := by
    calc q₂ < q₃ := h23
      _ ≤ q₁ * q₃ := Nat.le_mul_of_pos_left q₃ hq1.pos
      _ ≤ q₁ * q₃ * q₄ := Nat.le_mul_of_pos_right _ hq4.pos
  have hq3_lt_124 : q₃ < q₁ * q₂ * q₄ := by
    calc q₃ < q₄ := h34
      _ ≤ q₁ * q₂ * q₄ := Nat.le_mul_of_pos_left q₄ (Nat.mul_pos hq1.pos hq2.pos)
  have hlt_sq_of : ∀ {a b : ℕ}, 0 < a → a < b → a * a < a * b := fun ha hab =>
    Nat.mul_lt_mul_of_pos_left hab ha
  have hnot_sq_of : ∀ {a b : ℕ}, b < a → ¬(a * a < b * a) := fun {a _} hba h =>
    not_lt_of_ge (Nat.mul_le_mul_right a (le_of_lt hba)) h
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hsq⟩
    rcases Nat.dvd_mul.mp hdvd with ⟨abc, x4, habc, hx4, rfl⟩
    rcases Nat.dvd_mul.mp habc with ⟨ab, x3, hab, hx3, rfl⟩
    rcases Nat.dvd_mul.mp hab with ⟨x1, x2, hx1, hx2, rfl⟩
    rcases hq1.eq_one_or_self_of_dvd x1 hx1 with h1' | h1' <;> subst x1 <;>
    rcases hq2.eq_one_or_self_of_dvd x2 hx2 with h2' | h2' <;> subst x2 <;>
    rcases hq3.eq_one_or_self_of_dvd x3 hx3 with h3' | h3' <;> subst x3 <;>
    rcases hq4.eq_one_or_self_of_dvd x4 hx4 with h4' | h4' <;> subst x4
    · left; norm_num
    · right; right; right; right; left; ring
    · right; right; right; left; ring
    · exfalso
      have he : 1 * 1 * q₃ * q₄ = q₃ * q₄ := by ring
      have hn : n = (q₁ * q₂) * (q₃ * q₄) := by rw [hn_def]; ring
      rw [he, hn] at hsq; exact hnot_sq_of h12_lt_34 hsq
    · right; right; left; ring
    · exfalso
      have he : 1 * q₂ * 1 * q₄ = q₂ * q₄ := by ring
      have hn : n = (q₁ * q₃) * (q₂ * q₄) := by rw [hn_def]; ring
      rw [he, hn] at hsq; exact hnot_sq_of h13_lt_24 hsq
    · right; right; right; right; right; right; right; right
      have he : 1 * q₂ * q₃ * 1 = q₂ * q₃ := by ring
      have hn : n = (q₁ * q₄) * (q₂ * q₃) := by rw [hn_def]; ring
      rw [he, hn] at hsq
      exact ⟨he, (Nat.mul_lt_mul_right (Nat.mul_pos hq2.pos hq3.pos)).mp hsq⟩
    · exfalso
      have he : 1 * q₂ * q₃ * q₄ = q₂ * q₃ * q₄ := by ring
      have hn : n = q₁ * (q₂ * q₃ * q₄) := by rw [hn_def]; ring
      rw [he, hn] at hsq; exact hnot_sq_of hq1_lt_234 hsq
    · right; left; ring
    · right; right; right; right; right; right; right; left
      have he : q₁ * 1 * 1 * q₄ = q₁ * q₄ := by ring
      have hn : n = (q₂ * q₃) * (q₁ * q₄) := by rw [hn_def]; ring
      rw [he, hn] at hsq
      exact ⟨he, (Nat.mul_lt_mul_right (Nat.mul_pos hq1.pos hq4.pos)).mp hsq⟩
    · right; right; right; right; right; right; left; ring
    · exfalso
      have he : q₁ * 1 * q₃ * q₄ = q₁ * q₃ * q₄ := by ring
      have hn : n = q₂ * (q₁ * q₃ * q₄) := by rw [hn_def]; ring
      rw [he, hn] at hsq; exact hnot_sq_of hq2_lt_134 hsq
    · right; right; right; right; right; left; ring
    · exfalso
      have he : q₁ * q₂ * 1 * q₄ = q₁ * q₂ * q₄ := by ring
      have hn : n = q₃ * (q₁ * q₂ * q₄) := by rw [hn_def]; ring
      rw [he, hn] at hsq; exact hnot_sq_of hq3_lt_124 hsq
    · exfalso
      have he : q₁ * q₂ * q₃ * 1 = q₁ * q₂ * q₃ := by ring
      have hn : n = q₄ * (q₁ * q₂ * q₃) := by rw [hn_def]; ring
      rw [he, hn] at hsq; exact hnot_sq_of hbal4 hsq
    · exfalso
      have hnsq : n ≤ n * n := Nat.le_mul_self n
      rw [← hn_def] at hsq; omega
  · rintro (hd | hd | hd | hd | hd | hd | hd | ⟨hd, hlt⟩ | ⟨hd, hlt⟩)
    · rw [hd]
      refine ⟨⟨one_dvd n, hne0⟩, ?_⟩
      rw [hn_def]
      calc 1 * 1 = 1 := rfl
        _ < q₁ := hq1.one_lt
        _ ≤ q₁ * q₂ * q₃ * q₄ := by
            have := Nat.mul_pos (Nat.mul_pos hq2.pos hq3.pos) hq4.pos
            have he : q₁ * q₂ * q₃ * q₄ = q₁ * (q₂ * q₃ * q₄) := by ring
            rw [he]; exact Nat.le_mul_of_pos_right q₁ this
    · rw [hd]
      refine ⟨⟨⟨q₂ * q₃ * q₄, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = q₁ * (q₂ * q₃ * q₄) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of hq1.pos hq1_lt_234
    · rw [hd]
      refine ⟨⟨⟨q₁ * q₃ * q₄, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = q₂ * (q₁ * q₃ * q₄) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of hq2.pos hq2_lt_134
    · rw [hd]
      refine ⟨⟨⟨q₁ * q₂ * q₄, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = q₃ * (q₁ * q₂ * q₄) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of hq3.pos hq3_lt_124
    · rw [hd]
      refine ⟨⟨⟨q₁ * q₂ * q₃, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = q₄ * (q₁ * q₂ * q₃) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of hq4.pos hbal4
    · rw [hd]
      refine ⟨⟨⟨q₃ * q₄, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = (q₁ * q₂) * (q₃ * q₄) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of (Nat.mul_pos hq1.pos hq2.pos) h12_lt_34
    · rw [hd]
      refine ⟨⟨⟨q₂ * q₄, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = (q₁ * q₃) * (q₂ * q₄) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of (Nat.mul_pos hq1.pos hq3.pos) h13_lt_24
    · rw [hd]
      refine ⟨⟨⟨q₂ * q₃, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = (q₁ * q₄) * (q₂ * q₃) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of (Nat.mul_pos hq1.pos hq4.pos) hlt
    · rw [hd]
      refine ⟨⟨⟨q₁ * q₄, by rw [hn_def]; ring⟩, hne0⟩, ?_⟩
      have hn : n = (q₂ * q₃) * (q₁ * q₄) := by rw [hn_def]; ring
      rw [hn]; exact hlt_sq_of (Nat.mul_pos hq2.pos hq3.pos) hlt

/-- Sur tout quadri-premier sans facteur carré `n = q₁ * q₂ * q₃ * q₄` avec `q₁ < q₂ < q₃ < q₄ < q₁ q₂ q₃`
(automatique dans `ℛ_z` pour `u < 6`), l'ensemble `{d ∣ n : d² < n}` comporte exactement `1` diviseur
de degré `0`, `4` premiers et `3` paires, d'où `∑ μ(d) = 1 - 4 + 3 = 0` et **`Wflat n = 1`**. -/
theorem Wflat_quadriprime {q₁ q₂ q₃ q₄ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (hbal4 : q₄ < q₁ * q₂ * q₃) :
    Wflat (q₁ * q₂ * q₃ * q₄) = 1 := by
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have h14_ne_23 : q₁ * q₄ ≠ q₂ * q₃ :=
    prod_primes_ne_w24 hq1 hq4 hq2 hq3 (ne_of_lt h12) (ne_of_lt h13)
  rcases lt_or_gt_of_ne h14_ne_23 with hlt | hlt
  · refine Wflat_of_eight_divs_w24 hq1 hq2 hq3 hq4 hq1 hq4 h12 h23 h34 h14
      (ne_of_gt (Nat.mul_lt_mul_of_pos_left h24 hq1.pos))
      (ne_of_gt (Nat.mul_lt_mul_of_pos_left h34 hq1.pos)) ?_
    ext d
    rw [quadriprime_divisors_lt_sqrt_iff hq1 hq2 hq3 hq4 h12 h23 h34 hbal4]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨rfl, _⟩ | ⟨_, hbad⟩)
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; rfl
      · omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; left; exact ⟨rfl, hlt⟩
  · refine Wflat_of_eight_divs_w24 hq1 hq2 hq3 hq4 hq2 hq3 h12 h23 h34 h23
      (ne_of_gt (Nat.mul_lt_mul'' h12 h23))
      (ne_of_gt (Nat.mul_lt_mul_of_pos_right h12 hq3.pos)) ?_
    ext d
    rw [quadriprime_divisors_lt_sqrt_iff hq1 hq2 hq3 hq4 h12 h23 h34 hbal4]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, hbad⟩ | ⟨rfl, _⟩)
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · omega
      · right; right; right; right; right; right; right; rfl
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
      · right; right; right; right; left; rfl
      · right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; left; rfl
      · right; right; right; right; right; right; right; right; exact ⟨rfl, hlt⟩

end TwinSp

#print axioms TwinSp.all_quadric_ci_exponent_le_five_sixths
#print axioms TwinSp.hyperelliptic_family_exponent_le_five_sixths
#print axioms TwinSp.hyperelliptic_family_exponent_lt_of_gt_one
#print axioms TwinSp.Wflat_quadriprime
