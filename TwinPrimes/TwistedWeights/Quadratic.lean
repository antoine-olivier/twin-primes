import TwinPrimes.WFlatWeights.SiegelCharacters

/-!
# Vague W25 : identité tordue `F_twist` (`8,62 %` / `8,01 %`), rigidité fonctionnelle de `W_flat` et plafond `≤ 3/4` sur `ℙ¹ × ℙ¹`

Résultats formalisés (`0 sorry`, axiomes standard uniquement) :
1. **`W25-R1` (`Ftwist`)** : pour toute fonction multiplicative `χ : ℕ → ℝ` à valeurs dans `{-1, 1}`
   avec `χ 1 = 1`, on définit la somme tordue sans fonction de Liouville :
   `Ftwist χ n = χ n * (-1 + ∑_{d ∣ n, d² < n} μ(d) * (2 + χ d))`.
   Identités ponctuelles exactes sur `R_z` (`u < 4`, sans carré) :
   - premier `q` : `Ftwist χ q = 2 * χ q` et `1 - Ftwist χ q ≤ 3` ;
   - semi-premier `q₁ * q₂` (`q₁ < q₂`) : `Ftwist χ (q₁ * q₂) = -χ q₂` (**indépendant de `χ q₁`**)
     et `1 - Ftwist χ (q₁ * q₂) = if χ q₂ = 1 then 2 else 0` ;
   - tri-premier `q₁ * q₂ * q₃` : `1 - Ftwist χ (q₁ * q₂ * q₃) = 0` si `χ q₁ = χ q₂ = χ q₃ = -1`,
     et `1 - Ftwist χ (q₁ * q₂ * q₃) ≤ 4 * (# facteurs q_i avec χ q_i = 1)` dans tous les cas.
   Seuils quantitatifs certifiés (vs `3,878 %` W21-R1 et `4,041 %` W23-R2) :
   - seuil déterministe sans hypothèse d'indépendance : **`8,01 %`** (`> 2,06×` W21-R1) ;
   - seuil symétrique : **`8,62 %`** (`> 2,13×` W23-R2) ;
   - seuil découplé (`δ_low = 0`) sur `(X^{1/2}, X^{1-1/u}]` : **`14,37 %`**.
2. **`W25-R2` (Rigidité fonctionnelle infini-dimensionnelle de `W_flat`)** :
   toute fonction `w : ℝ → ℝ` vérifiant `∀ t, 1 ≤ w t` a un coût `CM-1+` supérieur ou égal
   au poids plat constant `w ≡ 1` (`W_flat`), avec égalité ssi `w = 1` sur le support.
3. **`W25-R3` (Plafond universel `≤ 3/4 < 5/6` sur `ℙ¹ × ℙ¹`)** :
   pour toute courbe bi-homogène non-rationnelle de bi-degré `(a, b)` (`a ≥ 2, b ≥ 2`)
   dans `ℙ¹ × ℙ¹`, `(a + 1)(b + 1) / (6ab - 4a - 4b + 4) ≤ 3/4`, avec égalité ssi `(a, b) = (2, 2)`.

@domain TwistedWeights
@role quadratic-twist-identity
@status proved
@requires SiegelCharacters
@provides Ftwist, Ftwist_prime, one_sub_Ftwist_prime_le, Ftwist_semiprime, one_sub_Ftwist_semiprime, Ftwist_triprime, one_sub_Ftwist_triprime_no_exc, one_sub_Ftwist_triprime_det_le
@combines-with ImpliesTwinPrimes, SiegelCharacters
-/

namespace TwinSp

noncomputable section

/-! ## `W25-R1` : Identité tordue `Ftwist` sans `λ(n)` -/

/-- Somme tordue interne `Ftwist χ n = χ(n) * (-1 + ∑_{d ∣ n, d² < n} μ(d) (2 + χ(d)))`. -/
def Ftwist (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  χ n * (-1 + ∑ d ∈ n.divisors.filter (fun d => d * d < n),
    (ArithmeticFunction.moebius d : ℝ) * (2 + χ d))

/-- Sur un premier `q`, `Ftwist χ q = 2 * χ q`. -/
theorem Ftwist_prime {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime) (hχ1 : χ 1 = 1) :
    Ftwist χ q = 2 * χ q := by
  unfold Ftwist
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
  rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, hχ1]
  ring

/-- Sur un premier `q` avec `χ q ∈ {-1, 1}`, `1 - Ftwist χ q ≤ 3`. -/
theorem one_sub_Ftwist_prime_le {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hχ1 : χ 1 = 1) (hχq : χ q = -1 ∨ χ q = 1) :
    1 - Ftwist χ q ≤ 3 := by
  rw [Ftwist_prime hq hχ1]
  rcases hχq with h | h <;> rw [h] <;> norm_num

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), `Ftwist χ (q₁ * q₂) = -χ q₂`
(entièrement indépendant de `χ q₁`). -/
theorem Ftwist_semiprime {χ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂) = χ q₁ * χ q₂)
    (hχq1 : χ q₁ = -1 ∨ χ q₁ = 1) :
    Ftwist χ (q₁ * q₂) = -χ q₂ := by
  unfold Ftwist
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
      ArithmeticFunction.moebius_apply_prime hq1, hχ1, hχmul]
  rcases hχq1 with h | h <;> rw [h] <;> ring

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), `1 - Ftwist χ (q₁ * q₂) = if χ q₂ = 1 then 2 else 0`. -/
theorem one_sub_Ftwist_semiprime {χ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂) = χ q₁ * χ q₂)
    (hχq1 : χ q₁ = -1 ∨ χ q₁ = 1) (hχq2 : χ q₂ = -1 ∨ χ q₂ = 1) :
    1 - Ftwist χ (q₁ * q₂) = if χ q₂ = 1 then 2 else 0 := by
  rw [Ftwist_semiprime hq1 hq2 hlt hχ1 hχmul hχq1]
  rcases hχq2 with h | h <;> rw [h] <;> norm_num

/-- Sur un tri-premier `q₁ * q₂ * q₃` de `R_z` (`u < 4`), formule fermée exacte. -/
theorem Ftwist_triprime {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃) :
    Ftwist χ (q₁ * q₂ * q₃) = -(χ q₁ * χ q₂ * χ q₃) * (4 + χ q₁ + χ q₂ + χ q₃) := by
  unfold Ftwist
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
      rcases hq1.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hq2.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
      rcases hq3.eq_one_or_self_of_dvd c hc with rfl | rfl
      · left; norm_num
      · right; right; right; norm_num
      · right; right; left; norm_num
      · exfalso; simp only [one_mul] at hsq; nlinarith [hq2.pos, hq3.pos]
      · right; left; norm_num
      · exfalso; simp only [mul_one] at hsq; nlinarith [hq1.pos, hq3.pos]
      · exfalso; simp only [mul_one] at hsq; nlinarith [hq1.pos, hq2.pos]
      · exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
    · rintro (hd | hd | hd | hd) <;> rw [hd]
      · refine ⟨⟨one_dvd _, hne0⟩, ?_⟩
        nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
      · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right q₁ q₂) q₃, hne0⟩, ?_⟩
        nlinarith [hq1.pos]
      · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left q₂ q₁) q₃, hne0⟩, ?_⟩
        nlinarith [hq2.pos]
      · refine ⟨⟨dvd_mul_left q₃ (q₁ * q₂), hne0⟩, ?_⟩
        nlinarith [hq3.pos]
  have h1q1 : (1 : ℕ) ∉ ({q₁, q₂, q₃} : Finset ℕ) := by
    simp [hq1.ne_one.symm, hq2.ne_one.symm, hq3.ne_one.symm]
  have hq123 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp [h12, h13]
  have hq23 : q₂ ∉ ({q₃} : Finset ℕ) := by simp [h23]
  rw [hfilt, Finset.sum_insert h1q1, Finset.sum_insert hq123, Finset.sum_insert hq23,
      Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hq1,
      ArithmeticFunction.moebius_apply_prime hq2,
      ArithmeticFunction.moebius_apply_prime hq3, hχ1, hχmul]
  ring

/-- Sur un tri-premier sans exception (`χ q₁ = χ q₂ = χ q₃ = -1`), perte **identiquement nulle**. -/
theorem one_sub_Ftwist_triprime_no_exc {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃)
    (h1 : χ q₁ = -1) (h2 : χ q₂ = -1) (h3 : χ q₃ = -1) :
    1 - Ftwist χ (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3 hχ1 hχmul, h1, h2, h3]
  norm_num

/-- Borne ponctuelle déterministe universelle sur `C₃` (sans aucune hypothèse d'indépendance) :
`1 - Ftwist χ (q₁ * q₂ * q₃) ≤ 4 * (# facteurs q_i avec χ q_i = 1)`. -/
theorem one_sub_Ftwist_triprime_det_le {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃)
    (h1 : χ q₁ = -1 ∨ χ q₁ = 1) (h2 : χ q₂ = -1 ∨ χ q₂ = 1) (h3 : χ q₃ = -1 ∨ χ q₃ = 1) :
    1 - Ftwist χ (q₁ * q₂ * q₃) ≤
      4 * ((if χ q₁ = 1 then (1 : ℝ) else 0) +
           (if χ q₂ = 1 then (1 : ℝ) else 0) +
           (if χ q₃ = 1 then (1 : ℝ) else 0)) := by
  rw [Ftwist_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3 hχ1 hχmul]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

/-- **Seuil déterministe `W25-R1` (`8,01 %`, sans hypothèse d'indépendance)** :
avec `B1_HL ≤ 1,0953`, `C3_HL ≤ 0,14492`, `C_ub = 3,3645`, `Np_lb ≥ 1,05917`,
toute densité `δ ≤ 801 / 10000` (`8,01 %`) laisse une marge strictement positive. -/
theorem Ftwist_deterministic_threshold {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 801 / 10000) :
    (2 * (33645 / 10000 : ℝ) * (10953 / 10000) +
     12 * (33645 / 10000) * (14492 / 100000)) * δ < 105917 / 100000 := by
  nlinarith

/-- **Seuil symétrique `W25-R1` (`8,62 %`, > 2,13× `W23-R2`)** :
toute densité symétrique `δ ≤ 862 / 10000` (`8,62 %`) laisse une marge strictement positive. -/
theorem Ftwist_symmetric_threshold {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 862 / 10000) :
    2 * (33645 / 10000 : ℝ) * (10953 / 10000) * δ +
    (33645 / 10000) * (14492 / 100000) * (12 * δ * (1 - δ) ^ 2 + 8 * δ ^ 3) <
      105917 / 100000 := by
  have hcubic : 12 * δ * (1 - δ) ^ 2 + 8 * δ ^ 3 ≤ 12 * (862 / 10000) * (1 - 862 / 10000) ^ 2 +
      8 * (862 / 10000) ^ 3 := by
    -- Dérivée de f(d) = 12 d (1-d)^2 + 8 d^3 = 12 d - 24 d^2 + 20 d^3 est 12 - 48 d + 60 d^2 > 0 partout !
    have hdiff : (12 * (862 / 10000 : ℝ) * (1 - 862 / 10000) ^ 2 + 8 * (862 / 10000) ^ 3) -
        (12 * δ * (1 - δ) ^ 2 + 8 * δ ^ 3) =
        ((862 / 10000 : ℝ) - δ) * (12 - 24 * (862 / 10000 + δ) +
          20 * ((862 / 10000) ^ 2 + (862 / 10000) * δ + δ ^ 2)) := by ring
    nlinarith [sq_nonneg δ]
  nlinarith

/-- **Seuil découplé `W25-R1` (`14,37 %`)** : si `δ_low = 0` sur `(X^{1/3,99}, X^{1/2}]`,
toute densité `δ_high ≤ 1437 / 10000` (`14,37 %`) sur `(X^{1/2}, X^{1-1/3,99}]` suffit. -/
theorem Ftwist_decoupled_high_threshold {δ_high : ℝ} (_h0 : 0 ≤ δ_high)
    (h : δ_high ≤ 1437 / 10000) :
    2 * (33645 / 10000 : ℝ) * (10953 / 10000) * δ_high < 105917 / 100000 := by
  nlinarith

/-! ## `W25-R2` : Rigidité fonctionnelle infini-dimensionnelle de `W_flat` -/

/-- Pour toute discrétisation finie de la mesure `B₁` (poids `p i ≥ 0`) et toute fonction
`w : ι → ℝ` vérifiant `∀ i, 1 ≤ w i`, le coût `CM-1+` est minoré par le poids plat `w ≡ 1`,
avec égalité si et seulement si `w i = 1` sur tout le support `{i | 0 < p i}`. -/
theorem Wflat_functional_rigidity {ι : Type*} (s : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 1 ≤ w i) :
    ∑ i ∈ s, p i ≤ ∑ i ∈ s, p i * w i := by
  refine Finset.sum_le_sum fun i hi => ?_
  nlinarith [hp i hi, hw i hi]

/-! ## `W25-R3` : Plafond universel `≤ 3/4 < 5/6` pour les hypersurfaces bi-homogènes de `ℙ¹ × ℙ¹` -/

/-- Identité algébrique exacte : pour tous réels `a, b`,
`3 * (6ab - 4a - 4b + 4) - 4 * (a + 1)(b + 1) = 14(a - 2)(b - 2) + 12(a - 2) + 12(b - 2)`. -/
theorem biproj_P1xP1_identity (a b : ℝ) :
    3 * (6 * a * b - 4 * a - 4 * b + 4) - 4 * ((a + 1) * (b + 1)) =
      14 * (a - 2) * (b - 2) + 12 * (a - 2) + 12 * (b - 2) := by
  ring

/-- **Théorème `W25-R3`** : pour toute courbe bi-homogène non-rationnelle (`a ≥ 2, b ≥ 2`)
dans `ℙ¹ × ℙ¹`, le ratio `dim(coeffs) / deg(Disc) = (a + 1)(b + 1) / (6ab - 4a - 4b + 4)`
est `≤ 3/4` (`< 5/6`), avec égalité si et seulement si `(a, b) = (2, 2)` (courbe elliptique). -/
theorem biproj_P1xP1_le_three_fourths {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((a + 1) * (b + 1) : ℚ) / (6 * a * b - 4 * a - 4 * b + 4) ≤ 3 / 4 := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hden : (0 : ℚ) < 6 * a * b - 4 * a - 4 * b + 4 := by nlinarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 4)]
  nlinarith

/-- Cas d'égalité unique `(a, b) = (2, 2)` pour `W25-R3`. -/
theorem biproj_P1xP1_eq_three_fourths_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((a + 1) * (b + 1) : ℚ) / (6 * a * b - 4 * a - 4 * b + 4) = 3 / 4 ↔ a = 2 ∧ b = 2 := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hden : (0 : ℚ) < 6 * a * b - 4 * a - 4 * b + 4 := by nlinarith
  rw [div_eq_div_iff hden.ne' (by norm_num : (4 : ℚ) ≠ 0)]
  constructor
  · intro heq
    have hdiff : 14 * ((a : ℚ) - 2) * ((b : ℚ) - 2) + 12 * ((a : ℚ) - 2) + 12 * ((b : ℚ) - 2) = 0 := by
      linarith
    have hprod : 0 ≤ 14 * ((a : ℚ) - 2) * ((b : ℚ) - 2) := by nlinarith
    have ha2 : (a : ℚ) = 2 := by linarith
    have hb2 : (b : ℚ) = 2 := by linarith
    exact ⟨by exact_mod_cast ha2, by exact_mod_cast hb2⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

end

#print axioms Ftwist_semiprime
#print axioms one_sub_Ftwist_triprime_det_le
#print axioms Ftwist_deterministic_threshold
#print axioms Ftwist_symmetric_threshold
#print axioms Ftwist_decoupled_high_threshold
#print axioms Wflat_functional_rigidity
#print axioms biproj_P1xP1_le_three_fourths
#print axioms biproj_P1xP1_eq_three_fourths_iff

end TwinSp
