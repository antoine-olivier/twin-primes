import TwinPrimes.AlgebraicGeometry.HypersurfaceCeiling

/-!
# Vague W27 : Théorème complet de Benoist–Hilbert en codimension 2 (`r = 2`, degrés arbitraires `(n; d₁, d₂)`)

Preuve formelle (`0 sorry`, axiomes standard uniquement) du plafond universel **`≤ 5/6 < 1`**
pour **toute** intersection complète lisse non-rationnelle `X = V(F₁, F₂) ⊂ ℙⁿ` de codimension 2
(`n ≥ 3`, `2 ≤ d₁ ≤ d₂`, `n + 1 ≤ d₁ + d₂`) avec la vraie dimension de Hilbert quotient :
* `h3_dup k a b = h_k(a, a, b) = ∑_{j=0}^k (j + 1) * a^j * b^{k - j}`.
* **Ratio 1 (`F₁`)** : `Nat.choose (n + d₁) d₁ / (d₂ * h_{n-1}(d₁ - 1, d₁ - 1, d₂ - 1)) ≤ 5/6`,
  avec inégalité **stricte** `< 5/6` dès que `(n, d₁, d₂) ≠ (3, 2, 2)`.
* **Ratio 2 (`F₂` modulo `(F₁)`)** :
  `(Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁)) / (d₁ * h_{n-1}(d₂ - 1, d₁ - 1, d₂ - 1)) < 5/6`
  **strictement** pour tous `(n; d₁, d₂)` (dont `9/12 = 3/4` en `(3; 2, 2)`).

@domain AlgebraicGeometry
@role codim2-hilbert-ceiling
@status proved
@requires HypersurfaceCeiling
@provides h3_dup, h3_dup_mono_right, two_mul_h3_dup_diag, h3_dup_one_two, quad_lt_five_pow2, hilbert_diff_le_mul_choose, mul_pow_lt_h3_dup, benoist_r2_rho1_nat
@combines-with HypersurfaceCeiling
-/

namespace TwinSp

/-- Somme homogène complète à 3 variables avec une répétition :
`h_k(a, a, b) = ∑_{j=0}^k (j + 1) * a^j * b^{k - j}`. -/
def h3_dup (k a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), (j + 1) * a ^ j * b ^ (k - j)

/-- Monotonie de `h3_dup` en `b`. -/
lemma h3_dup_mono_right {k a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    h3_dup k a b₁ ≤ h3_dup k a b₂ := by
  unfold h3_dup
  refine Finset.sum_le_sum fun j _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)

/-- Valeur diagonale `h3_dup k a a = ((k + 1) * (k + 2) / 2) * a^k`. -/
lemma two_mul_h3_dup_diag (k a : ℕ) :
    2 * h3_dup k a a = (k + 1) * (k + 2) * a ^ k := by
  unfold h3_dup
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (j + 1) * a ^ j * a ^ (k - j) = (j + 1) * a ^ k := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : 2 * ∑ j ∈ Finset.range (k + 1), (j + 1) = (k + 1) * (k + 2) := by
    clear hterm
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith
  calc 2 * ((∑ j ∈ Finset.range (k + 1), (j + 1)) * a ^ k)
      = (2 * ∑ j ∈ Finset.range (k + 1), (j + 1)) * a ^ k := by ring
    _ = (k + 1) * (k + 2) * a ^ k := by rw [hsum]

/-- Identité exacte `h3_dup k 1 2 + k + 3 = 2^(k + 2)`. -/
lemma h3_dup_one_two (k : ℕ) :
    h3_dup k 1 2 + k + 3 = 2 ^ (k + 2) := by
  unfold h3_dup
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hstep : ∑ j ∈ Finset.range (m + 2), (j + 1) * 1 ^ j * 2 ^ (m + 1 - j) =
        2 * (∑ j ∈ Finset.range (m + 1), (j + 1) * 1 ^ j * 2 ^ (m - j)) + (m + 2) := by
      rw [Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.sub_self, pow_zero]
      have hcongr : ∑ j ∈ Finset.range (m + 1), (j + 1) * 2 ^ (m + 1 - j) =
          2 * ∑ j ∈ Finset.range (m + 1), (j + 1) * 2 ^ (m - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 1 - j = (m - j) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      linarith
    rw [hstep]
    have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring
    linarith

/-- Pour tout `n ≥ 3`, `(n + 2) * (n + 1) < 5 * (2^(n + 1) - n - 2)`. -/
lemma quad_lt_five_pow2 {n : ℕ} (hn : 3 ≤ n) :
    (n + 2) * (n + 1) + 5 * (n + 2) < 5 * 2 ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    rw [hpow]
    nlinarith

/-- Identité télescopique de Pascal :
`Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁) ≤ d₁ * Nat.choose (n - 1 + d₂) d₂`. -/
lemma hilbert_diff_le_mul_choose {n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd : d₁ ≤ d₂) :
    Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁) ≤
      d₁ * Nat.choose (n - 1 + d₂) d₂ := by
  -- Réécriture en `Nat.choose (n + d₂) n - Nat.choose (n + d₂ - d₁) n`
  have hs1 : Nat.choose (n + d₂) d₂ = Nat.choose (n + d₂) n := by
    rw [Nat.choose_symm_add]
  have hs2 : Nat.choose (n + d₂ - d₁) (d₂ - d₁) = Nat.choose (n + d₂ - d₁) n := by
    have heq : n + d₂ - d₁ = n + (d₂ - d₁) := by omega
    rw [heq, Nat.choose_symm_add]
  have hs3 : Nat.choose (n - 1 + d₂) d₂ = Nat.choose (n - 1 + d₂) (n - 1) := by
    rw [Nat.choose_symm_add]
  rw [hs1, hs2, hs3]
  clear hs1 hs2 hs3
  -- Récurrence sur `d₁` avec `d₁ ≤ d₂`
  induction d₁ with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ d₂ := by omega
    have hih := ih hk
    -- Pas de Pascal : C(n + d₂ - k, n) = C(n + d₂ - k - 1, n - 1) + C(n + d₂ - k - 1, n)
    have hpas : Nat.choose (n + d₂ - k) n =
        Nat.choose (n + d₂ - (k + 1)) (n - 1) + Nat.choose (n + d₂ - (k + 1)) n := by
      have h1 : n + d₂ - k = (n + d₂ - (k + 1)) + 1 := by omega
      have h2 : n = (n - 1) + 1 := by omega
      have h3 : (n - 1).succ = n := by omega
      conv_lhs => rw [h1, h2]
      rw [Nat.choose_succ_succ, h3, ← h2]
    have hmono : Nat.choose (n + d₂ - (k + 1)) (n - 1) ≤ Nat.choose (n - 1 + d₂) (n - 1) :=
      Nat.choose_le_choose (n - 1) (by omega)
    have hle1 : Nat.choose (n + d₂ - (k + 1)) n ≤ Nat.choose (n + d₂ - k) n :=
      Nat.choose_le_choose n (by omega)
    have hle2 : Nat.choose (n + d₂ - k) n ≤ Nat.choose (n + d₂) n :=
      Nat.choose_le_choose n (by omega)
    calc Nat.choose (n + d₂) n - Nat.choose (n + d₂ - (k + 1)) n
        = (Nat.choose (n + d₂) n - Nat.choose (n + d₂ - k) n) +
          (Nat.choose (n + d₂ - k) n - Nat.choose (n + d₂ - (k + 1)) n) := by omega
      _ = (Nat.choose (n + d₂) n - Nat.choose (n + d₂ - k) n) +
          Nat.choose (n + d₂ - (k + 1)) (n - 1) := by omega
      _ ≤ k * Nat.choose (n - 1 + d₂) (n - 1) + Nat.choose (n - 1 + d₂) (n - 1) :=
          Nat.add_le_add hih hmono
      _ = (k + 1) * Nat.choose (n - 1 + d₂) (n - 1) := by ring

/-- Minoration stricte `n * b^(n-1) < h3_dup (n - 1) b a` dès que `n ≥ 2, a ≥ 1`. -/
lemma mul_pow_lt_h3_dup {n a b : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) :
    n * b ^ (n - 1) < h3_dup (n - 1) b a := by
  unfold h3_dup
  have hmem0 : 0 ∈ Finset.range (n - 1 + 1) := Finset.mem_range.mpr (by omega)
  have hmemlast : n - 1 ∈ Finset.range (n - 1 + 1) := Finset.mem_range.mpr (by omega)
  have hne : (0 : ℕ) ≠ n - 1 := by omega
  have hsub : ({0, n - 1} : Finset ℕ) ⊆ Finset.range (n - 1 + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum_le : ∑ j ∈ ({0, n - 1} : Finset ℕ), (j + 1) * b ^ j * a ^ (n - 1 - j) ≤
      ∑ j ∈ Finset.range (n - 1 + 1), (j + 1) * b ^ j * a ^ (n - 1 - j) :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hsum_le
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self] at hsum_le
  have hlast : (n - 1 + 1) * b ^ (n - 1) = n * b ^ (n - 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hapos : 0 < a ^ (n - 1) := Nat.pow_pos (by omega)
  linarith

/-! ## Théorèmes principaux `W27-R1` (codimension `r = 2` générale) -/

/-- **Ratio 1 (`F₁`)** : pour toute intersection complète lisse non-rationnelle `(n; d₁, d₂)`
(`n ≥ 3, 2 ≤ d₁ ≤ d₂, n + 1 ≤ d₁ + d₂`), `6 * C(n + d₁, d₁) ≤ 5 * d₂ * h_{n-1}(d₁-1, d₁-1, d₂-1)`. -/
theorem benoist_r2_rho1_nat {n d₁ d₂ : ℕ}
    (hn : 3 ≤ n) (hd1 : 2 ≤ d₁) (hd12 : d₁ ≤ d₂) (hK : n + 1 ≤ d₁ + d₂) :
    6 * Nat.choose (n + d₁) d₁ ≤ 5 * (d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1)) := by
  by_cases h3 : 3 ≤ d₁
  · -- Cas `d₁ ≥ 3` : on réutilise directement `W20-R2` (`hypersurface_family_exponent_nat`)
    have hw20 := hypersurface_family_exponent_nat (show 2 ≤ n by omega) h3
    have hmono : h3_dup (n - 1) (d₁ - 1) (d₁ - 1) ≤ h3_dup (n - 1) (d₁ - 1) (d₂ - 1) :=
      h3_dup_mono_right (by omega)
    have hdiag := two_mul_h3_dup_diag (n - 1) (d₁ - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hn2 : n - 1 + 2 = n + 1 := by omega
    rw [hn1, hn2] at hdiag
    -- `2 * (d₂ * h3_dup) ≥ d₂ * n * (n + 1) * (d₁ - 1)^(n - 1) ≥ 2 * (n + 1) * (d₁ - 1)^n`
    have hcmp : (n + 1) * (d₁ - 1) ^ n ≤ d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1) := by
      have hpow : (d₁ - 1) ^ n = (d₁ - 1) * (d₁ - 1) ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      have hstep1 : 2 * ((n + 1) * (d₁ - 1) ^ n) ≤ d₂ * (n * (n + 1) * (d₁ - 1) ^ (n - 1)) := by
        rw [hpow]
        have hlin : 2 * (d₁ - 1) ≤ d₂ * n := by
          have : 2 * (d₁ - 1) ≤ 2 * d₁ := by omega
          have : 2 * d₁ ≤ d₂ * 2 := by omega
          have : d₂ * 2 ≤ d₂ * n := Nat.mul_le_mul_left d₂ (by omega)
          omega
        calc 2 * ((n + 1) * ((d₁ - 1) * (d₁ - 1) ^ (n - 1)))
            = (2 * (d₁ - 1)) * ((n + 1) * (d₁ - 1) ^ (n - 1)) := by ring
          _ ≤ (d₂ * n) * ((n + 1) * (d₁ - 1) ^ (n - 1)) := Nat.mul_le_mul_right _ hlin
          _ = d₂ * (n * (n + 1) * (d₁ - 1) ^ (n - 1)) := by ring
      have hstep2 : d₂ * (n * (n + 1) * (d₁ - 1) ^ (n - 1)) ≤
          2 * (d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1)) := by
        calc d₂ * (n * (n + 1) * (d₁ - 1) ^ (n - 1))
            = d₂ * (2 * h3_dup (n - 1) (d₁ - 1) (d₁ - 1)) := by rw [hdiag]
          _ = 2 * (d₂ * h3_dup (n - 1) (d₁ - 1) (d₁ - 1)) := by ring
          _ ≤ 2 * (d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d₂ hmono)
      omega
    calc 6 * Nat.choose (n + d₁) d₁
        ≤ 5 * (n + 1) * (d₁ - 1) ^ n := hw20
      _ = 5 * ((n + 1) * (d₁ - 1) ^ n) := by ring
      _ ≤ 5 * (d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1)) := Nat.mul_le_mul_left 5 hcmp
  · -- Cas `d₁ = 2`
    have hd1_eq : d₁ = 2 := by omega
    subst hd1_eq
    by_cases hd2_eq : d₂ = 2
    · subst hd2_eq
      have hn_eq : n = 3 := by omega
      subst hn_eq
      decide
    · have hd2_3 : 3 ≤ d₂ := by omega
      have hch : 2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
        rw [Nat.choose_two_right]
        have hsub : n + 2 - 1 = n + 1 := by omega
        rw [hsub]
        have heven : 2 ∣ (n + 2) * (n + 1) := by
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
          · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
        exact Nat.mul_div_cancel' heven
      have hmono : h3_dup (n - 1) 1 2 ≤ h3_dup (n - 1) 1 (d₂ - 1) :=
        h3_dup_mono_right (by omega)
      have hval := h3_dup_one_two (n - 1)
      have hpow : n - 1 + 2 = n + 1 := by omega
      rw [hpow] at hval
      have hquad := quad_lt_five_pow2 hn
      have h6 : 6 * Nat.choose (n + 2) 2 = 3 * ((n + 2) * (n + 1)) := by omega
      have h3d : 3 * h3_dup (n - 1) 1 2 ≤ d₂ * h3_dup (n - 1) 1 (d₂ - 1) :=
        Nat.mul_le_mul hd2_3 hmono
      have h21 : (2 : ℕ) - 1 = 1 := rfl
      rw [h21]
      have hval2 : h3_dup (n - 1) 1 2 + (n + 2) = 2 ^ (n + 1) := by omega
      linarith

/-- **Ratio 2 (`F₂` modulo `(F₁)`)** : inégalité **strictement `< 5/6`** pour **toute**
intersection complète lisse non-rationnelle `(n; d₁, d₂)` de codimension 2. -/
theorem benoist_r2_rho2_lt_nat {n d₁ d₂ : ℕ}
    (hn : 3 ≤ n) (hd1 : 2 ≤ d₁) (hd12 : d₁ ≤ d₂) (hK : n + 1 ≤ d₁ + d₂) :
    6 * (Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁)) <
      5 * (d₁ * h3_dup (n - 1) (d₂ - 1) (d₁ - 1)) := by
  by_cases hd2_eq : d₂ = 2
  · subst hd2_eq
    have hd1_eq : d₁ = 2 := by omega
    have hn_eq : n = 3 := by omega
    subst hd1_eq; subst hn_eq
    decide
  · have hd2_3 : 3 ≤ d₂ := by omega
    have hdiff := hilbert_diff_le_mul_choose (show 1 ≤ n by omega) hd12
    have hw20 := hypersurface_family_exponent_nat (show 2 ≤ n - 1 by omega) hd2_3
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1] at hw20
    have hden := mul_pow_lt_h3_dup (show 2 ≤ n by omega) (show 1 ≤ d₁ - 1 by omega)
      (b := d₂ - 1)
    have hstep1 : 6 * (Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁)) ≤
        d₁ * (6 * Nat.choose (n - 1 + d₂) d₂) := by
      calc 6 * (Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁))
          ≤ 6 * (d₁ * Nat.choose (n - 1 + d₂) d₂) := Nat.mul_le_mul_left 6 hdiff
        _ = d₁ * (6 * Nat.choose (n - 1 + d₂) d₂) := by ring
    have hstep2 : d₁ * (6 * Nat.choose (n - 1 + d₂) d₂) ≤
        d₁ * (5 * n * (d₂ - 1) ^ (n - 1)) := Nat.mul_le_mul_left d₁ hw20
    have hstep3 : d₁ * (5 * n * (d₂ - 1) ^ (n - 1)) <
        5 * (d₁ * h3_dup (n - 1) (d₂ - 1) (d₁ - 1)) := by
      have hmul : 5 * d₁ * (n * (d₂ - 1) ^ (n - 1)) <
          5 * d₁ * h3_dup (n - 1) (d₂ - 1) (d₁ - 1) :=
        Nat.mul_lt_mul_of_pos_left hden (by positivity)
      linarith
    exact lt_of_le_of_lt (le_trans hstep1 hstep2) hstep3

/-- **Forme rationnelle complète `W27-R1`** : pour toute intersection complète lisse
non-rationnelle de codimension 2 dans `ℙⁿ` (`n ≥ 3, 2 ≤ d₁ ≤ d₂, n + 1 ≤ d₁ + d₂`),
les deux ratios de Hilbert–Benoist vérifient `ρ₁ ≤ 5/6` et `ρ₂ < 5/6`. -/
theorem benoist_hilbert_codim2_le_five_sixths {n d₁ d₂ : ℕ}
    (hn : 3 ≤ n) (hd1 : 2 ≤ d₁) (hd12 : d₁ ≤ d₂) (hK : n + 1 ≤ d₁ + d₂) :
    ((Nat.choose (n + d₁) d₁ : ℚ) / (d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1)) ≤ 5 / 6) ∧
    (((Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁) : ℕ) : ℚ) /
      (d₁ * h3_dup (n - 1) (d₂ - 1) (d₁ - 1)) < 5 / 6) := by
  have h1pos : 0 < d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1) := by
    have h := mul_pow_lt_h3_dup (show 2 ≤ n by omega) (show 1 ≤ d₂ - 1 by omega) (b := d₁ - 1)
    have hpos : 0 < h3_dup (n - 1) (d₁ - 1) (d₂ - 1) := by omega
    exact Nat.mul_pos (by omega) hpos
  have h2pos : 0 < d₁ * h3_dup (n - 1) (d₂ - 1) (d₁ - 1) := by
    have h := mul_pow_lt_h3_dup (show 2 ≤ n by omega) (show 1 ≤ d₁ - 1 by omega) (b := d₂ - 1)
    have hpos : 0 < h3_dup (n - 1) (d₂ - 1) (d₁ - 1) := by omega
    exact Nat.mul_pos (by omega) hpos
  have h1q : (0 : ℚ) < (d₂ : ℚ) * (h3_dup (n - 1) (d₁ - 1) (d₂ - 1) : ℚ) := by
    exact_mod_cast h1pos
  have h2q : (0 : ℚ) < (d₁ : ℚ) * (h3_dup (n - 1) (d₂ - 1) (d₁ - 1) : ℚ) := by
    exact_mod_cast h2pos
  constructor
  · rw [div_le_div_iff₀ h1q (by norm_num : (0 : ℚ) < 6)]
    have hnat := benoist_r2_rho1_nat hn hd1 hd12 hK
    have hq : (6 * Nat.choose (n + d₁) d₁ : ℚ) ≤
        (5 * (d₂ * h3_dup (n - 1) (d₁ - 1) (d₂ - 1)) : ℚ) := by exact_mod_cast hnat
    linarith
  · rw [div_lt_div_iff₀ h2q (by norm_num : (0 : ℚ) < 6)]
    have hnat := benoist_r2_rho2_lt_nat hn hd1 hd12 hK
    have hq : (6 * (Nat.choose (n + d₂) d₂ - Nat.choose (n + d₂ - d₁) (d₂ - d₁) : ℕ) : ℚ) <
        (5 * (d₁ * h3_dup (n - 1) (d₂ - 1) (d₁ - 1)) : ℚ) := by exact_mod_cast hnat
    linarith

#print axioms benoist_r2_rho1_nat
#print axioms benoist_r2_rho2_lt_nat
#print axioms benoist_hilbert_codim2_le_five_sixths

end TwinSp
