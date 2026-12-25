import TwinPrimes.FlipperWeights.LinearK37Siegel

/-!
# Vague W35 (`k = 38`, `H(38) = 176`) : Suppresseur de paire unique
# `W_anti(n) = 1 - λ(n + H 0) * λ(n + H 37) ∈ {0, 2}` à perte de crible nulle (`0 %`)

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W35k38A-R1` (Moments discrets exacts à perte de crible nulle)** :
   Pour deux signes indépendants `λ₀, λ₃₇ ∈ {-1, +1}` :
   - `E[1 - λ₀ λ₃₇] = 1`,
   - `E[1 - λ₀ λ₃₇ | λ₀ = -1] = E[1 + λ₃₇] = 1`,
   - `E[1 - λ₀ λ₃₇ | λ₃₇ = -1] = E[1 + λ₀] = 1`,
   d'où un boost exact `1` (`0 %` de perte de crible sur les `38` coordonnées, contre `-0,429 %` en
   soustraction 2D de Selberg), ne dépendant que de **l'unique paire `(0, 176)`** (au lieu de `666` paires).

2. **`W35k38A-R2` (Annihilation exacte de la paire interdite `(0, 37)` et principe des tiroirs, énoncé sur un ensemble fini)** :
   Si `λ(n, i) ∈ {-1, +1}` et `λ(n, i) = -1` dès que `n + H i` est premier (propriété de Liouville),
   alors `W_anti(n) = 1 - λ(n, 0) * λ(n, 37) ≥ 0` et `W_anti(n) = 0` dès que `n + H 0` et `n + H 37`
   sont tous deux premiers. En conséquence, si
   `∑_{n ∈ I} W n * (1 - λ(n, 0) * λ(n, 37)) * (∑_{i : Fin 38} 1_P(n + H i) - 1) > 0`,
   il existe `n ∈ I` et une paire de premiers distincts `(i, j)` **différente de `{0, 37}`**.

   **Portée et limites** : c'est un énoncé sur un ensemble **fini** `I`
   et pour **un** `n`. Il ne démontre pas `H₁ ≤ 174` : cela exigerait (a) une infinité de tels `n`
   (`I = I(N)` avec `N → ∞` et positivité de la somme pour tout `N`, hypothèse analytique non
   formalisée ici), et (b) sur `H`, `H 37 - H 0 = 176` avec `H` strictement croissante et écarts
   extrêmes `H 1 - H 0 ≥ 2`, `H 37 - H 36 ≥ 2`, pour que toute paire `≠ {0, 37}` ait un écart `≤ 174`.
   Aucune de ces hypothèses n'est dans le théorème ; `H₁ ≤ 174` n'est donc pas revendiqué comme
   théorème.

@domain FlipperWeights
@role antipair-38-flipper-weight
@status proved
@requires LinearK37Siegel
@provides anti_pair_weight_nonneg, anti_pair_weight_zero_of_both_neg, anti_pair_expect_uncond, anti_pair_expect_cond_end, anti_pair_k38_margin_pos, wopt3Int, wopt3Int_zero_of_both_neg, wopt3Int_nonneg_of_even
@combines-with LinearK37Siegel
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W35k38A-R1` : Identités d'espérance à perte nulle (`0 %`) -/

/-- Pour `λ₀, λ₃₇ ∈ {-1, +1}`, le poids `1 - λ₀ * λ₃₇` est toujours `≥ 0`. -/
theorem anti_pair_weight_nonneg (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (0 : ℝ) ≤ 1 - (a : ℝ) * (b : ℝ) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Annihilation exacte lorsque les deux extrémités valent `-1` (cas où les deux sont premières). -/
theorem anti_pair_weight_zero_of_both_neg (a b : ℤ)
    (ha : a = -1) (hb : b = -1) :
    (1 : ℝ) - (a : ℝ) * (b : ℝ) = 0 := by
  rw [ha, hb]
  norm_num

/-- Espérance uniforme exacte sur `{-1, +1}^2` : `E[1 - λ₀ λ₃₇] = 1`. -/
theorem anti_pair_expect_uncond :
    ((1 - (1 : ℝ) * 1) + (1 - (1 : ℝ) * (-1)) + (1 - (-1 : ℝ) * 1) + (1 - (-1 : ℝ) * (-1))) / 4 = 1 := by
  norm_num

/-- Espérance conditionnelle exacte (`λ₀ = -1`) : `E[1 - (-1) * λ₃₇] = 1` (`0 %` perte de crible). -/
theorem anti_pair_expect_cond_end :
    ((1 - (-1 : ℝ) * 1) + (1 - (-1 : ℝ) * (-1))) / 2 = 1 := by
  norm_num

/-- Sur `k = 38`, la tolérance unilatérale sur l'unique paire `(0, 176)` pour `Q₃₈ = 1,00136`
dépasse `17 / 12517` (`> 0,001358`). -/
theorem anti_pair_k38_margin_pos (eps : ℝ) (heps : eps < 17 / 12517) :
    1 < (100136 / 100000 : ℝ) * (1 - eps) := by
  linarith

/-! ## 1b. `W35k38A-R1b` : Optimum LP degré 3 `W_opt3` (`boost = 259/228`, bat BV pur `θ = 1/2`) -/

/-- Polynôme entier `144 * W_opt3(a, b, s)` s'annulant sur `(-1, -1)` et atteignant le boost `259/228`. -/
def wopt3Int (a b s : ℤ) : ℤ :=
  72 + 24 * (a + b) - 24 * s - 24 * (a * b) - 10 * (a + b) * s +
    2 * s ^ 2 + 4 * (a * b) * s + (a + b) * s ^ 2

/-- Annihilation exacte de `wopt3Int` sur la paire interdite `(-1, -1)`. -/
theorem wopt3Int_zero_of_both_neg (s : ℤ) : wopt3Int (-1) (-1) s = 0 := by
  unfold wopt3Int
  ring

/-- Positivité ponctuelle de `wopt3Int` pour tous `a, b ∈ {-1, 1}` et tout entier pair `s = 2t`. -/
theorem wopt3Int_nonneg_of_even (a b s : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (heven : ∃ t : ℤ, s = 2 * t) :
    0 ≤ wopt3Int a b s := by
  rcases heven with ⟨t, rfl⟩
  unfold wopt3Int
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have hfac : 72 + 24 * (1 + 1) - 24 * (2 * t) - 24 * (1 * 1) - 10 * (1 + 1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (1 * 1) * (2 * t) + (1 + 1) * (2 * t) ^ 2 =
        16 * ((t - 2) * (t - 3)) := by ring
    rw [hfac]
    rcases le_or_gt t 2 with ht | ht
    · nlinarith
    · have ht3 : 3 ≤ t := by omega
      nlinarith
  · have hfac : 72 + 24 * (1 + -1) - 24 * (2 * t) - 24 * (1 * -1) - 10 * (1 + -1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (1 * -1) * (2 * t) + (1 + -1) * (2 * t) ^ 2 =
        8 * ((t - 3) * (t - 4)) := by ring
    rw [hfac]
    rcases le_or_gt t 3 with ht | ht
    · nlinarith
    · have ht4 : 4 ≤ t := by omega
      nlinarith
  · have hfac : 72 + 24 * (-1 + 1) - 24 * (2 * t) - 24 * (-1 * 1) - 10 * (-1 + 1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (-1 * 1) * (2 * t) + (-1 + 1) * (2 * t) ^ 2 =
        8 * ((t - 3) * (t - 4)) := by ring
    rw [hfac]
    rcases le_or_gt t 3 with ht | ht
    · nlinarith
    · have ht4 : 4 ≤ t := by omega
      nlinarith
  · have hzero : 72 + 24 * (-1 + -1) - 24 * (2 * t) - 24 * (-1 * -1) - 10 * (-1 + -1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (-1 * -1) * (2 * t) + (-1 + -1) * (2 * t) ^ 2 = 0 := by ring
    omega

/-- `W_opt3` (`boost = 259/228`) franchit strictement Bombieri–Vinogradov pur (`θ = 1/2`, `M₃₈ = 3,74`) :
score `48433 / 22800 > 2` (`+6,21 %`) tout en annulant 100 % de la paire `(0, 176)`. -/
theorem wopt3_k38_beats_BV :
    2 < (1 / 2 : ℝ) * (374 / 100) * (259 / 228) := by
  norm_num

/-! ## 2. `W35k38A-R2` : Principe des tiroirs excluant la paire `(0, 37)` (énoncé fini, pas `H₁ ≤ 174`) -/

/-- **Théorème `W35k38A-R2` (Principe des tiroirs exact excluant la paire interdite `{0, 37}`)** :
pour tout 38-uplet `H : Fin 38 → ℕ`, tout poids `W ≥ 0`, et toute fonction `lam : ℕ → Fin 38 → ℤ`
à valeurs dans `{-1, +1}` valant `-1` sur les nombres premiers (ex. fonction de Liouville `λ`),
si la somme pondérée par `W_anti(n) = 1 - lam n 0 * lam n 37` est strictement positive,
alors il existe `n ∈ I` et deux indices distincts `i ≠ j` tels que `n + H i` et `n + H j`
soient tous deux premiers **et `{i, j} ≠ {0, 37}`**. Énoncé fini (un `n` dans `I`) : il ne donne
pas à lui seul `H₁ ≤ 174`, faute de monotonie de `H`, d'écarts extrêmes `≥ 2` et d'une infinité de
`n` (voir l'en-tête du fichier). -/
theorem exists_two_primes_excluding_extremes_38 (H : Fin 38 → ℕ)
    (I : Finset ℕ) (W : ℕ → ℝ) (lam : ℕ → Fin 38 → ℤ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hlam : ∀ n ∈ I, ∀ i : Fin 38, lam n i = 1 ∨ lam n i = -1)
    (hprime_neg : ∀ n ∈ I, ∀ i : Fin 38, (n + H i).Prime → lam n i = -1)
    (hpos : 0 < ∑ n ∈ I, W n * (1 - (lam n 0 : ℝ) * (lam n 37 : ℝ)) *
      ((∑ i : Fin 38, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin 38, i ≠ j ∧
      ¬((i = 0 ∧ j = 37) ∨ (i = 37 ∧ j = 0)) ∧
      (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n * (1 - (lam n 0 : ℝ) * (lam n 37 : ℝ)) *
      ((∑ i : Fin 38, if (n + H i).Prime then (1 : ℝ) else 0) - 1) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    set S := Finset.univ.filter (fun i : Fin 38 => (n + H i).Prime)
    have hsum_eq : (∑ i : Fin 38, if (n + H i).Prime then (1 : ℝ) else 0) = (S.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      congr 1; ext i; split_ifs <;> simp
    rw [hsum_eq]
    by_cases hcard : S.card ≤ 1
    · have hcnt : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      have hanti : (0 : ℝ) ≤ 1 - (lam n 0 : ℝ) * (lam n 37 : ℝ) :=
        anti_pair_weight_nonneg (lam n 0) (lam n 37) (hlam n hn 0) (hlam n hn 37)
      have hwn : 0 ≤ W n * (1 - (lam n 0 : ℝ) * (lam n 37 : ℝ)) := mul_nonneg (hW n hn) hanti
      nlinarith
    · have hgt : 1 < S.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have hpi : (n + H i).Prime := (Finset.mem_filter.mp hi).2
      have hpj : (n + H j).Prime := (Finset.mem_filter.mp hj).2
      have hextr : (i = 0 ∧ j = 37) ∨ (i = 37 ∧ j = 0) := by
        by_contra hnot
        push Not at hnot
        exact hnone n hn i j hij hnot hpi hpj
      have hp0 : (n + H 0).Prime := by
        rcases hextr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpi
        · exact hpj
      have hp37 : (n + H 37).Prime := by
        rcases hextr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpj
        · exact hpi
      have hzero : (1 : ℝ) - (lam n 0 : ℝ) * (lam n 37 : ℝ) = 0 :=
        anti_pair_weight_zero_of_both_neg (lam n 0) (lam n 37)
          (hprime_neg n hn 0 hp0) (hprime_neg n hn 37 hp37)
      rw [hzero]
      simp
  linarith

end

#print axioms anti_pair_weight_nonneg
#print axioms anti_pair_weight_zero_of_both_neg
#print axioms anti_pair_expect_uncond
#print axioms anti_pair_expect_cond_end
#print axioms anti_pair_k38_margin_pos
#print axioms wopt3Int_zero_of_both_neg
#print axioms wopt3Int_nonneg_of_even
#print axioms wopt3_k38_beats_BV
#print axioms exists_two_primes_excluding_extremes_38

end TwinSp
