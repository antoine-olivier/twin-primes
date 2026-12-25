import TwinPrimes.FlipperWeights.QuadraticK37

/-!
# Vague W35 (`k = 37`, `H(37) = 168 < 176`) : Réductions à peu de coordonnées (`W_lin`, `W_1(S_3)`)
# et seuils quantitatifs de caractère réel / zéro de Siegel `δ*(θ)` (zéro Chowla)

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W35k37S-R1` (Réductions à 1 coordonnée, sans corrélation d'ordre 2, ou à 3 paires)** :
   - Poids linéaire degré 1 à 1 coordonnée `1 - λ₁ ≥ 0` (ou symétrisé `37 - S ≥ 0`) :
     boost moyen sur 37 coordonnées **`38 / 37`** (`≈ 1,027027`), franchissant OpenAI `θ = 21/40`
     (`M₃₇ = 3,71`) et Song–Yue `θ = 0,533650` avec **zéro corrélation d'ordre 2**.
   - Poids quadratique à **3 coordonnées** `W₁(S₃) = (S₃ - 1)(S₃ - 3) ≥ 0` (seulement `3` paires
     au lieu de `666`) : `E[W₁(S₃)] = 6`, `E[W₁(S₃) | λ₁ = -1] = 10`, boost moyen sur 37 coordonnées
     **`39 / 37`** (`≈ 1,054054`), franchissant OpenAI `21/40` (`+2,65 %`) et Song–Yue `0,533650` (`+4,34 %`).
     Ce nombre de paires n'est pas minimal : `(1 - λ₁)(1 - λ₂) ≥ 0` n'utilise qu'une paire et donne
     le même boost moyen `39 / 37` (`2` sur deux coordonnées, `1` sur les `35` autres).

2. **`W35k37S-R2` (Seuils quantitatifs de caractère réel `χ mod D` sur `k = 37` — zéro Chowla)** :
   Pour tout caractère quadratique réel `χ mod D` (`D ≤ X^ε`, corrélations de paires prouvées par Weil)
   de taux d'exceptions `δ = P(χ(p) = +1)` :
   - Sur `W₅(S) = (S - 5)(S - 7)` : `E[W₅ | +1] = 60`, `B_quad(δ) = 7/6 - δ/3`,
     franchissant `2` dès `δ < 197/742` (`26,55 %` BV pur), `δ < 2179/5194` (`41,95 %` OpenAI `0,525`),
     `δ < 4694/10000` (`46,94 %` Song–Yue `0,533650`).
   - Sur le quartique pur `W₄(S) = (S² - 10 S)² ≥ 0` : `E[W₄] = 7733`, `E[W₄ | -1] = 9913`,
     `E[W₄ | +1] = 5553`, `B_quart(δ) = ((1 - δ) * 9913 + δ * 5553) / 7733`,
     franchissant `2` dès `δ < 584523/1617560` (`36,14 %` BV pur), `δ < 4524/10000` (`45,24 %` OpenAI),
     `δ < 4819/10000` (`48,19 %` Song–Yue).

3. **`W35k37S-R3` (Positivité ponctuelle de `W₁(S₃)` et principe des tiroirs sur `W₄(S)`)**.

@domain FlipperWeights
@role linear-37-siegel-flipper
@status proved
@requires QuadraticK37
@provides linear_flipper_37_beats_OpenAI, linear_flipper_37_beats_SongYue, hypercubeExpect_quad_3_1_3_uncond, hypercubeExpect_quad_3_1_3_cond, subset3_quad_boost_37_eq, subset3_quad_37_beats_OpenAI, subset3_quad_37_beats_SongYue, hypercubeExpect_quad_cond_pos
@combines-with AntiPairK38, QuadraticK37
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W35k37S-R1` : Réductions à 1 coordonnée (`38/37`) et 3 coordonnées (`39/37`) -/

/-- Boost moyen sur 37 coordonnées du poids linéaire degré 1 `1 - λ₁` (ou `37 - S`) : `38 / 37`. -/
theorem linear_flipper_37_beats_OpenAI :
    2 < (21 / 40 : ℝ) * (371 / 100) * (38 / 37) := by
  norm_num

/-- Boost moyen `38 / 37` du poids linéaire degré 1 sous Song–Yue (`θ = 0,533650`, `M₃₇ = 3,71`). -/
theorem linear_flipper_37_beats_SongYue :
    2 < (533650 / 1000000 : ℝ) * (371 / 100) * (38 / 37) := by
  norm_num

/-- Moments exacts du poids quadratique à 3 coordonnées `W₁(S₃) = (S₃ - 1)(S₃ - 3)`. -/
theorem hypercubeExpect_quad_3_1_3_uncond :
    hypercubeExpect 3 (fun s => (s - 1) * (s - 3)) = 6 := by
  rw [hypercubeExpect_quad_uncond]
  norm_num

theorem hypercubeExpect_quad_3_1_3_cond :
    hypercubeExpect 2 (fun s => ((s - 1) - 1) * ((s - 1) - 3)) = 10 := by
  rw [hypercubeExpect_quad_cond]
  norm_num

/-- Boost moyen sur 37 coordonnées de `W₁(S₃)` (`3` coordonnées boostées à `10/6 = 5/3`, `34` à `1`) : `39 / 37`. -/
theorem subset3_quad_boost_37_eq :
    (3 * quadFlipperBoost 3 1 3 + 34) / 37 = (39 / 37 : ℝ) := by
  unfold quadFlipperBoost
  norm_num

theorem subset3_quad_37_beats_OpenAI :
    2 < (21 / 40 : ℝ) * (371 / 100) * ((3 * quadFlipperBoost 3 1 3 + 34) / 37) := by
  rw [subset3_quad_boost_37_eq]
  norm_num

theorem subset3_quad_37_beats_SongYue :
    2 < (533650 / 1000000 : ℝ) * (371 / 100) * ((3 * quadFlipperBoost 3 1 3 + 34) / 37) := by
  rw [subset3_quad_boost_37_eq]
  norm_num

/-! ## 2. `W35k37S-R2` : Seuils quantitatifs de caractère réel / zéro de Siegel `δ*(θ)` sur `k = 37` -/

/-- **Identité de moment quadratique conditionnelle (`χ₁ = +1`, soit `S_{k+1} = S_k + 1`)** :
`E[(S - a)(S - b) | χ₁ = +1] = (k + 1) - a - b + a * b`. -/
theorem hypercubeExpect_quad_cond_pos (k : ℕ) (a b : ℝ) :
    hypercubeExpect k (fun s => ((s + 1) - a) * ((s + 1) - b)) =
      ((k + 1 : ℕ) : ℝ) - a - b + a * b := by
  have heq : (fun s : ℝ => ((s + 1) - a) * ((s + 1) - b)) =
      (fun s : ℝ => s ^ 2 + ((2 - a - b) * s + (1 - a) * (1 - b))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_const, hypercubeExpect_s2, hypercubeExpect_scale_s]
  push_cast
  ring

/-- Valeur exacte conditionnelle (`χ₁ = +1`) pour `k = 37`, `W₅(S) = (S - 5)(S - 7)` : `60`. -/
theorem hypercubeExpect_quad_37_5_7_cond_pos :
    hypercubeExpect 36 (fun s => ((s + 1) - 5) * ((s + 1) - 7)) = 60 := by
  rw [hypercubeExpect_quad_cond_pos]
  norm_num

/-- Boost quadratique `W₅` sous taux d'exceptions `δ = P(χ(p) = +1)`. -/
def quadSiegelBoost37 (δ : ℝ) : ℝ :=
  ((1 - δ) * 84 + δ * 60) / 72

theorem quadSiegelBoost37_eq (δ : ℝ) :
    quadSiegelBoost37 δ = 7 / 6 - δ / 3 := by
  unfold quadSiegelBoost37
  ring

theorem quadSiegel37_beats_BV (δ : ℝ) (hδ : δ < 197 / 742) :
    2 < (1 / 2 : ℝ) * (371 / 100) * quadSiegelBoost37 δ := by
  rw [quadSiegelBoost37_eq]
  linarith

theorem quadSiegel37_beats_OpenAI (δ : ℝ) (hδ : δ < 2179 / 5194) :
    2 < (21 / 40 : ℝ) * (371 / 100) * quadSiegelBoost37 δ := by
  rw [quadSiegelBoost37_eq]
  linarith

theorem quadSiegel37_beats_SongYue (δ : ℝ) (hδ : δ < 4694 / 10000) :
    2 < (533650 / 1000000 : ℝ) * (371 / 100) * quadSiegelBoost37 δ := by
  rw [quadSiegelBoost37_eq]
  linarith

/-- Moments exacts du poids quartique pur `W₄(S) = (S² - 10 S)² ≥ 0` sur `{-1, +1}^{37}` :
`E[W₄] = 7733`, `E[W₄ | -1] = 9913`, `E[W₄ | +1] = 5553`. -/
theorem hypercubeExpect_quartic_37_10_uncond :
    hypercubeExpect 37 (fun s => (s ^ 2 - 10 * s) ^ 2) = 7733 := by
  rw [hypercubeExpect_quartic_uncond]
  norm_num

theorem hypercubeExpect_quartic_37_10_cond_neg :
    hypercubeExpect 36 (fun s => ((s - 1) ^ 2 - 10 * (s - 1)) ^ 2) = 9913 := by
  have heq : (fun s : ℝ => ((s - 1) ^ 2 - 10 * (s - 1)) ^ 2) =
      (fun s : ℝ => s ^ 4 + ((-24 : ℝ) * s ^ 3 + ((166 : ℝ) * s ^ 2 + ((-264 : ℝ) * s + 121)))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s4, hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  norm_num

theorem hypercubeExpect_quartic_37_10_cond_pos :
    hypercubeExpect 36 (fun s => ((s + 1) ^ 2 - 10 * (s + 1)) ^ 2) = 5553 := by
  have heq : (fun s : ℝ => ((s + 1) ^ 2 - 10 * (s + 1)) ^ 2) =
      (fun s : ℝ => s ^ 4 + ((-16 : ℝ) * s ^ 3 + ((46 : ℝ) * s ^ 2 + ((144 : ℝ) * s + 81)))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s4, hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  norm_num

/-- Boost quartique `W₄(S) = (S² - 10 S)²` sous taux d'exceptions `δ = P(χ(p) = +1)`. -/
def quarticSiegelBoost37 (δ : ℝ) : ℝ :=
  ((1 - δ) * 9913 + δ * 5553) / 7733

theorem quarticSiegel37_beats_BV (δ : ℝ) (hδ : δ < 584523 / 1617560) :
    2 < (1 / 2 : ℝ) * (371 / 100) * quarticSiegelBoost37 δ := by
  unfold quarticSiegelBoost37
  linarith

theorem quarticSiegel37_beats_OpenAI (δ : ℝ) (hδ : δ < 4524 / 10000) :
    2 < (21 / 40 : ℝ) * (371 / 100) * quarticSiegelBoost37 δ := by
  unfold quarticSiegelBoost37
  linarith

theorem quarticSiegel37_beats_SongYue (δ : ℝ) (hδ : δ < 4819 / 10000) :
    2 < (533650 / 1000000 : ℝ) * (371 / 100) * quarticSiegelBoost37 δ := by
  unfold quarticSiegelBoost37
  linarith

/-! ## 3. `W35k37S-R3` : Positivité ponctuelle de `W₁(S₃)` et principe des tiroirs `W₄` -/

/-- Pour `lam : Fin 3 → ℤ` à valeurs dans `{-1, +1}`, `(∑ i, lam i - 1)(∑ i, lam i - 3) ≥ 0`. -/
theorem quad_weight_3_1_3_nonneg (lam : Fin 3 → ℤ)
    (hlam : ∀ i : Fin 3, lam i = 1 ∨ lam i = -1) :
    0 ≤ ((∑ i : Fin 3, (lam i : ℝ)) - 1) * ((∑ i : Fin 3, (lam i : ℝ)) - 3) := by
  have heven : ∀ i : Fin 3, ∃ b : ℤ, lam i - 1 = 2 * b := by
    intro i
    rcases hlam i with h1 | hm1
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
  choose b hb using heven
  set t : ℤ := (∑ i : Fin 3, b i) + 1
  have hsum : ∑ i : Fin 3, (lam i - 1) = 2 * ∑ i : Fin 3, b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hb i)
  have hsub : ∑ i : Fin 3, (lam i - 1) = (∑ i : Fin 3, lam i) - 3 := by
    rw [Finset.sum_sub_distrib]
    simp
  have hodd : ∑ i : Fin 3, lam i = 2 * t + 1 := by
    dsimp [t]; linarith
  have hz : (0 : ℤ) ≤ (2 * t + 1 - 1) * (2 * t + 1 - 3) := by
    rcases le_or_gt t 0 with ht | ht
    · nlinarith
    · have ht1 : 1 ≤ t := by omega
      nlinarith
  have hr : (0 : ℝ) ≤ (((2 * t + 1 - 1) * (2 * t + 1 - 3) : ℤ) : ℝ) := by
    exact_mod_cast hz
  have hcast : (∑ i : Fin 3, (lam i : ℝ)) = ((∑ i : Fin 3, lam i : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hodd]
  push_cast at hr ⊢
  linarith

/-- **Principe des tiroirs exact pour le poids quartique `W₄(S) = (S² - 10 S)² ≥ 0` sur `k = 37`** :
si `∑_{n ∈ I} W n * (S n ^ 2 - 10 * S n)² * (∑_{i : Fin 37} 1_P(n + H i) - 1) > 0`
avec `W n ≥ 0`, alors il existe `n ∈ I` et deux indices distincts `i ≠ j` tels que
`n + H i` et `n + H j` soient tous deux premiers. -/
theorem exists_two_primes_of_quartic_37_pos (H : Fin 37 → ℕ)
    (I : Finset ℕ) (W S : ℕ → ℝ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hpos : 0 < ∑ n ∈ I, W n * (S n ^ 2 - 10 * S n) ^ 2 *
      ((∑ i : Fin 37, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin 37, i ≠ j ∧ (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n * (S n ^ 2 - 10 * S n) ^ 2 *
      ((∑ i : Fin 37, if (n + H i).Prime then (1 : ℝ) else 0) - 1) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    have hcnt : (∑ i : Fin 37, if (n + H i).Prime then (1 : ℝ) else 0) ≤ 1 := by
      have hcard : (Finset.univ.filter (fun i : Fin 37 => (n + H i).Prime)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        by_contra hne
        exact hnone n hn i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hsum_eq : (∑ i : Fin 37, if (n + H i).Prime then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun i : Fin 37 => (n + H i).Prime)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        congr 1; ext i; split_ifs <;> simp
      rw [hsum_eq]
      exact_mod_cast hcard
    have hwn : 0 ≤ W n * (S n ^ 2 - 10 * S n) ^ 2 := mul_nonneg (hW n hn) (sq_nonneg _)
    nlinarith
  linarith

end

#print axioms linear_flipper_37_beats_OpenAI
#print axioms linear_flipper_37_beats_SongYue
#print axioms hypercubeExpect_quad_3_1_3_uncond
#print axioms hypercubeExpect_quad_3_1_3_cond
#print axioms subset3_quad_boost_37_eq
#print axioms subset3_quad_37_beats_OpenAI
#print axioms subset3_quad_37_beats_SongYue
#print axioms hypercubeExpect_quad_cond_pos
#print axioms hypercubeExpect_quad_37_5_7_cond_pos
#print axioms quadSiegelBoost37_eq
#print axioms quadSiegel37_beats_BV
#print axioms quadSiegel37_beats_OpenAI
#print axioms quadSiegel37_beats_SongYue
#print axioms hypercubeExpect_quartic_37_10_uncond
#print axioms hypercubeExpect_quartic_37_10_cond_neg
#print axioms hypercubeExpect_quartic_37_10_cond_pos
#print axioms quarticSiegel37_beats_BV
#print axioms quarticSiegel37_beats_OpenAI
#print axioms quarticSiegel37_beats_SongYue
#print axioms quad_weight_3_1_3_nonneg
#print axioms exists_two_primes_of_quartic_37_pos

end TwinSp
