import TwinPrimes.FlipperWeights.CubicK23

/-!
# Vague W35 (`k = 37`, `H(37) = 168 < 176`) : Basculeur quadratique d'ordre 2 pur
# `W(S) = (S - 5)(S - 7) = S² - 12 S + 35 ≥ 0`

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W35k37-R1` (Moments quadratiques discrets exacts sur `{-1, +1}^k` — ordre 2 uniquement)** :
   Pour `S = ∑_{j=1}^k λ_j` (`λ_j ∈ {-1, +1}` i.i.d. uniformes) et deux racines réelles `a, b` :
   - `E[(S - a)(S - b)] = k + a * b`,
   - `E[(S - a)(S - b) | λ₁ = -1] = k + a + b + a * b`,
   - `quadFlipperBoost k a b = (k + a + b + a * b) / (k + a * b)`.
   En particulier pour `k = 37, a = 5, b = 7` (`W(S) = (S - 5)(S - 7) = S² - 12 S + 35`) :
   - `E[W(S)] = 72`,
   - `E[W(S) | λ₁ = -1] = 84`,
   - Boost global LP exact : `84 / 72 = 7 / 6 ≈ 1,166667`.

2. **`W35k37-R2` (Critère Maynard–Tao paramétrique en `(θ, M₃₇)` pour `H(37) = 168 < 176`)** :
   Dès que `12 / 7 < θ * M₃₇`, on a `2 < θ * M₃₇ * (7 / 6)`. Instanciations exactes (`M₃₇ = 3,71`) :
   - Bombieri–Vinogradov pur (`θ = 1/2`) : `2597 / 1200 > 2` (marge `+8,21 %`),
   - OpenAI formalisé sans A4 (`θ = 21/40 = 0,525`) : `54537 / 24000 > 2` (marge `+13,62 %`),
   - Song–Yue (`θ = 0,533650`) : `> 2` (marge `+15,49 %`).

3. **`W35k37-R3` (Positivité ponctuelle par parité de `k = 37` et principe des tiroirs quadratique)** :
   Puisque `k = 37` est impair, `S = ∑_{i : Fin 37} λ_i` est impair pour tout `λ ∈ {-1, +1}^{37}`,
   donc `S ≠ 6` et `(S - 5)(S - 7) ≥ 0` partout sur `{-1, +1}^{37}` (sans être un carré).
   On en déduit le principe des tiroirs Maynard–Tao quadratique d'ordre 2 pur pour `k = 37`.

@domain FlipperWeights
@role quadratic-37-flipper-weight
@status proved
@requires CubicK23
@provides hypercubeExpect_quad_uncond, hypercubeExpect_quad_cond, quadFlipperBoost, hypercubeExpect_quad_ratio_eq, hypercubeExpect_quad_37_5_7_uncond, hypercubeExpect_quad_37_5_7_cond, quadFlipperBoost_37_5_7_eq, quad_flipper_37_beats_threshold
@combines-with LinearK37Siegel, CubicK23
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W35k37-R1` : Moments quadratiques discrets exacts sur `{-1, +1}^k` (ordre ≤ 2) -/

/-- **Identité de moment quadratique non conditionnelle sur `{-1, +1}^k`** :
`E[(S - a)(S - b)] = k + a * b`. N'utilise que les moments d'ordre `≤ 2`. -/
theorem hypercubeExpect_quad_uncond (k : ℕ) (a b : ℝ) :
    hypercubeExpect k (fun s => (s - a) * (s - b)) = (k : ℝ) + a * b := by
  have heq : (fun s : ℝ => (s - a) * (s - b)) =
      (fun s : ℝ => s ^ 2 + ((-(a + b)) * s + a * b)) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_const, hypercubeExpect_s2, hypercubeExpect_scale_s]
  ring

/-- **Identité de moment quadratique conditionnelle (`λ₁ = -1`, soit `S_{k+1} = S_k - 1`)** :
`E[(S - a)(S - b) | λ₁ = -1] = (k + 1) + a + b + a * b`. -/
theorem hypercubeExpect_quad_cond (k : ℕ) (a b : ℝ) :
    hypercubeExpect k (fun s => ((s - 1) - a) * ((s - 1) - b)) =
      ((k + 1 : ℕ) : ℝ) + a + b + a * b := by
  have heq : (fun s : ℝ => ((s - 1) - a) * ((s - 1) - b)) =
      (fun s : ℝ => s ^ 2 + ((-(a + b + 2)) * s + (a + 1) * (b + 1))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_const, hypercubeExpect_s2, hypercubeExpect_scale_s]
  push_cast
  ring

/-- Boost exact du poids quadratique `(S - a)(S - b)` sur `{-1, +1}^k`. -/
def quadFlipperBoost (k a b : ℝ) : ℝ :=
  (k + a + b + a * b) / (k + a * b)

/-- **Pont exact hypercube → `quadFlipperBoost`** : pour tout `n = k + 1`,
`E[(S - a)(S - b) | λ₁ = -1] / E[(S - a)(S - b)] = quadFlipperBoost (k + 1) a b`. -/
theorem hypercubeExpect_quad_ratio_eq (k : ℕ) (a b : ℝ) :
    hypercubeExpect k (fun s => ((s - 1) - a) * ((s - 1) - b)) /
    hypercubeExpect (k + 1) (fun s => (s - a) * (s - b)) =
      quadFlipperBoost ((k + 1 : ℕ) : ℝ) a b := by
  rw [hypercubeExpect_quad_cond, hypercubeExpect_quad_uncond]
  rfl

/-- Valeur exacte non conditionnelle pour `k = 37`, `W(S) = (S - 5)(S - 7)` : `E[W(S)] = 72`. -/
theorem hypercubeExpect_quad_37_5_7_uncond :
    hypercubeExpect 37 (fun s => (s - 5) * (s - 7)) = 72 := by
  rw [hypercubeExpect_quad_uncond]
  norm_num

/-- Valeur exacte conditionnelle (`λ₁ = -1`) pour `k = 37`, `W(S) = (S - 5)(S - 7)` : `E[W(S) | λ₁ = -1] = 84`. -/
theorem hypercubeExpect_quad_37_5_7_cond :
    hypercubeExpect 36 (fun s => ((s - 1) - 5) * ((s - 1) - 7)) = 84 := by
  rw [hypercubeExpect_quad_cond]
  norm_num

/-- Boost global LP exact pour `k = 37`, `W(S) = (S - 5)(S - 7)` : `84 / 72 = 7 / 6`. -/
theorem quadFlipperBoost_37_5_7_eq :
    quadFlipperBoost 37 5 7 = 7 / 6 := by
  unfold quadFlipperBoost
  norm_num

/-! ## 2. `W35k37-R2` : Critère Maynard–Tao paramétrique en `(θ, M₃₇)` pour `H(37) = 168 < 176` -/

/-- **Critère paramétrique Maynard–Tao quadratique d'ordre 2 pour `k = 37`** :
dès que `12 / 7 < θ * M`, le score pondéré `θ * M * (7 / 6)` dépasse strictement `2`. -/
theorem quad_flipper_37_beats_threshold (θ M : ℝ) (h : 12 / 7 < θ * M) :
    2 < θ * M * quadFlipperBoost 37 5 7 := by
  rw [quadFlipperBoost_37_5_7_eq]
  linarith

/-- Instanciation Bombieri–Vinogradov pur (`θ = 1/2`, `M₃₇ = 3,71`) : score `2597 / 1200 > 2` (`+8,21 %`). -/
theorem quad_flipper_37_beats_BV :
    2 < (1 / 2 : ℝ) * (371 / 100) * quadFlipperBoost 37 5 7 := by
  apply quad_flipper_37_beats_threshold
  norm_num

/-- Instanciation OpenAI formalisé sans A4 (`θ = 21/40 = 0,525`, `M₃₇ = 3,71`) : score `> 2` (`+13,62 %`). -/
theorem quad_flipper_37_beats_OpenAI :
    2 < (21 / 40 : ℝ) * (371 / 100) * quadFlipperBoost 37 5 7 := by
  apply quad_flipper_37_beats_threshold
  norm_num

/-- Instanciation Song–Yue (`θ = 0,533650`, `M₃₇ = 3,71`) : score `> 2` (`+15,49 %`). -/
theorem quad_flipper_37_beats_SongYue :
    2 < (533650 / 1000000 : ℝ) * (371 / 100) * quadFlipperBoost 37 5 7 := by
  apply quad_flipper_37_beats_threshold
  norm_num

/-! ## 3. `W35k37-R3` : Positivité ponctuelle sur `{-1, +1}^{37}` et principe des tiroirs -/

/-- Pour toute famille `lam : Fin 37 → ℤ` à valeurs dans `{-1, +1}`, la somme `∑ i, lam i` est impaire. -/
lemma odd_sum_pm_one_37 (lam : Fin 37 → ℤ) (hlam : ∀ i : Fin 37, lam i = 1 ∨ lam i = -1) :
    ∃ t : ℤ, ∑ i : Fin 37, lam i = 2 * t + 1 := by
  have heven : ∀ i : Fin 37, ∃ b : ℤ, lam i - 1 = 2 * b := by
    intro i
    rcases hlam i with h1 | hm1
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
  choose b hb using heven
  refine ⟨(∑ i : Fin 37, b i) + 18, ?_⟩
  have hsum : ∑ i : Fin 37, (lam i - 1) = 2 * ∑ i : Fin 37, b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hb i)
  have hsub : ∑ i : Fin 37, (lam i - 1) = (∑ i : Fin 37, lam i) - 37 := by
    rw [Finset.sum_sub_distrib]
    simp
  linarith

/-- Pour tout entier impair `m = 2t + 1`, `(m - 5)(m - 7) ≥ 0` dans `ℝ` (car `m ≠ 6`). -/
lemma quad_5_7_nonneg_of_odd_int (m : ℤ) (hodd : ∃ t : ℤ, m = 2 * t + 1) :
    0 ≤ ((m : ℝ) - 5) * ((m : ℝ) - 7) := by
  rcases hodd with ⟨t, rfl⟩
  have hz : (0 : ℤ) ≤ (2 * t + 1 - 5) * (2 * t + 1 - 7) := by
    rcases le_or_gt t 2 with ht | ht
    · nlinarith
    · have ht3 : 3 ≤ t := by omega
      nlinarith
  have hr : (0 : ℝ) ≤ (((2 * t + 1 - 5) * (2 * t + 1 - 7) : ℤ) : ℝ) := by
    exact_mod_cast hz
  push_cast at hr ⊢
  linarith

/-- **Positivité ponctuelle du poids quadratique sur `{-1, +1}^{37}`** :
pour tout `lam : Fin 37 → ℤ` à valeurs dans `{-1, +1}`,
`W(S) = (S - 5)(S - 7) = S² - 12 S + 35 ≥ 0`. -/
theorem quad_weight_37_nonneg (lam : Fin 37 → ℤ)
    (hlam : ∀ i : Fin 37, lam i = 1 ∨ lam i = -1) :
    0 ≤ ((∑ i : Fin 37, (lam i : ℝ)) - 5) * ((∑ i : Fin 37, (lam i : ℝ)) - 7) := by
  have hcast : (∑ i : Fin 37, (lam i : ℝ)) = ((∑ i : Fin 37, lam i : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  exact quad_5_7_nonneg_of_odd_int (∑ i : Fin 37, lam i) (odd_sum_pm_one_37 lam hlam)

/-- **Théorème `W35k37-R3` (Principe des tiroirs exact pour le poids quadratique d'ordre 2 sur `k = 37`)** :
si `∑_{n ∈ I} W n * (S n - 5)(S n - 7) * (∑_{i : Fin 37} 1_P(n + H i) - 1) > 0`
avec `W n ≥ 0` et `S n = ∑_{i : Fin 37} λ(n, i)` pour `λ(n, i) ∈ {-1, +1}`,
alors il existe `n ∈ I` et deux indices distincts `i ≠ j` tels que `n + H i` et `n + H j`
soient tous deux premiers. -/
theorem exists_two_primes_of_quad_flipper_37_pos (H : Fin 37 → ℕ)
    (I : Finset ℕ) (W : ℕ → ℝ) (lam : ℕ → Fin 37 → ℤ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hlam : ∀ n ∈ I, ∀ i : Fin 37, lam n i = 1 ∨ lam n i = -1)
    (hpos : 0 < ∑ n ∈ I, W n *
      (((∑ i : Fin 37, (lam n i : ℝ)) - 5) * ((∑ i : Fin 37, (lam n i : ℝ)) - 7)) *
      ((∑ i : Fin 37, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin 37, i ≠ j ∧ (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n *
      (((∑ i : Fin 37, (lam n i : ℝ)) - 5) * ((∑ i : Fin 37, (lam n i : ℝ)) - 7)) *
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
    have hquad : 0 ≤ ((∑ i : Fin 37, (lam n i : ℝ)) - 5) * ((∑ i : Fin 37, (lam n i : ℝ)) - 7) :=
      quad_weight_37_nonneg (lam n) (hlam n hn)
    have hwn : 0 ≤ W n *
        (((∑ i : Fin 37, (lam n i : ℝ)) - 5) * ((∑ i : Fin 37, (lam n i : ℝ)) - 7)) :=
      mul_nonneg (hW n hn) hquad
    nlinarith
  linarith

end

#print axioms hypercubeExpect_quad_uncond
#print axioms hypercubeExpect_quad_cond
#print axioms hypercubeExpect_quad_ratio_eq
#print axioms hypercubeExpect_quad_37_5_7_uncond
#print axioms hypercubeExpect_quad_37_5_7_cond
#print axioms quadFlipperBoost_37_5_7_eq
#print axioms quad_flipper_37_beats_threshold
#print axioms quad_flipper_37_beats_BV
#print axioms quad_flipper_37_beats_OpenAI
#print axioms quad_flipper_37_beats_SongYue
#print axioms quad_weight_37_nonneg
#print axioms exists_two_primes_of_quad_flipper_37_pos

end TwinSp
