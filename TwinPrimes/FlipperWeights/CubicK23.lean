import TwinPrimes.FlipperWeights.QuarticK23

/-!
# Vague W35 : Basculeur cubique de Liouville d'ordre 3 pur `(23 - S)(2S - 7)²` et `(23 - S)(S - 4)²`
# pour `k = 23`, diamètre `H(23) = 94` : comparaison au seuil Bombieri–Vinogradov pur (`θ = 1/2`), modèle i.i.d.

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W35-R1` (Moments cubiques discrets exacts sur `{-1, +1}^k` — ordre 3 uniquement, zéro moment d'ordre 4)** :
   Pour `S = ∑_{j=1}^k λ_j` (`λ_j ∈ {-1, +1}` i.i.d. uniformes), le poids cubique positif non-carré
   `W_r(S) = (k - S) * (S - r)² ≥ 0` (toujours `≥ 0` car `S ≤ k`) vérifie :
   - `E[(k - S)(S - r)²] = k * (k + r² + 2r)`,
   - `E[(k - S)(S - r)² | λ₁ = -1] = k² + k r² + 4 k r + 3k - 2 + r²`,
   - `B₃(k, r) = (k² + k r² + 4 k r + 3k - 2 + r²) / (k * (k + r² + 2r))`.

2. **`W35-R2` (Comparaison au seuil Bombieri–Vinogradov `θ = 1/2` à `k = 23`, diamètre `H(23) = 94`, à l'ordre 3, modèle i.i.d.)** :
   Alors que `W34` utilisait un carré de degré 4 `(S² - 8S)²` (moments d'ordre 4), les poids cubiques purs
   - **`(23 - S)(2S - 7)²`** (`r = 7/2`) : `B₃(23, 7/2) = 4848 / 3887 ≈ 1,24723`, score BV `≈ 2,04422 > 2` (`+2,21 %`),
   - **`(23 - S)(S - 4)²`** (`r = 4`, 100 % entiers unitaires) : `B₃(23, 4) = 1348 / 1081 ≈ 1,24699`, score BV `≈ 2,04382 > 2` (`+2,19 %`),
   franchissent strictement Bombieri–Vinogradov pur dans le modèle de signes i.i.d., avec des moments d'**ordre 3** au plus.
   Portée : aucun énoncé de la conjecture de Chowla n'est formalisé ici, ni son lien avec ces moments.
   Le passage à des écarts récurrents entre premiers demanderait la positivité de la somme de `W35-R3`
   sur des ensembles arbitrairement loin, pour un `23`-uplet admissible injectif ; elle n'est pas démontrée.

3. **`W35-R3` (Positivité ponctuelle sur `{-1, +1}^k` et principe des tiroirs Maynard–Tao cubique d'ordre 3)** :
   Pour tout `k`-uplet `H : Fin k → ℕ`, toute fonction `S n ≤ k` et tout poids `W n ≥ 0`, si
   `∑_{n ∈ I} W n * ((k : ℝ) - S n) * (S n - r)² * (∑_i 1_P(n + H i) - 1) > 0`,
   alors il existe `n ∈ I` et deux indices distincts `i ≠ j` tels que `n + H i` et `n + H j` sont tous deux premiers.

@domain FlipperWeights
@role cubic-23-flipper-weight
@status proved
@requires QuarticK23
@provides hypercubeExpect_cubic_uncond, hypercubeExpect_cubic_cond, cubicFlipperBoost, hypercubeExpect_cubic_ratio_eq, cubicFlipperBoost_23_7halves_eq, cubic_flipper_23_7halves_beats_BV, cubicFlipperBoost_23_4_eq, cubic_flipper_23_4_beats_BV
@combines-with QuadraticK37, QuarticK23
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W35-R1` : Moments cubiques discrets exacts sur `{-1, +1}^k` (ordre ≤ 3) -/

/-- **Identité de moment cubique non conditionnelle sur `{-1, +1}^k`** :
`E[(k - S)(S - r)²] = k * (k + r² + 2r)`. N'utilise que les moments d'ordre `≤ 3`. -/
theorem hypercubeExpect_cubic_uncond (k : ℕ) (r : ℝ) :
    hypercubeExpect k (fun s => ((k : ℝ) - s) * (s - r) ^ 2) =
      (k : ℝ) * ((k : ℝ) + r ^ 2 + 2 * r) := by
  have heq : (fun s : ℝ => ((k : ℝ) - s) * (s - r) ^ 2) =
      (fun s : ℝ => (-1 : ℝ) * s ^ 3 + (((k : ℝ) + 2 * r) * s ^ 2 +
        ((-2 * (k : ℝ) * r - r ^ 2) * s + (k : ℝ) * r ^ 2))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  ring

/-- **Identité de moment cubique conditionnelle (`λ₁ = -1`, soit `S_{k+1} = S_k - 1`)** :
`E[(n - S)(S - r)² | λ₁ = -1] = n² + n r² + 4 n r + 3n - 2 + r²` pour `n = k + 1`. -/
theorem hypercubeExpect_cubic_cond (k : ℕ) (r : ℝ) :
    hypercubeExpect k (fun s => (((k + 1 : ℕ) : ℝ) - (s - 1)) * ((s - 1) - r) ^ 2) =
      ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) * r ^ 2 +
      4 * ((k + 1 : ℕ) : ℝ) * r + 3 * ((k + 1 : ℕ) : ℝ) - 2 + r ^ 2 := by
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have heq : (fun s : ℝ => (n - (s - 1)) * ((s - 1) - r) ^ 2) =
      (fun s : ℝ => (-1 : ℝ) * s ^ 3 + ((n + 3 + 2 * r) * s ^ 2 +
        ((-2 * n - 3 - 2 * n * r - 4 * r - r ^ 2) * s +
         (n + 1 + 2 * n * r + 2 * r + n * r ^ 2 + r ^ 2)))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  have hn : n = (k : ℝ) + 1 := by simp [n]
  rw [hn]
  ring

/-- Boost exact du poids cubique non-carré `(k - S) * (S - r)² ≥ 0` sur `{-1, +1}^k`. -/
def cubicFlipperBoost (k r : ℝ) : ℝ :=
  (k ^ 2 + k * r ^ 2 + 4 * k * r + 3 * k - 2 + r ^ 2) / (k * (k + r ^ 2 + 2 * r))

/-- **Pont exact hypercube → `cubicFlipperBoost`** : pour tout `n = k + 1 ≥ 1` et `r ≥ 0`,
le rapport exact `E[(n - S)(S - r)² | λ₁ = -1] / E[(n - S)(S - r)²]` vaut `cubicFlipperBoost (k + 1) r`. -/
theorem hypercubeExpect_cubic_ratio_eq (k : ℕ) (r : ℝ) :
    hypercubeExpect k (fun s => (((k + 1 : ℕ) : ℝ) - (s - 1)) * ((s - 1) - r) ^ 2) /
    hypercubeExpect (k + 1) (fun s => (((k + 1 : ℕ) : ℝ) - s) * (s - r) ^ 2) =
      cubicFlipperBoost ((k + 1 : ℕ) : ℝ) r := by
  rw [hypercubeExpect_cubic_cond, hypercubeExpect_cubic_uncond]
  rfl

/-! ## 2. `W35-R2` : Comparaison au seuil Bombieri–Vinogradov (`θ = 1/2`) à `k = 23` à l'ordre 3 pur, modèle i.i.d. -/

/-- Pour `k = 23` et `r = 7/2` (polynôme cubique entier `(23 - S)(2S - 7)²`), `B₃(23, 7/2) = 4848 / 3887`. -/
theorem cubicFlipperBoost_23_7halves_eq :
    cubicFlipperBoost 23 (7 / 2) = 4848 / 3887 := by
  unfold cubicFlipperBoost
  norm_num

/-- **Théorème `W35-R2a` (Franchissement strict du seuil BV pur `θ = 1/2` à l'ordre 3 par `(23 - S)(2S - 7)²`)** :
à `k = 23`, `θ = 1/2`, `M₂₃ = 3,278`, `cubicFlipperBoost 23 (7/2) = 4848 / 3887` donne `2,04422 > 2` (`+2,21 %`). -/
theorem cubic_flipper_23_7halves_beats_BV :
    2 < (1 / 2 : ℝ) * (3278 / 1000) * cubicFlipperBoost 23 (7 / 2) := by
  rw [cubicFlipperBoost_23_7halves_eq]
  norm_num

/-- Pour `k = 23` et `r = 4` (polynôme cubique entier unitaire `(23 - S)(S - 4)²`), `B₃(23, 4) = 1348 / 1081`. -/
theorem cubicFlipperBoost_23_4_eq :
    cubicFlipperBoost 23 4 = 1348 / 1081 := by
  unfold cubicFlipperBoost
  norm_num

/-- **Théorème `W35-R2b` (Franchissement strict du seuil BV pur `θ = 1/2` à l'ordre 3 par `(23 - S)(S - 4)²`)** :
à `k = 23`, `θ = 1/2`, `M₂₃ = 3,278`, `cubicFlipperBoost 23 4 = 1348 / 1081` donne `2,04382 > 2` (`+2,19 %`). -/
theorem cubic_flipper_23_4_beats_BV :
    2 < (1 / 2 : ℝ) * (3278 / 1000) * cubicFlipperBoost 23 4 := by
  rw [cubicFlipperBoost_23_4_eq]
  norm_num

/-! ## 3. `W35-R3` : Positivité ponctuelle sur `{-1, +1}^k` et principe des tiroirs cubique -/

/-- **Positivité ponctuelle du poids cubique** : pour toute famille `lam : Fin k → ℝ` bornée par `1`
(en particulier `lam i = λ(n + h_i) ∈ {-1, +1}`), on a `((k : ℝ) - ∑ i, lam i) * (∑ i, lam i - r)² ≥ 0`. -/
theorem cubic_weight_nonneg_of_sum_le {k : ℕ} (lam : Fin k → ℝ)
    (hlam : ∀ i : Fin k, lam i ≤ 1) (r : ℝ) :
    0 ≤ ((k : ℝ) - ∑ i : Fin k, lam i) * ((∑ i : Fin k, lam i) - r) ^ 2 := by
  have hsum : ∑ i : Fin k, lam i ≤ (k : ℝ) := by
    calc ∑ i : Fin k, lam i
        ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hlam i)
      _ = (k : ℝ) := by simp
  exact mul_nonneg (sub_nonneg.mpr hsum) (sq_nonneg _)

/-- **Théorème `W35-R3` (Principe des tiroirs exact pour le poids cubique d'ordre 3 `(k - S n) * (S n - r)² ≥ 0`)** :
si la somme pondérée `∑_{n ∈ I} W n * ((k : ℝ) - S n) * (S n - r)² * (∑_{i : Fin k} 1_P(n + H i) - 1) > 0`
avec `W n ≥ 0` et `S n ≤ k`, alors il existe `n ∈ I` et deux indices distincts `i ≠ j` tels que
`n + H i` et `n + H j` soient tous deux premiers. -/
theorem exists_two_primes_of_cubic_flipper_pos {k : ℕ} (H : Fin k → ℕ)
    (I : Finset ℕ) (W S : ℕ → ℝ) (r : ℝ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hS : ∀ n ∈ I, S n ≤ (k : ℝ))
    (hpos : 0 < ∑ n ∈ I, W n * (((k : ℝ) - S n) * (S n - r) ^ 2) *
      ((∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin k, i ≠ j ∧ (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n * (((k : ℝ) - S n) * (S n - r) ^ 2) *
      ((∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) - 1) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    have hcnt : (∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) ≤ 1 := by
      have hcard : (Finset.univ.filter (fun i : Fin k => (n + H i).Prime)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        by_contra hne
        exact hnone n hn i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hsum_eq : (∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun i : Fin k => (n + H i).Prime)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        congr 1; ext i; split_ifs <;> simp
      rw [hsum_eq]
      exact_mod_cast hcard
    have hcub : 0 ≤ ((k : ℝ) - S n) * (S n - r) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hS n hn)) (sq_nonneg _)
    have hwn : 0 ≤ W n * (((k : ℝ) - S n) * (S n - r) ^ 2) := mul_nonneg (hW n hn) hcub
    nlinarith
  linarith

end

#print axioms hypercubeExpect_cubic_uncond
#print axioms hypercubeExpect_cubic_cond
#print axioms hypercubeExpect_cubic_ratio_eq
#print axioms cubicFlipperBoost_23_7halves_eq
#print axioms cubic_flipper_23_7halves_beats_BV
#print axioms cubicFlipperBoost_23_4_eq
#print axioms cubic_flipper_23_4_beats_BV
#print axioms cubic_weight_nonneg_of_sum_le
#print axioms exists_two_primes_of_cubic_flipper_pos

end TwinSp
