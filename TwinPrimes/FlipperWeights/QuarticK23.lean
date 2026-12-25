import TwinPrimes.TwistedWeights.SexticEisenstein

/-!
# Vague W34 : Basculeur de Liouville quartique `(S² - 8S)²` pour `k = 23`, diamètre `H(23) = 94` : comparaison au seuil Bombieri–Vinogradov pur (`θ = 1/2`), modèle i.i.d.

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W34-R1` (Formule fermée universelle du boost quartique `B₄(k, c)` et optimum exact `1 + √(3k - 2) / k`)** :
   Pour `S = ∑_{j=1}^k λ_j` (`λ_j ∈ {-1, +1}` i.i.d. uniformes), le poids positif carré `P(S)² = (S² - c * S)² ≥ 0`
   vérifie :
   - `E[(S² - c S)²] = k (3k - 2) + c² k`,
   - `E[(S² - c S)² | λ₁ = -1] = k (3k - 2) + c² k + 2 c (3k - 2)`,
   - `B₄(k, c) = 1 + 2 c (3k - 2) / (k (3k - 2) + c² k) ≤ 1 + √(3k - 2) / k` (AM-GM exact, atteint en `c = √(3k - 2)`).

2. **`W34-R2` (Comparaison au seuil Bombieri–Vinogradov `θ = 1/2` pour `k = 23`, diamètre `H(23) = 94`, modèle i.i.d.)** :
   - Le basculeur quadratique `(1 - β S)²` (`B₂(23) = 1 + 1/√23 ≈ 1,20851`) échoue strictement sous BV pur
     (`(1/2) * 3,278 * (1 + 1/√23) < 2`).
   - Le basculeur quartique entier **`(S² - 8 S)²`** (`c = 8`, zéro irrationnelle) atteint le boost rationnel exact
     **`B₄(23, 8) = 4085 / 3013 ≈ 1,35579`** et franchit strictement le seuil BV pur :
     **`(1/2) * (3278 / 1000) * (4085 / 3013) > 2`** (`≈ 2,22214 > 2`, marge `+11,1 %` !).
   Portée : comparaison numérique dans le modèle de signes i.i.d. Aucun énoncé de la conjecture de Chowla
   n'est formalisé ici. Le passage à des écarts récurrents entre premiers demanderait la positivité de la
   somme de `W34-R3` sur des ensembles arbitrairement loin ; elle n'est pas démontrée.

3. **`W34-R3` (Principe des tiroirs Maynard–Tao pondéré par `(S² - 8 S)² ≥ 0`)** :
   Pour tout `k`-uplet `H : Fin k → ℕ` et tout poids `W ≥ 0`, si
   `∑_{n ∈ I} W n * (S n ^ 2 - 8 * S n) ^ 2 * (∑_{i} 1_P(n + H i) - 1) > 0`,
   alors il existe `n ∈ I` et deux indices distincts `i ≠ j` tels que `n + H i` et `n + H j` sont tous deux premiers.

@domain FlipperWeights
@role quartic-23-flipper-weight
@status proved
@requires SexticEisenstein
@provides hypercubeExpect, hypercubeExpect_const, hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_s, hypercubeExpect_s2, hypercubeExpect_scale_s, hypercubeExpect_s3
@combines-with CubicK23, SexticEisenstein
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W34-R1` : Moments discrets exacts sur `{-1, +1}^k` et boost quartique universel `B₄(k, c)` -/

/-- Espérance exacte sur l'hypercube discret `{-1, +1}^k` muni de la mesure uniforme
(`S₀ = 0`, `S_{k+1} = S_k ± 1` avec probabilité `1/2` chacun). -/
def hypercubeExpect : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | k + 1, f => (hypercubeExpect k (fun s => f (s + 1)) + hypercubeExpect k (fun s => f (s - 1))) / 2

lemma hypercubeExpect_const (k : ℕ) (a : ℝ) : hypercubeExpect k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hypercubeExpect, ih]

lemma hypercubeExpect_add (k : ℕ) (f g : ℝ → ℝ) :
    hypercubeExpect k (fun s => f s + g s) = hypercubeExpect k f + hypercubeExpect k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [hypercubeExpect, ih]
    ring

lemma hypercubeExpect_mul_const (k : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    hypercubeExpect k (fun s => a * f s) = a * hypercubeExpect k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [hypercubeExpect, ih]
    ring

lemma hypercubeExpect_s (k : ℕ) : hypercubeExpect k (fun s => s) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : hypercubeExpect k (fun s => s + 1) = hypercubeExpect k (fun s => s) + 1 := by
      rw [hypercubeExpect_add, hypercubeExpect_const]
    have h2 : hypercubeExpect k (fun s => s - 1) = hypercubeExpect k (fun s => s) + (-1) := by
      have : (fun s : ℝ => s - 1) = (fun s : ℝ => s + (-1)) := by ext s; ring
      rw [this, hypercubeExpect_add, hypercubeExpect_const]
    rw [h1, h2, ih]; ring

lemma hypercubeExpect_s2 (k : ℕ) : hypercubeExpect k (fun s => s ^ 2) = k := by
  induction k with
  | zero => simp [hypercubeExpect]
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : (fun s : ℝ => (s + 1) ^ 2) = (fun s : ℝ => s ^ 2 + (2 * s + 1)) := by ext s; ring
    have h2 : (fun s : ℝ => (s - 1) ^ 2) = (fun s : ℝ => s ^ 2 + ((-2) * s + 1)) := by ext s; ring
    rw [h1, h2, hypercubeExpect_add, hypercubeExpect_add, hypercubeExpect_add, hypercubeExpect_add,
        hypercubeExpect_mul_const, hypercubeExpect_mul_const, hypercubeExpect_const,
        hypercubeExpect_s, ih]
    push_cast; ring

lemma hypercubeExpect_scale_s (k : ℕ) (a : ℝ) : hypercubeExpect k (HMul.hMul a) = 0 := by
  have h : (HMul.hMul a : ℝ → ℝ) = (fun s => a * s) := rfl
  rw [h, hypercubeExpect_mul_const, hypercubeExpect_s, mul_zero]

lemma hypercubeExpect_s3 (k : ℕ) : hypercubeExpect k (fun s => s ^ 3) = 0 := by
  induction k with
  | zero => simp [hypercubeExpect]
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : (fun s : ℝ => (s + 1) ^ 3) = (fun s : ℝ => s ^ 3 + (3 * s ^ 2 + (3 * s + 1))) := by ext s; ring
    have h2 : (fun s : ℝ => (s - 1) ^ 3) = (fun s : ℝ => s ^ 3 + ((-3) * s ^ 2 + (3 * s + (-1)))) := by ext s; ring
    rw [h1, h2]
    simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
               hypercubeExpect_scale_s, hypercubeExpect_s2, ih]
    ring

lemma hypercubeExpect_s4 (k : ℕ) : hypercubeExpect k (fun s => s ^ 4) = k * (3 * k - 2) := by
  induction k with
  | zero => simp [hypercubeExpect]
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : (fun s : ℝ => (s + 1) ^ 4) =
        (fun s : ℝ => s ^ 4 + (4 * s ^ 3 + (6 * s ^ 2 + (4 * s + 1)))) := by ext s; ring
    have h2 : (fun s : ℝ => (s - 1) ^ 4) =
        (fun s : ℝ => s ^ 4 + ((-4) * s ^ 3 + (6 * s ^ 2 + ((-4) * s + 1)))) := by ext s; ring
    rw [h1, h2]
    simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
               hypercubeExpect_scale_s, hypercubeExpect_s2, hypercubeExpect_s3, ih]
    push_cast; ring

/-- **Identité de moment non conditionnelle sur `{-1, +1}^k`** :
`E[(S² - c S)²] = k * (3k - 2) + c² * k`. -/
theorem hypercubeExpect_quartic_uncond (k : ℕ) (c : ℝ) :
    hypercubeExpect k (fun s => (s ^ 2 - c * s) ^ 2) = (k : ℝ) * (3 * k - 2) + c ^ 2 * k := by
  have heq : (fun s : ℝ => (s ^ 2 - c * s) ^ 2) =
      (fun s : ℝ => s ^ 4 + ((-2 * c) * s ^ 3 + c ^ 2 * s ^ 2)) := by ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_s4,
             hypercubeExpect_s3, hypercubeExpect_s2]
  ring

/-- **Identité de moment conditionnelle (`λ₁ = -1`, soit `S_{k+1} = S_k - 1`)** :
`E[(S² - c S)² | λ₁ = -1] = (k+1) * (3(k+1) - 2) + c² * (k+1) + 2c * (3(k+1) - 2)`. -/
theorem hypercubeExpect_quartic_cond (k : ℕ) (c : ℝ) :
    hypercubeExpect k (fun s => ((s - 1) ^ 2 - c * (s - 1)) ^ 2) =
      ((k + 1 : ℕ) : ℝ) * (3 * (k + 1 : ℕ) - 2) + c ^ 2 * (k + 1 : ℕ) +
      2 * c * (3 * (k + 1 : ℕ) - 2) := by
  have heq : (fun s : ℝ => ((s - 1) ^ 2 - c * (s - 1)) ^ 2) =
      (fun s : ℝ => s ^ 4 + ((-4 - 2 * c) * s ^ 3 +
        ((6 + 6 * c + c ^ 2) * s ^ 2 + ((-4 - 6 * c - 2 * c ^ 2) * s + (1 + 2 * c + c ^ 2))))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s4, hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  push_cast; ring

/-- Boost exact du poids carré `(S² - c * S)² ≥ 0` sur `{-1, +1}^k` sans corrélation de Chowla. -/
def quarticFlipperBoost (k c : ℝ) : ℝ :=
  1 + (2 * c * (3 * k - 2)) / (k * (3 * k - 2) + c ^ 2 * k)

/-- **Pont exact hypercube → `quarticFlipperBoost`** : pour tout `n = k + 1 ≥ 1`, le rapport exact
`E[(S² - c S)² | λ₁ = -1] / E[(S² - c S)²]` vaut `quarticFlipperBoost (k + 1) c`. -/
theorem hypercubeExpect_quartic_ratio_eq (k : ℕ) (c : ℝ) :
    hypercubeExpect k (fun s => ((s - 1) ^ 2 - c * (s - 1)) ^ 2) /
    hypercubeExpect (k + 1) (fun s => (s ^ 2 - c * s) ^ 2) =
      quarticFlipperBoost ((k + 1 : ℕ) : ℝ) c := by
  rw [hypercubeExpect_quartic_cond, hypercubeExpect_quartic_uncond]
  unfold quarticFlipperBoost
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h3k : (0 : ℝ) < 3 * ((k + 1 : ℕ) : ℝ) - 2 := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have hden : ((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) - 2) + c ^ 2 * ((k + 1 : ℕ) : ℝ) ≠ 0 := by
    positivity
  rw [div_eq_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]

/-- **Théorème `W34-R1a` (Majoration AM-GM exacte)** :
pour tout `k ≥ 2` et tout `c ∈ ℝ`, `quarticFlipperBoost k c ≤ 1 + Real.sqrt (3 * k - 2) / k`. -/
theorem quarticFlipperBoost_le_opt {k c : ℝ} (hk : 2 ≤ k) :
    quarticFlipperBoost k c ≤ 1 + Real.sqrt (3 * k - 2) / k := by
  unfold quarticFlipperBoost
  have hk0 : 0 < k := by linarith
  have h3k : 0 < 3 * k - 2 := by linarith
  have hsq_nonneg : 0 ≤ (c - Real.sqrt (3 * k - 2)) ^ 2 := sq_nonneg _
  have hsqrt_sq : Real.sqrt (3 * k - 2) ^ 2 = 3 * k - 2 := Real.sq_sqrt (le_of_lt h3k)
  have hamgm : 2 * c * Real.sqrt (3 * k - 2) ≤ (3 * k - 2) + c ^ 2 := by nlinarith
  have hden_pos : 0 < k * (3 * k - 2) + c ^ 2 * k := by positivity
  rw [add_le_add_iff_left, div_le_div_iff₀ hden_pos hk0]
  have hmul : 2 * c * (3 * k - 2) * k ≤ Real.sqrt (3 * k - 2) * (k * (3 * k - 2) + c ^ 2 * k) := by
    have h1 : 2 * c * (3 * k - 2) * k = (2 * c * Real.sqrt (3 * k - 2)) * (Real.sqrt (3 * k - 2) * k) := by
      have hsq_r : (2 * c * Real.sqrt (3 * k - 2)) * (Real.sqrt (3 * k - 2) * k) =
          2 * c * Real.sqrt (3 * k - 2) ^ 2 * k := by ring
      rw [hsq_r, hsqrt_sq]
    have h2 : Real.sqrt (3 * k - 2) * (k * (3 * k - 2) + c ^ 2 * k) =
        ((3 * k - 2) + c ^ 2) * (Real.sqrt (3 * k - 2) * k) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hamgm (by positivity)
  linarith

/-- **Théorème `W34-R1b` (Atteinte exacte de l'optimum)** :
en `c = Real.sqrt (3 * k - 2)`, `quarticFlipperBoost k (Real.sqrt (3 * k - 2)) = 1 + Real.sqrt (3 * k - 2) / k`. -/
theorem quarticFlipperBoost_eq_opt {k : ℝ} (hk : 2 ≤ k) :
    quarticFlipperBoost k (Real.sqrt (3 * k - 2)) = 1 + Real.sqrt (3 * k - 2) / k := by
  unfold quarticFlipperBoost
  have hk0 : k ≠ 0 := by linarith
  have h3k : 0 < 3 * k - 2 := by linarith
  have h3k_ne : 3 * k - 2 ≠ 0 := ne_of_gt h3k
  rw [Real.sq_sqrt (le_of_lt h3k)]
  field_simp [hk0, h3k_ne]
  ring

/-! ## 2. `W34-R2` : Comparaison au seuil Bombieri–Vinogradov (`θ = 1/2`) à `k = 23` (diamètre `H(23) = 94`, modèle i.i.d.) -/

/-- Pour `k = 23` et `c = 8` (polynôme pur entier `S² - 8 S`), `quarticFlipperBoost 23 8 = 4085 / 3013`. -/
theorem quarticFlipperBoost_23_8_eq :
    quarticFlipperBoost 23 8 = 4085 / 3013 := by
  unfold quarticFlipperBoost
  norm_num

/-- **Théorème `W34-R2a` (Échec du basculeur quadratique sous BV pur)** :
à `k = 23`, `θ = 1/2`, `M₂₃ = 3,278`, le boost quadratique maximal `1 + 1/√23` échoue strictement (`< 2`). -/
theorem quadratic_flipper_23_fails_BV :
    (1 / 2 : ℝ) * (3278 / 1000) * (1 + 1 / Real.sqrt 23) < 2 := by
  have hsq : (479 / 100 : ℝ) < Real.sqrt 23 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv : 1 / Real.sqrt 23 < 100 / 479 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  linarith

/-- **Théorème `W34-R2b` (Franchissement strict du seuil BV pur `θ = 1/2` par `(S² - 8 S)²`)** :
à `k = 23`, `θ = 1/2`, `M₂₃ = 3,278`, le poids carré entier `(S² - 8 S)²` donne `2,22214 > 2` (marge `+11,1 %`). -/
theorem quartic_flipper_23_8_beats_BV :
    2 < (1 / 2 : ℝ) * (3278 / 1000) * quarticFlipperBoost 23 8 := by
  rw [quarticFlipperBoost_23_8_eq]
  norm_num

/-! ## 3. `W34-R3` : Critère Maynard–Tao pondéré par `(S² - 8 S)² ≥ 0` -/

/-- **Théorème `W34-R3` (Principe des tiroirs exact pour tout poids carré `(S n ^ 2 - c * S n) ^ 2 ≥ 0`)** :
si la somme pondérée `∑_{n ∈ I} W n * (S n ^ 2 - c * S n) ^ 2 * (∑_{i : Fin k} 1_P(n + H i) - 1) > 0`
avec `W n ≥ 0`, alors il existe `n ∈ I` et deux indices distincts `i ≠ j` tels que `n + H i` et `n + H j`
soient tous deux premiers. -/
theorem exists_two_primes_of_quartic_flipper_pos {k : ℕ} (H : Fin k → ℕ)
    (I : Finset ℕ) (W S : ℕ → ℝ) (c : ℝ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hpos : 0 < ∑ n ∈ I, W n * (S n ^ 2 - c * S n) ^ 2 *
      ((∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin k, i ≠ j ∧ (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n * (S n ^ 2 - c * S n) ^ 2 *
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
    have hwn : 0 ≤ W n * (S n ^ 2 - c * S n) ^ 2 := mul_nonneg (hW n hn) (sq_nonneg _)
    nlinarith
  linarith

end

#print axioms hypercubeExpect_quartic_uncond
#print axioms hypercubeExpect_quartic_cond
#print axioms hypercubeExpect_quartic_ratio_eq
#print axioms quarticFlipperBoost_le_opt
#print axioms quarticFlipperBoost_eq_opt
#print axioms quarticFlipperBoost_23_8_eq
#print axioms quadratic_flipper_23_fails_BV
#print axioms quartic_flipper_23_8_beats_BV
#print axioms exists_two_primes_of_quartic_flipper_pos

end TwinSp
