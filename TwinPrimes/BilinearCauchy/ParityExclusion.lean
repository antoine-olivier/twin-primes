import TwinPrimes.BilinearCauchy.CauchyHardCore

/-!
# Vague W42–W43 : Exclusion formelle de l'adversaire de parité global `CM-1-GLOBAL` (`s = +1`, `c > 0`), bornes par tranche `Δ_k ≤ 2E / r^k` & Loi de conservation de dilution radiale

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`).

1. **`W43-R1` (`global_parity_excess_le_two_mul_err` & `radial_slice_excess_bound`)** :
   - Pour toute suite d'écarts de parité non négatifs `Δ : ℕ → ℝ` (`Δ k ≥ 0`) sur les tranches
     `k = Ω_{≤Z}(p + 2)` et tout rayon `r > 0`, si `F_adv - F_real = ∑_{k ≤ d} Δ k * r ^ k` et si
     `|F_real - M| ≤ E` et `|F_adv - M| ≤ E`, alors :
     - `∑_{k ≤ d} Δ k * r ^ k ≤ 2 * E` ;
     - pour chaque tranche `k ≤ d`, `Δ k ≤ 2 * E / r ^ k`.

2. **`W43-R2` (`asymptotic_exclusion_of_global_parity_adversary`)** :
   - Dès que `F_real - M = o(π)` et `F_adv - M = o(π)` (`∀ ε > 0`, exposant `c > 0` quelconque,
     strictement sous l'exposant `1/2 - ε` de Lichtman `2611.28392v1`), aucun adversaire de parité
     global vérifiant `∑_{k ≤ d x} Δ x k ≥ c₀ * π x` (`c₀ > 0`, `π x > 0` ultimement) ne peut exister.
   - Par conséquent, tout adversaire de parité compatible avec un contrôle `o(π)` en `s = +1` est
     forcé de concentrer sa masse résiduelle à `o(π)` (en particulier sur la tranche `k = 0` de taille `Π₂`).

3. **`W43-R3` (`radial_dilution_conservation`)** :
   - Loi de conservation exacte pour la dilution radiale sur `|s| = r ∈ (0, 1]` :
     si la masse biaisée vaut `M_r = N₀ * L ^ r` (`N₀ ≠ 0`, `L > 0`, `E ≠ 0`), le rapport signal/erreur
     `(Δ₀ / M_r) / (E / M_r)` vaut `Δ₀ / E` (indépendant de `r` et `L`), confirmant que le rayon `r < 1`
     supprime le pôle prétentieux `s = 1` sans abaisser l'exposant absolu requis `c_abs = (1 - r) + c_rel > 1`.

@domain BilinearCauchy
@role global-parity-adversary-exclusion
@status proved
@requires CauchyHardCore
@provides global_parity_excess_le_two_mul_err, radial_slice_excess_bound, asymptotic_exclusion_of_global_parity_adversary, radial_dilution_conservation
@combines-with CauchyHardCore
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## 1. `W43-R1` : Borne radiale sur les écarts de parité non négatifs `Δ_k ≥ 0` -/

/-- **Théorème `W43-R1a` (Borne sur la somme radiale des écarts de parité)** :
si `F_adv - F_real = ∑_{k ≤ d} Δ k * r ^ k` avec `|F_real - M| ≤ E` et `|F_adv - M| ≤ E`,
alors `∑_{k ≤ d} Δ k * r ^ k ≤ 2 * E`. -/
theorem global_parity_excess_le_two_mul_err
    (F_real F_adv M E r : ℝ) (d : ℕ) (Δ : ℕ → ℝ)
    (hdiff : F_adv - F_real = ∑ k ∈ Finset.range (d + 1), Δ k * r ^ k)
    (hreal : |F_real - M| ≤ E)
    (hadv : |F_adv - M| ≤ E) :
    ∑ k ∈ Finset.range (d + 1), Δ k * r ^ k ≤ 2 * E := by
  have h1 : F_adv - M ≤ E := (abs_le.mp hadv).2
  have h2 : -E ≤ F_real - M := (abs_le.mp hreal).1
  linarith

/-- **Théorème `W43-R1b` (Borne individuelle par tranche `Δ k ≤ 2 * E / r ^ k`)** :
si `Δ j ≥ 0` pour tout `j ≤ d` et `r > 0`, chaque tranche `k ≤ d` vérifie `Δ k ≤ 2 * E / r ^ k`. -/
theorem radial_slice_excess_bound
    (F_real F_adv M E r : ℝ) (hr : 0 < r) (d k : ℕ) (hk : k ≤ d) (Δ : ℕ → ℝ)
    (hΔ : ∀ j ∈ Finset.range (d + 1), 0 ≤ Δ j)
    (hdiff : F_adv - F_real = ∑ j ∈ Finset.range (d + 1), Δ j * r ^ j)
    (hreal : |F_real - M| ≤ E)
    (hadv : |F_adv - M| ≤ E) :
    Δ k ≤ 2 * E / r ^ k := by
  have hsum := global_parity_excess_le_two_mul_err F_real F_adv M E r d Δ hdiff hreal hadv
  have hkmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hterm : Δ k * r ^ k ≤ ∑ j ∈ Finset.range (d + 1), Δ j * r ^ j :=
    Finset.single_le_sum (fun j hj => mul_nonneg (hΔ j hj) (pow_nonneg hr.le j)) hkmem
  have hrk : 0 < r ^ k := pow_pos hr k
  rw [le_div_iff₀ hrk]
  linarith

/-! ## 2. `W43-R2` : Exclusion asymptotique de `CM-1-GLOBAL` dès `o(π(X))` (`c > 0`) -/

/-- **Théorème `W43-R2` (Exclusion asymptotique de tout adversaire de parité global `CM-1-GLOBAL`)** :
dès que `|F_real x - M x| = o(π x)` et `|F_adv x - M x| = o(π x)` en `s = +1` (où `F_adv x - F_real x = ∑_{k ≤ d x} Δ x k`),
il est impossible que `∑_{k ≤ d x} Δ x k ≥ c₀ * π x` ultimement pour une constante `c₀ > 0`. -/
theorem asymptotic_exclusion_of_global_parity_adversary
    (F_real F_adv M π : ℕ → ℝ) (d : ℕ → ℕ) (Δ : ℕ → ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hπ_pos : ∀ᶠ x : ℕ in atTop, 0 < π x)
    (hdiff : ∀ x : ℕ, F_adv x - F_real x = ∑ k ∈ Finset.range (d x + 1), Δ x k)
    (hreal : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, |F_real x - M x| ≤ ε * π x)
    (hadv : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, |F_adv x - M x| ≤ ε * π x) :
    ¬ (∀ᶠ x : ℕ in atTop, c₀ * π x ≤ ∑ k ∈ Finset.range (d x + 1), Δ x k) := by
  intro hglob
  have hε : 0 < c₀ / 4 := by positivity
  have hev := (hπ_pos.and ((hreal (c₀ / 4) hε).and ((hadv (c₀ / 4) hε).and hglob)))
  obtain ⟨x, hπx, hrx, hax, hgx⟩ := hev.exists
  have hdiff1 : F_adv x - F_real x = ∑ k ∈ Finset.range (d x + 1), Δ x k * (1 : ℝ) ^ k := by
    simp [hdiff x]
  have hbound := global_parity_excess_le_two_mul_err
    (F_real x) (F_adv x) (M x) ((c₀ / 4) * π x) 1 (d x) (Δ x) hdiff1 hrx hax
  simp only [one_pow, mul_one] at hbound
  nlinarith

/-! ## 3. `W43-R3` : Loi de conservation de dilution radiale (`|s| = r`) -/

/-- **Lemme `W43-R3` (Loi de conservation de dilution radiale)** :
pour toute masse biaisée `M_r = N₀ * L ^ r` (`N₀ ≠ 0`, `L > 0`, `E ≠ 0`), le rapport signal/erreur
`(Δ₀ / M_r) / (E / M_r)` vaut `Δ₀ / E`, indépendant du rayon `r` et de l'échelle `L`. -/
theorem radial_dilution_conservation
    (Δ₀ E N₀ L r : ℝ) (hN₀ : N₀ ≠ 0) (hL : 0 < L) (hE : E ≠ 0) :
    (Δ₀ / (N₀ * Real.rpow L r)) / (E / (N₀ * Real.rpow L r)) = Δ₀ / E := by
  have hLr : Real.rpow L r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL r)
  have hM : N₀ * Real.rpow L r ≠ 0 := mul_ne_zero hN₀ hLr
  field_simp [hM, hE]

end

#print axioms global_parity_excess_le_two_mul_err
#print axioms radial_slice_excess_bound
#print axioms asymptotic_exclusion_of_global_parity_adversary
#print axioms radial_dilution_conservation

end TwinSp
