import TwinPrimes.BilinearCauchy.OcticCauchy

/-!
# Vague W41 : Réduction bilinéaire partielle à cœur dur sans hypothèse de parité (`BV 0,448`, `Lichtman 0,439`, `Pascadi 5/8 0,436`), Cauchy radial `|s| = r < 1` sans pôle prétentieux, Double Cauchy sur le tore `𝕋²` & Borne inférieure exacte `L²` (Parseval)

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`).
Tous les théorèmes menant à `∀ N, ∃ p > N, p.Prime ∧ (p + 2).Prime` sont des **réductions conditionnelles**
aux hypothèses analytiques explicites (`hN`, `hLoss`, `hsplit`, `heasy`, `hhard`, `hM₀`, `hCauchy`, `hC3`, `hI3num`).

1. **`W41-R1` (Réduction bilinéaire partielle `Wflat2` en `u* = 9/2 = 4,50` avec cœur dur sans hypothèse de parité)** :
   - Contrairement à `W33-R2` (`t_cut = 0,40`) et `W40-R1` (`t_cut = 0,397`) qui utilisaient le facteur `2` (`CM-1+` / EH)
     sur le cœur dur, `twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core` accepte tout majorant de crible
     supérieur 1D fourni en hypothèse `C_ub * log ((1 - t_cut) / t_cut) < 8365 / 10000` :
     - **BV pur** (`C_ub = 4`) : **`t_cut = 448 / 1000 = 0,448`** ;
     - **Lichtman** (`C_ub = 33645 / 10000`) : **`t_cut = 439 / 1000 = 0,439`** ;
     - **Pascadi bilinéaire `5/8`** (`C_ub = 16 / 5 = 3,20`) : **`t_cut = 436 / 1000 = 0,436`**.

2. **`W41-R2` (Identité de Cauchy radiale `|s| = r` sans pôle prétentieux & réduction conditionnelle `H₁ = 2`)** :
   - `discrete_cauchy_radial_annihilation` : pour tout polynôme `P(s) = ∑_{k ≤ d} a_k s^k`, tout rayon `r : ℂ`
     (en particulier `r ∈ (0, 1)` où `g_{r e^{iθ}}` n'a plus aucun pôle prétentieux en `s = 1`), tout `m` et tout `K > d + m`,
     `(1 / K) * ∑_{j < K} (1 - r ω_K^j)^m * P(r ω_K^j) = a_0`.
   - `twin_primes_of_radial_cauchy_bound` : couplé à `W31-R2` (`δ_M + δ_E ≤ 224/1000`), valide même pour `m = 0, r = 1/2`.

3. **`W41-R3` (Identité de double Cauchy sur le tore 2-variables `𝕋²` & réduction conditionnelle `H₁ = 2`)** :
   - `discrete_torus_cauchy_annihilation` : extraction exacte de `a 0 0` par double moyenne radiale pondérée
     `(1 - r₁ ω₁^{j₁})^{m₁} (1 - r₂ ω₂^{j₂})^{m₂}` sur `K₁ × K₂` (`d₁ + m₁ < K₁`, `d₂ + m₂ < K₂`).
   - `twin_primes_of_torus_cauchy_bound` : réduction conditionnelle `H₁ = 2` sur le tore `𝕋²`.

4. **`W41-R4` (Borne inférieure exacte `L²` / Parseval-Cauchy pour tout noyau polynomial normalisé `w 0 = 1`)** :
   - `discrete_cauchy_poly_kernel` + `norm_sq_const_coeff_le_poly_kernel_L2` : pour tout noyau polynomial
     `W(s) = ∑_{i ≤ m} w_i s^i` avec `w 0 = 1`, tout polynôme `P(s) = ∑_{k ≤ d} a_k s^k`, tout rayon `r : ℂ`
     et `K > d + m`, `‖a 0‖^2 ≤ (1/K) ∑_{j < K} (‖W(r ω_K^j)‖ * ‖P(r ω_K^j)‖)^2` (avec corollaire
     `norm_sq_const_coeff_le_radial_cauchy_L2` pour `(1 - s)^m`).

@domain BilinearCauchy
@role partial-bilinear-hard-core-reduction
@status conditional
@requires OcticCauchy
@provides four_mul_log_552_448_lt, lichtman_mul_log_561_439_lt, pascadi58_mul_log_564_436_lt, twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core, twin_primes_of_partial_bilinear_Wflat2_u450_BV_448, twin_primes_of_partial_bilinear_Wflat2_u450_Lichtman_439, twin_primes_of_partial_bilinear_Wflat2_u450_Pascadi58_436, discrete_cauchy_radial_annihilation
@combines-with ParityExclusion, OcticCauchy
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## 1. `W41-R1` : Réduction bilinéaire partielle à cœur dur sans hypothèse de parité (`u* = 9/2 = 4,50`) -/

/-- Borne certifiée BV pur (`C_ub = 4`, `t_cut = 0,448`) : `4 * log (552 / 448) < 8365 / 10000`. -/
lemma four_mul_log_552_448_lt : 4 * Real.log (552 / 448 : ℝ) < 8365 / 10000 := by
  have hexp : (552 / 448 : ℝ) < Real.exp (20912 / 100000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (20912 / 100000 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog : Real.log (552 / 448 : ℝ) < 20912 / 100000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  linarith

/-- Borne certifiée Lichtman (`C_ub = 33645/10000`, `t_cut = 0,439`) : `(33645/10000) * log (561/439) < 8365/10000`. -/
lemma lichtman_mul_log_561_439_lt :
    (33645 / 10000 : ℝ) * Real.log (561 / 439 : ℝ) < 8365 / 10000 := by
  have hexp : (561 / 439 : ℝ) < Real.exp (2486 / 10000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2486 / 10000 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog : Real.log (561 / 439 : ℝ) < 2486 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  linarith

/-- Borne certifiée Pascadi `5/8` (`C_ub = 16/5 = 3,20`, `t_cut = 0,436`) : `(16/5) * log (564/436) < 8365/10000`. -/
lemma pascadi58_mul_log_564_436_lt :
    (16 / 5 : ℝ) * Real.log (564 / 436 : ℝ) < 8365 / 10000 := by
  have hexp : (564 / 436 : ℝ) < Real.exp (2614 / 10000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2614 / 10000 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog : Real.log (564 / 436 : ℝ) < 2614 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  linarith

/-- **Théorème `W41-R1` (général — cœur dur sans hypothèse de parité)** :
pour tout majorant supérieur `C_ub * log ((1 - t_cut) / t_cut) < 8365 / 10000` sur le cœur dur `SW_hard`,
briser la parité sur la seule bande accessible `SW_easy` (`limsup SW_easy / Π₂ ≤ 0`) sous `hN`, `hLoss`
implique conditionnellement l'infinité des nombres premiers jumeaux. -/
theorem twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core
    (K : ℝ) (hK : 0 < K) (C_ub t_cut : ℝ)
    (hcore_lt : C_ub * Real.log ((1 - t_cut) / t_cut) < 8365 / 10000)
    (SW_easy SW_hard : ℕ → ℝ)
    (hsplit : ∀ x : ℕ, SWflat2 (9 / 2) x = SW_easy x + SW_hard x)
    (heasy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_easy x ≤ ε * Pi2 K x)
    (hhard : ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      SW_hard x ≤ (C_ub * Real.log ((1 - t_cut) / t_cut) + ε) * Pi2 K x)
    (hN : HPascMulti K (9 / 2) (Lbound4 (9 / 2)) (127 / 1000))
    (hLoss : HSWflat2Loss K (9 / 2) (97950 / 100000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hSW : HSWflat2 K (9 / 2) (8365 / 10000) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [heasy (ε / 2) hε2, hhard (ε / 2) hε2] with x he hh
    rw [hsplit x]
    have hP := Pi2_nonneg hK.le x
    nlinarith
  exact twin_primes_of_Wflat2_PascadiMulti_u450 K hK hN hLoss hSW

/-- **Corollaire `W41-R1a` (BV pur `C_ub = 4`, `t_cut = 0,448`)**. -/
theorem twin_primes_of_partial_bilinear_Wflat2_u450_BV_448
    (K : ℝ) (hK : 0 < K)
    (SW_easy SW_hard : ℕ → ℝ)
    (hsplit : ∀ x : ℕ, SWflat2 (9 / 2) x = SW_easy x + SW_hard x)
    (heasy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_easy x ≤ ε * Pi2 K x)
    (hhard : ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      SW_hard x ≤ (4 * Real.log ((1 - (448 / 1000 : ℝ)) / (448 / 1000)) + ε) * Pi2 K x)
    (hN : HPascMulti K (9 / 2) (Lbound4 (9 / 2)) (127 / 1000))
    (hLoss : HSWflat2Loss K (9 / 2) (97950 / 100000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core K hK 4 (448 / 1000) ?_
    SW_easy SW_hard hsplit heasy hhard hN hLoss
  have hratio : ((1 - (448 / 1000 : ℝ)) / (448 / 1000)) = 552 / 448 := by norm_num
  rw [hratio]
  exact four_mul_log_552_448_lt

/-- **Corollaire `W41-R1b` (Lichtman `C_ub = 3,3645`, `t_cut = 0,439`)**. -/
theorem twin_primes_of_partial_bilinear_Wflat2_u450_Lichtman_439
    (K : ℝ) (hK : 0 < K)
    (SW_easy SW_hard : ℕ → ℝ)
    (hsplit : ∀ x : ℕ, SWflat2 (9 / 2) x = SW_easy x + SW_hard x)
    (heasy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_easy x ≤ ε * Pi2 K x)
    (hhard : ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      SW_hard x ≤ ((33645 / 10000 : ℝ) * Real.log ((1 - (439 / 1000 : ℝ)) / (439 / 1000)) + ε) * Pi2 K x)
    (hN : HPascMulti K (9 / 2) (Lbound4 (9 / 2)) (127 / 1000))
    (hLoss : HSWflat2Loss K (9 / 2) (97950 / 100000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core K hK (33645 / 10000) (439 / 1000) ?_
    SW_easy SW_hard hsplit heasy hhard hN hLoss
  have hratio : ((1 - (439 / 1000 : ℝ)) / (439 / 1000)) = 561 / 439 := by norm_num
  rw [hratio]
  exact lichtman_mul_log_561_439_lt

/-- **Corollaire `W41-R1c` (Pascadi bilinéaire `5/8`, `C_ub = 16/5 = 3,20`, `t_cut = 0,436`)**. -/
theorem twin_primes_of_partial_bilinear_Wflat2_u450_Pascadi58_436
    (K : ℝ) (hK : 0 < K)
    (SW_easy SW_hard : ℕ → ℝ)
    (hsplit : ∀ x : ℕ, SWflat2 (9 / 2) x = SW_easy x + SW_hard x)
    (heasy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_easy x ≤ ε * Pi2 K x)
    (hhard : ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      SW_hard x ≤ ((16 / 5 : ℝ) * Real.log ((1 - (436 / 1000 : ℝ)) / (436 / 1000)) + ε) * Pi2 K x)
    (hN : HPascMulti K (9 / 2) (Lbound4 (9 / 2)) (127 / 1000))
    (hLoss : HSWflat2Loss K (9 / 2) (97950 / 100000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core K hK (16 / 5) (436 / 1000) ?_
    SW_easy SW_hard hsplit heasy hhard hN hLoss
  have hratio : ((1 - (436 / 1000 : ℝ)) / (436 / 1000)) = 564 / 436 := by norm_num
  rw [hratio]
  exact pascadi58_mul_log_564_436_lt

/-! ## 2. `W41-R2` : Identité de Cauchy radiale `|s| = r` (sans pôle prétentieux pour `0 < r < 1`) & réduction `H₁ = 2` -/

/-- **Identité exacte de Cauchy radiale** : pour tout polynôme `P(s) = ∑_{k ≤ d} a_k s^k`,
tout `r : ℂ` (en particulier `r ∈ (0, 1)`), tout `m ≥ 0` et tout `K > d + m`,
`(1 / K) * ∑_{j < K} (1 - r * ω_K^j)^m * P(r * ω_K^j) = a 0`. -/
theorem discrete_cauchy_radial_annihilation (a : ℕ → ℂ) (r : ℂ) (d m K : ℕ) (hK : d + m < K) :
    ((K : ℂ)⁻¹) *
      ∑ j ∈ Finset.range K,
        (1 - r * rootOfUnityC K ^ j) ^ m *
          (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k) = a 0 := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hKpos)
  have hbinom : ∀ s : ℂ,
      (1 - s) ^ m = ∑ i ∈ Finset.range (m + 1), ((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * s ^ i := by
    intro s
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    ring
  simp_rw [hbinom]
  have hdist : ∀ j : ℕ,
      (∑ i ∈ Finset.range (m + 1), ((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * (r * rootOfUnityC K ^ j) ^ i) *
      (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k) =
      ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (d + 1),
        (((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * a k * r ^ (i + k)) * (rootOfUnityC K ^ j) ^ (i + k) := by
    intro j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow, pow_add, pow_add]
    ring
  simp_rw [hdist]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (d + 1),
        (((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * a k * r ^ (i + k)) * (rootOfUnityC K ^ j) ^ (i + k) =
      if i = 0 then (K : ℂ) * a 0 else 0 := by
    intro i hi
    rw [Finset.sum_comm]
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hterm : ∀ k ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range K,
          (((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * a k * r ^ (i + k)) * (rootOfUnityC K ^ j) ^ (i + k) =
        if i = 0 ∧ k = 0 then (K : ℂ) * a 0 else 0 := by
      intro k hk
      rw [← Finset.mul_sum]
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h0 : i = 0 ∧ k = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp [Finset.sum_const, mul_comm]
      · simp only [h0, ↓reduceIte]
        have hpos : 0 < i + k := by omega
        have hlt : i + k < K := by omega
        rw [sum_rootOfUnityC_pow_eq_zero hpos hlt, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq' (Finset.range (d + 1)) 0]
      simp
    · simp [hi0]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) 0]
  simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
  field_simp [hKne]

/-- **Majoration `L¹` radiale de `‖a 0‖`** sur le cercle `|s| = |r|`. -/
theorem norm_const_coeff_le_radial_cauchy (a : ℕ → ℂ) (r : ℂ) (d m K : ℕ) (hK : d + m < K) :
    ‖a 0‖ ≤
      ((K : ℝ)⁻¹) *
        ∑ j ∈ Finset.range K,
          ‖1 - r * rootOfUnityC K ^ j‖ ^ m *
            ‖∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k‖ := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hid := discrete_cauchy_radial_annihilation a r d m K hK
  have h2 : ‖a 0‖ =
      ((K : ℝ)⁻¹) *
        ‖∑ j ∈ Finset.range K,
          (1 - r * rootOfUnityC K ^ j) ^ m *
            (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k)‖ := by
    rw [← hid, norm_mul, norm_inv, Complex.norm_natCast]
  have h3 :
      ‖∑ j ∈ Finset.range K,
        (1 - r * rootOfUnityC K ^ j) ^ m *
          (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k)‖ ≤
      ∑ j ∈ Finset.range K,
        ‖1 - r * rootOfUnityC K ^ j‖ ^ m *
          ‖∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_pow]
  have hinv : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hKpos.le
  linarith [mul_le_mul_of_nonneg_left h3 hinv]

/-- **Théorème `W41-R2` (Réduction conditionnelle `H₁ = 2` par Cauchy radial `|s| = |r|`)** :
valide en particulier pour `m = 0` et `r = 1/2` (où `g_{r e^{iθ}}` n'a aucun pôle prétentieux en `s = 1`). -/
theorem twin_primes_of_radial_cauchy_bound
    (K_c : ℝ) (hK_c : 0 < K_c) (r : ℂ) (m : ℕ) (δ_M δ_E : ℝ) (hsum : δ_M + δ_E ≤ 224 / 1000)
    (a : ℕ → ℕ → ℂ) (d K_grid : ℕ → ℕ) (M₀ : ℕ → ℝ)
    (hgrid : ∀ x : ℕ, d x + m < K_grid x)
    (hconst : ∀ x : ℕ, (a x 0).re = Sp (193 / 50) x - M₀ x)
    (hM₀ : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, M₀ x ≤ (δ_M + ε) * Pi2 K_c x)
    (hCauchy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      ((K_grid x : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (K_grid x),
          ‖1 - r * rootOfUnityC (K_grid x) ^ j‖ ^ m *
            ‖∑ k ∈ Finset.range (d x + 1), a x k * (r * rootOfUnityC (K_grid x) ^ j) ^ k‖
        ≤ (δ_E + ε) * Pi2 K_c x)
    (hN : HPascMulti K_c (193 / 50) (Lbound (193 / 50)) (127 / 1000))
    (hC3 : HC3 K_c (193 / 50) (10514 / 3125))
    (hI3num : I3 (193 / 50) ≤ 1158217 / 10000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hSp : HSp K_c (193 / 50) (224 / 1000) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [hM₀ (ε / 2) hε2, hCauchy (ε / 2) hε2] with x hMx hCx
    have hre : (a x 0).re ≤ ‖a x 0‖ := Complex.re_le_norm (a x 0)
    have hbound := le_trans hre (norm_const_coeff_le_radial_cauchy (a x) r (d x) m (K_grid x) (hgrid x))
    rw [hconst x] at hbound
    have hP := Pi2_nonneg hK_c.le x
    nlinarith
  exact twin_primes_of_PascadiMulti_Lichtman_Sp_bound K_c hK_c hN hC3 hSp hI3num

/-! ## 3. `W41-R3` : Identité exacte de double Cauchy sur le tore 2-variables `𝕋²` (`G01 × G02`) -/

/-- **Identité exacte de double Cauchy sur le tore `𝕋²`** :
pour tout polynôme bivarié `P(s, t) = ∑_{k₁ ≤ d₁, k₂ ≤ d₂} a k₁ k₂ s^{k₁} t^{k₂}`, tous rayons `r₁, r₂ : ℂ`,
tous `m₁, m₂ ≥ 0` et `K₁ > d₁ + m₁`, `K₂ > d₂ + m₂`, la double moyenne pondérée extrait exactement `a 0 0`. -/
theorem discrete_torus_cauchy_annihilation
    (a : ℕ → ℕ → ℂ) (r₁ r₂ : ℂ) (d₁ d₂ m₁ m₂ K₁ K₂ : ℕ)
    (hK₁ : d₁ + m₁ < K₁) (hK₂ : d₂ + m₂ < K₂) :
    ((K₁ : ℂ)⁻¹ * (K₂ : ℂ)⁻¹) *
      ∑ j₁ ∈ Finset.range K₁, ∑ j₂ ∈ Finset.range K₂,
        (1 - r₁ * rootOfUnityC K₁ ^ j₁) ^ m₁ *
        (1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
        (∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
          a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂) =
      a 0 0 := by
  have hinner : ∀ j₁ : ℕ,
      (K₂ : ℂ)⁻¹ *
        ∑ j₂ ∈ Finset.range K₂,
          (1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
          (∑ k₂ ∈ Finset.range (d₂ + 1),
            (∑ k₁ ∈ Finset.range (d₁ + 1), a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁) *
              (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂) =
        ∑ k₁ ∈ Finset.range (d₁ + 1), a k₁ 0 * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ := by
    intro j₁
    exact discrete_cauchy_radial_annihilation
      (fun k₂ => ∑ k₁ ∈ Finset.range (d₁ + 1), a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁)
      r₂ d₂ m₂ K₂ hK₂
  have hstep1 :
      ((K₁ : ℂ)⁻¹ * (K₂ : ℂ)⁻¹) *
        ∑ j₁ ∈ Finset.range K₁, ∑ j₂ ∈ Finset.range K₂,
          (1 - r₁ * rootOfUnityC K₁ ^ j₁) ^ m₁ *
          (1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
          (∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
            a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂) =
      (K₁ : ℂ)⁻¹ *
        ∑ j₁ ∈ Finset.range K₁,
          (1 - r₁ * rootOfUnityC K₁ ^ j₁) ^ m₁ *
          ((K₂ : ℂ)⁻¹ *
            ∑ j₂ ∈ Finset.range K₂,
              (1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
              (∑ k₂ ∈ Finset.range (d₂ + 1),
                (∑ k₁ ∈ Finset.range (d₁ + 1), a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁) *
                  (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂)) := by
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hlhs :
        (K₂ : ℂ)⁻¹ *
          ∑ j₂ ∈ Finset.range K₂,
            (1 - r₁ * rootOfUnityC K₁ ^ j₁) ^ m₁ *
            (1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
            (∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
              a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂) =
        ∑ j₂ ∈ Finset.range K₂,
          (1 - r₁ * rootOfUnityC K₁ ^ j₁) ^ m₁ *
          ((K₂ : ℂ)⁻¹ *
            ((1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
              (∑ k₂ ∈ Finset.range (d₂ + 1),
                (∑ k₁ ∈ Finset.range (d₁ + 1), a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁) *
                  (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      have hswap :
          (∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
            a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂) =
          (∑ k₂ ∈ Finset.range (d₂ + 1),
            (∑ k₁ ∈ Finset.range (d₁ + 1), a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁) *
              (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        rw [Finset.sum_mul]
      rw [hswap]
      ring
    rw [hlhs, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hstep1]
  simp_rw [hinner]
  exact discrete_cauchy_radial_annihilation (fun k₁ => a k₁ 0) r₁ d₁ m₁ K₁ hK₁

/-- **Majoration `L¹` sur le tore `𝕋²` de `‖a 0 0‖`**. -/
theorem norm_const_coeff_le_torus_cauchy
    (a : ℕ → ℕ → ℂ) (r₁ r₂ : ℂ) (d₁ d₂ m₁ m₂ K₁ K₂ : ℕ)
    (hK₁ : d₁ + m₁ < K₁) (hK₂ : d₂ + m₂ < K₂) :
    ‖a 0 0‖ ≤
      ((K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹) *
        ∑ j₁ ∈ Finset.range K₁, ∑ j₂ ∈ Finset.range K₂,
          ‖1 - r₁ * rootOfUnityC K₁ ^ j₁‖ ^ m₁ *
          ‖1 - r₂ * rootOfUnityC K₂ ^ j₂‖ ^ m₂ *
          ‖∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
            a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂‖ := by
  have hK₁pos : (0 : ℝ) < K₁ := by exact_mod_cast (show 0 < K₁ by omega)
  have hK₂pos : (0 : ℝ) < K₂ := by exact_mod_cast (show 0 < K₂ by omega)
  have hid := discrete_torus_cauchy_annihilation a r₁ r₂ d₁ d₂ m₁ m₂ K₁ K₂ hK₁ hK₂
  have h2 : ‖a 0 0‖ =
      ((K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹) *
        ‖∑ j₁ ∈ Finset.range K₁, ∑ j₂ ∈ Finset.range K₂,
          (1 - r₁ * rootOfUnityC K₁ ^ j₁) ^ m₁ *
          (1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
          (∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
            a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂)‖ := by
    rw [← hid, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast]
  have h3 :
      ‖∑ j₁ ∈ Finset.range K₁, ∑ j₂ ∈ Finset.range K₂,
        (1 - r₁ * rootOfUnityC K₁ ^ j₁) ^ m₁ *
        (1 - r₂ * rootOfUnityC K₂ ^ j₂) ^ m₂ *
        (∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
          a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂)‖ ≤
      ∑ j₁ ∈ Finset.range K₁, ∑ j₂ ∈ Finset.range K₂,
        ‖1 - r₁ * rootOfUnityC K₁ ^ j₁‖ ^ m₁ *
        ‖1 - r₂ * rootOfUnityC K₂ ^ j₂‖ ^ m₂ *
        ‖∑ k₁ ∈ Finset.range (d₁ + 1), ∑ k₂ ∈ Finset.range (d₂ + 1),
          a k₁ k₂ * (r₁ * rootOfUnityC K₁ ^ j₁) ^ k₁ * (r₂ * rootOfUnityC K₂ ^ j₂) ^ k₂‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun j₁ _ => ?_
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun j₂ _ => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hinv : (0 : ℝ) ≤ (K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 hinv]

/-- **Théorème `W41-R3` (Réduction conditionnelle `H₁ = 2` sur le tore 2-variables `𝕋²`)** :
pour des coefficients bivariés `a x k₁ k₂` reliés au terme constant par `hconst`
(`(a x 0 0).re = Sp (193 / 50) x - M₀ x`), conditionnellement aux hypothèses `hgrid₁`, `hgrid₂`,
`hconst`, `hM₀`, `hTorus` (`δ_M + δ_E ≤ 224 / 1000`), `hN`, `hC3` et `hI3num`, il existe une infinité
de nombres premiers jumeaux. -/
theorem twin_primes_of_torus_cauchy_bound
    (K_c : ℝ) (hK_c : 0 < K_c) (r₁ r₂ : ℂ) (m₁ m₂ : ℕ) (δ_M δ_E : ℝ)
    (hsum : δ_M + δ_E ≤ 224 / 1000)
    (a : ℕ → ℕ → ℕ → ℂ) (d₁ d₂ K₁ K₂ : ℕ → ℕ) (M₀ : ℕ → ℝ)
    (hgrid₁ : ∀ x : ℕ, d₁ x + m₁ < K₁ x)
    (hgrid₂ : ∀ x : ℕ, d₂ x + m₂ < K₂ x)
    (hconst : ∀ x : ℕ, (a x 0 0).re = Sp (193 / 50) x - M₀ x)
    (hM₀ : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, M₀ x ≤ (δ_M + ε) * Pi2 K_c x)
    (hTorus : ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      ((K₁ x : ℝ)⁻¹ * (K₂ x : ℝ)⁻¹) *
        ∑ j₁ ∈ Finset.range (K₁ x), ∑ j₂ ∈ Finset.range (K₂ x),
          ‖1 - r₁ * rootOfUnityC (K₁ x) ^ j₁‖ ^ m₁ *
          ‖1 - r₂ * rootOfUnityC (K₂ x) ^ j₂‖ ^ m₂ *
          ‖∑ k₁ ∈ Finset.range (d₁ x + 1), ∑ k₂ ∈ Finset.range (d₂ x + 1),
            a x k₁ k₂ * (r₁ * rootOfUnityC (K₁ x) ^ j₁) ^ k₁ *
              (r₂ * rootOfUnityC (K₂ x) ^ j₂) ^ k₂‖
        ≤ (δ_E + ε) * Pi2 K_c x)
    (hN : HPascMulti K_c (193 / 50) (Lbound (193 / 50)) (127 / 1000))
    (hC3 : HC3 K_c (193 / 50) (10514 / 3125))
    (hI3num : I3 (193 / 50) ≤ 1158217 / 10000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hSp : HSp K_c (193 / 50) (224 / 1000) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [hM₀ (ε / 2) hε2, hTorus (ε / 2) hε2] with x hMx hTx
    have hre : (a x 0 0).re ≤ ‖a x 0 0‖ := Complex.re_le_norm (a x 0 0)
    have hbound := le_trans hre
      (norm_const_coeff_le_torus_cauchy (a x) r₁ r₂ (d₁ x) (d₂ x) m₁ m₂ (K₁ x) (K₂ x)
        (hgrid₁ x) (hgrid₂ x))
    rw [hconst x] at hbound
    have hP := Pi2_nonneg hK_c.le x
    nlinarith
  exact twin_primes_of_PascadiMulti_Lichtman_Sp_bound K_c hK_c hN hC3 hSp hI3num

/-! ## 4. `W41-R4` : Borne inférieure exacte `L²` (Parseval-Cauchy) pour tout noyau polynomial normalisé `w 0 = 1` -/

/-- **Identité de Cauchy discrète pour un noyau polynomial arbitraire `W(s) = ∑_{i ≤ m} w_i s^i` (`w 0 = 1`)**. -/
theorem discrete_cauchy_poly_kernel (w a : ℕ → ℂ) (hw0 : w 0 = 1) (r : ℂ) (d m K : ℕ) (hK : d + m < K) :
    ((K : ℂ)⁻¹) *
      ∑ j ∈ Finset.range K,
        (∑ i ∈ Finset.range (m + 1), w i * (r * rootOfUnityC K ^ j) ^ i) *
        (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k) = a 0 := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hKpos)
  have hdist : ∀ j : ℕ,
      (∑ i ∈ Finset.range (m + 1), w i * (r * rootOfUnityC K ^ j) ^ i) *
      (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k) =
      ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (d + 1),
        (w i * a k * r ^ (i + k)) * (rootOfUnityC K ^ j) ^ (i + k) := by
    intro j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_pow, pow_add, pow_add]
    ring
  simp_rw [hdist]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (d + 1),
        (w i * a k * r ^ (i + k)) * (rootOfUnityC K ^ j) ^ (i + k) =
      if i = 0 then (K : ℂ) * a 0 else 0 := by
    intro i hi
    rw [Finset.sum_comm]
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hterm : ∀ k ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range K,
          (w i * a k * r ^ (i + k)) * (rootOfUnityC K ^ j) ^ (i + k) =
        if i = 0 ∧ k = 0 then (K : ℂ) * a 0 else 0 := by
      intro k hk
      rw [← Finset.mul_sum]
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h0 : i = 0 ∧ k = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp [hw0, Finset.sum_const, mul_comm]
      · simp only [h0, ↓reduceIte]
        have hpos : 0 < i + k := by omega
        have hlt : i + k < K := by omega
        rw [sum_rootOfUnityC_pow_eq_zero hpos hlt, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_ite_eq' (Finset.range (d + 1)) 0]
      simp
    · simp [hi0]
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) 0]
  simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte]
  field_simp [hKne]

/-- **Théorème `W41-R4` général (Obstruction `L²` pour tout noyau polynomial normalisé `w 0 = 1`)** :
aucun noyau polynomial `W(s) = 1 + ∑_{i=1}^m w_i s^i` ni changement de rayon `r` ne peut abaisser
la norme `L²` sous `‖a 0‖`. -/
theorem norm_sq_const_coeff_le_poly_kernel_L2
    (w a : ℕ → ℂ) (hw0 : w 0 = 1) (r : ℂ) (d m K : ℕ) (hK : d + m < K) :
    ‖a 0‖ ^ 2 ≤
      ((K : ℝ)⁻¹) *
        ∑ j ∈ Finset.range K,
          (‖∑ i ∈ Finset.range (m + 1), w i * (r * rootOfUnityC K ^ j) ^ i‖ *
            ‖∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k‖) ^ 2 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hid := discrete_cauchy_poly_kernel w a hw0 r d m K hK
  set f : ℕ → ℝ := fun j =>
    ‖∑ i ∈ Finset.range (m + 1), w i * (r * rootOfUnityC K ^ j) ^ i‖ *
      ‖∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k‖
  have hl1 : ‖a 0‖ ≤ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, f j := by
    have h2 : ‖a 0‖ =
        ((K : ℝ)⁻¹) *
          ‖∑ j ∈ Finset.range K,
            (∑ i ∈ Finset.range (m + 1), w i * (r * rootOfUnityC K ^ j) ^ i) *
            (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k)‖ := by
      rw [← hid, norm_mul, norm_inv, Complex.norm_natCast]
    have h3 :
        ‖∑ j ∈ Finset.range K,
          (∑ i ∈ Finset.range (m + 1), w i * (r * rootOfUnityC K ^ j) ^ i) *
          (∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k)‖ ≤
        ∑ j ∈ Finset.range K, f j := by
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum fun j _ => ?_
      exact le_of_eq (norm_mul _ _)
    have hinv : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hKpos.le
    linarith [mul_le_mul_of_nonneg_left h3 hinv]
  set μ : ℝ := (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, f j
  have hvar : 0 ≤ ∑ j ∈ Finset.range K, (f j - μ) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ j ∈ Finset.range K, (f j - μ) ^ 2 =
      (∑ j ∈ Finset.range K, f j ^ 2) - 2 * μ * (∑ j ∈ Finset.range K, f j) + (K : ℝ) * μ ^ 2 := by
    have h1 : ∀ j ∈ Finset.range K, (f j - μ) ^ 2 = f j ^ 2 - 2 * μ * f j + μ ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_eq : ∑ j ∈ Finset.range K, f j = (K : ℝ) * μ := by
    simp only [μ]
    field_simp [ne_of_gt hKpos]
  have hvar2 : (K : ℝ) * μ ^ 2 ≤ ∑ j ∈ Finset.range K, f j ^ 2 := by
    rw [hexp, hsum_eq] at hvar
    linarith
  have hsq : ‖a 0‖ ^ 2 ≤ μ ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ ‖a 0‖ := norm_nonneg _
    nlinarith
  have hdiv : μ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, f j ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvar2 (show (0 : ℝ) ≤ (K : ℝ)⁻¹ by positivity)
    have hsimp : (K : ℝ)⁻¹ * ((K : ℝ) * μ ^ 2) = μ ^ 2 := by
      field_simp [ne_of_gt hKpos]
    linarith
  exact le_trans hsq hdiv

/-- **Corollaire `W41-R4` pour la famille `(1 - s)^m`**. -/
theorem norm_sq_const_coeff_le_radial_cauchy_L2 (a : ℕ → ℂ) (r : ℂ) (d m K : ℕ) (hK : d + m < K) :
    ‖a 0‖ ^ 2 ≤
      ((K : ℝ)⁻¹) *
        ∑ j ∈ Finset.range K,
          (‖1 - r * rootOfUnityC K ^ j‖ ^ m *
            ‖∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k‖) ^ 2 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hl1 := norm_const_coeff_le_radial_cauchy a r d m K hK
  set f : ℕ → ℝ := fun j =>
    ‖1 - r * rootOfUnityC K ^ j‖ ^ m *
      ‖∑ k ∈ Finset.range (d + 1), a k * (r * rootOfUnityC K ^ j) ^ k‖
  set μ : ℝ := (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, f j
  have hvar : 0 ≤ ∑ j ∈ Finset.range K, (f j - μ) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ j ∈ Finset.range K, (f j - μ) ^ 2 =
      (∑ j ∈ Finset.range K, f j ^ 2) - 2 * μ * (∑ j ∈ Finset.range K, f j) + (K : ℝ) * μ ^ 2 := by
    have h1 : ∀ j ∈ Finset.range K, (f j - μ) ^ 2 = f j ^ 2 - 2 * μ * f j + μ ^ 2 := by
      intro j _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_eq : ∑ j ∈ Finset.range K, f j = (K : ℝ) * μ := by
    simp only [μ]
    field_simp [ne_of_gt hKpos]
  have hvar2 : (K : ℝ) * μ ^ 2 ≤ ∑ j ∈ Finset.range K, f j ^ 2 := by
    rw [hexp, hsum_eq] at hvar
    linarith
  have hsq : ‖a 0‖ ^ 2 ≤ μ ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ ‖a 0‖ := norm_nonneg _
    nlinarith
  have hdiv : μ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ j ∈ Finset.range K, f j ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvar2 (show (0 : ℝ) ≤ (K : ℝ)⁻¹ by positivity)
    have hsimp : (K : ℝ)⁻¹ * ((K : ℝ) * μ ^ 2) = μ ^ 2 := by
      field_simp [ne_of_gt hKpos]
    linarith
  exact le_trans hsq hdiv

end

#print axioms four_mul_log_552_448_lt
#print axioms lichtman_mul_log_561_439_lt
#print axioms pascadi58_mul_log_564_436_lt
#print axioms twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core
#print axioms twin_primes_of_partial_bilinear_Wflat2_u450_BV_448
#print axioms twin_primes_of_partial_bilinear_Wflat2_u450_Lichtman_439
#print axioms twin_primes_of_partial_bilinear_Wflat2_u450_Pascadi58_436
#print axioms discrete_cauchy_radial_annihilation
#print axioms norm_const_coeff_le_radial_cauchy
#print axioms twin_primes_of_radial_cauchy_bound
#print axioms discrete_torus_cauchy_annihilation
#print axioms norm_const_coeff_le_torus_cauchy
#print axioms twin_primes_of_torus_cauchy_bound
#print axioms discrete_cauchy_poly_kernel
#print axioms norm_sq_const_coeff_le_poly_kernel_L2
#print axioms norm_sq_const_coeff_le_radial_cauchy_L2

end TwinSp
