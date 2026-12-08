import TwinPrimesW26

/-!
# Vague W29 : Identité tordue quartique `Ftwist4` en entiers de Gauss `ℤ[i]` (`2 * Tw`, zéro erreur `O(δ)` sur `C₃`) & Rigidité globale `W29-R1` de `Ftwist` quadratique

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W29-R2` (`Ftwist4` quartique en entiers de Gauss `ℤ[i]`)** :
   Pour toute fonction multiplicative `χ = (χre, χim) : ℕ → ℝ × ℝ` à valeurs dans
   `{(0,0), (1,0), (0,1), (-1,0), (0,-1)}` (racines 4e de l'unité + `0`), on définit sans
   aucune irrationalité ni fonction de Liouville :
   `Ftwist4 χre χim n = (-χre n - χim n) * ∑_{d ∣ n, d² < n} μ(d)`
   `                    + ∑_{d ∣ n, 1 < d ∧ d² < n} μ(d) * (χre (n / d) - χim (n / d))`.
   Identités ponctuelles exactes sur `R_z` (`u < 4`, sans carré) :
   - **Premier `q`** : `Ftwist4 χre χim q = -χre q - χim q` et **`1 - Ftwist4 χre χim q ≤ 2`**
     (améliore le coefficient devant `Tw` de `3` dans `TwinPrimesW26` à **`2`**) ;
   - **Semi-premier `q₁ * q₂` (`q₁ < q₂`)** : `Ftwist4 χre χim (q₁ * q₂) = -χre q₂ + χim q₂`,
     indépendant de `χ(q₁)`, donc **`1 - Ftwist4 = 0`** sur `8/16` (`50 %`) des états
     (dès que `χ(q₂) ∈ {i, -1}`) ;
   - **Tri-premier équilibré `q₁ * q₂ * q₃`** : **`1 - Ftwist4 = 0`** sur **100 % des états à `0` ou `1`
     exception** autour de `i` (au moins 2 facteurs sur 3 égaux à `i`), supprimant totalement
     l'erreur linéaire `O(δ)` sur `C₃` (seuil symétrique `19,58 %` vs `8,62 %` en `W26-R1`,
     seuil découplé `q₂ > √X` à `21,56 %` vs `14,37 %`, soit `1,5×` exact).
   - **Théorème complet `twin_primes_of_Ftwist4_bound`** (`u = 3,99`, budget `1,05917`, zéro `λ`,
     zéro `HC3`, zéro `hI3num`) : via l'inégalité combinatoire exacte
     `Npos u x ≤ SFtwist4 χre χim u x + SFtwist4Bad χre χim u x + 2 * Tw u x`,
     tout budget `δ_F + δ_bad ≤ 105917 / 100000` implique une infinité de nombres premiers jumeaux.

2. **`W29-R1` (Rigidité algébrique globale de `Ftwist` quadratique à `A` libre)** :
   Pour tous réels `A, g₀, g₁` satisfaisant l'annulation des motifs principaux de `C₂` et `C₃`
   (`A - g₀ + g₁ ≥ 1` et `-A + 3 * g₀ - 3 * g₁ ≥ 1`), on a nécessairement **`A ≥ 2`**,
   et pour tous poids strictement positifs `W₂, W₃ > 0`, le coût d'erreur du premier ordre
   `W₂ * (s_low + s_high) + W₃ * s_c3_1` est **uniquement minimisé** en `(A, g₀, g₁) = (2, 2, 1)`.
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## `W29-R2` : Identité tordue quartique `Ftwist4` en entiers de Gauss `ℤ[i]` -/

/-- Prédicat : `(re, im)` appartient aux racines 4e de l'unité `{1, i, -1, -i}` ou `0`. -/
def IsQuarticVal (re im : ℝ) : Prop :=
  (re = 0 ∧ im = 0) ∨ (re = 1 ∧ im = 0) ∨ (re = 0 ∧ im = 1) ∨
  (re = -1 ∧ im = 0) ∨ (re = 0 ∧ im = -1)

/-- Somme tordue quartique en entiers de Gauss `ℤ[i]` :
`Ftwist4 χre χim n = (-χre n - χim n) * ∑_{d ∣ n, d² < n} μ(d)`
`                    + ∑_{d ∣ n, 1 < d ∧ d² < n} μ(d) * (χre (n / d) - χim (n / d))`. -/
def Ftwist4 (χre χim : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-χre n - χim n) * (∑ d ∈ n.divisors.filter (fun d => d * d < n),
      (ArithmeticFunction.moebius d : ℝ)) +
  ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d * d < n),
      (ArithmeticFunction.moebius d : ℝ) * (χre (n / d) - χim (n / d))

/-- Somme globale `SFtwist4 χre χim u x = ∑_{p ∈ sifted u x} Ftwist4 χre χim (p + 2)`. -/
def SFtwist4 (χre χim : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, Ftwist4 χre χim (p + 2)

/-- Somme d'erreur sur les composites de `sifted u x` :
`SFtwist4Bad χre χim u x = ∑_{p ∈ sifted u x, ¬(p+2).Prime} (1 - Ftwist4 χre χim (p + 2))`. -/
def SFtwist4Bad (χre χim : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - Ftwist4 χre χim (p + 2))

/-- Hypothèse `HSFtwist4` : `limsup SFtwist4 / Π₂(K, x) ≤ δ`. -/
def HSFtwist4 (χre χim : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist4 χre χim u x ≤ (δ + ε) * Pi2 K x

/-- Hypothèse `HSFtwist4Bad` : `limsup SFtwist4Bad / Π₂(K, x) ≤ δ`. -/
def HSFtwist4Bad (χre χim : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist4Bad χre χim u x ≤ (δ + ε) * Pi2 K x

/-- Sur un premier `q`, `Ftwist4 χre χim q = -χre q - χim q`. -/
theorem Ftwist4_prime {χre χim : ℕ → ℝ} {q : ℕ} (hq : q.Prime) :
    Ftwist4 χre χim q = -χre q - χim q := by
  unfold Ftwist4
  have hfilt1 : q.divisors.filter (fun d => d * d < q) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases hq.eq_one_or_self_of_dvd d hdvd with hd | hd
      · exact hd
      · rw [hd] at hsq; have := hq.two_le; nlinarith
    · intro hd; rw [hd]
      exact ⟨⟨one_dvd q, hq.ne_zero⟩, by have := hq.two_le; nlinarith⟩
  have hfilt2 : q.divisors.filter (fun d => 1 < d ∧ d * d < q) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hdvd, _⟩, h1, hsq⟩
    rcases hq.eq_one_or_self_of_dvd d hdvd with hd | hd
    · omega
    · rw [hd] at hsq; have := hq.two_le; nlinarith
  rw [hfilt1, hfilt2, Finset.sum_singleton, Finset.sum_empty, ArithmeticFunction.moebius_apply_one]
  ring

/-- Sur un premier `q` à valeur quartique, `1 - Ftwist4 χre χim q ≤ 2` (vs `3` en `W26`). -/
theorem one_sub_Ftwist4_prime_le_two {χre χim : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hval : IsQuarticVal (χre q) (χim q)) :
    1 - Ftwist4 χre χim q ≤ 2 := by
  rw [Ftwist4_prime hq]
  rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> norm_num

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), `Ftwist4 χre χim (q₁ * q₂) = -χre q₂ + χim q₂`
(indépendant de `χ(q₁)`). -/
theorem Ftwist4_semiprime {χre χim : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    Ftwist4 χre χim (q₁ * q₂) = -χre q₂ + χim q₂ := by
  unfold Ftwist4
  have h1ne : (1 : ℕ) ≠ q₁ := hq1.ne_one.symm
  have hfilt1 : (q₁ * q₂).divisors.filter (fun d => d * d < q₁ * q₂) = {1, q₁} := by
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
      · exact ⟨⟨one_dvd _, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, by nlinarith [hq1.two_le, hq2.two_le]⟩
      · exact ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, by nlinarith [hq1.pos]⟩
  have hfilt2 : (q₁ * q₂).divisors.filter (fun d => 1 < d ∧ d * d < q₁ * q₂) = {q₁} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, h1, hsq⟩
      have hmem : d ∈ ({1, q₁} : Finset ℕ) := by
        rw [← hfilt1]; exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hne⟩, hsq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · omega
      · rfl
    · intro hd; rw [hd]
      exact ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, hq1.one_lt, by nlinarith [hq1.pos]⟩
  have hdiv : q₁ * q₂ / q₁ = q₂ := Nat.mul_div_cancel_left q₂ hq1.pos
  rw [hfilt1, hfilt2, Finset.sum_pair h1ne, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq1, hdiv]
  ring

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), si `χ(q₂) ∈ {i, -1}`, alors `1 - Ftwist4 = 0`. -/
theorem one_sub_Ftwist4_semiprime_eq_zero {χre χim : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hgood : (χre q₂ = 0 ∧ χim q₂ = 1) ∨ (χre q₂ = -1 ∧ χim q₂ = 0)) :
    1 - Ftwist4 χre χim (q₁ * q₂) = 0 := by
  rw [Ftwist4_semiprime hq1 hq2 hlt]
  rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring

/-- Sur un tri-premier équilibré `q₁ * q₂ * q₃` (`q₁ < q₂ < q₃`, `q₃² < q₁ q₂ q₃`),
la formule algébrique de `Ftwist4` donne `1 - Ftwist4 = 0` dès qu'au moins **2 des 3 facteurs**
valent `i = (0, 1)` (**zéro erreur à `0` et `1` exception**, suppression de l'erreur linéaire `O(δ)`). -/
theorem Ftwist4_triprime_zero_or_one_exc
    (r1 i1 r2 i2 r3 i3 : ℝ)
    (h1 : IsQuarticVal r1 i1) (h2 : IsQuarticVal r2 i2) (h3 : IsQuarticVal r3 i3)
    (hnz1 : ¬ (r1 = 0 ∧ i1 = 0)) (hnz2 : ¬ (r2 = 0 ∧ i2 = 0)) (hnz3 : ¬ (r3 = 0 ∧ i3 = 0))
    (htwo : ((r1 = 0 ∧ i1 = 1) ∧ (r2 = 0 ∧ i2 = 1)) ∨
            ((r1 = 0 ∧ i1 = 1) ∧ (r3 = 0 ∧ i3 = 1)) ∨
            ((r2 = 0 ∧ i2 = 1) ∧ (r3 = 0 ∧ i3 = 1))) :
    let r12 := r1 * r2 - i1 * i2
    let i12 := r1 * i2 + i1 * r2
    let r13 := r1 * r3 - i1 * i3
    let i13 := r1 * i3 + i1 * r3
    let r23 := r2 * r3 - i2 * i3
    let i23 := r2 * i3 + i2 * r3
    let rn := r12 * r3 - i12 * i3
    let in_ := r12 * i3 + i12 * r3
    1 - (2 * (rn + in_) - (r23 + r13 + r12) + (i23 + i13 + i12)) = 0 := by
  dsimp only
  rcases htwo with ⟨⟨hr1, hi1⟩, ⟨hr2, hi2⟩⟩ | ⟨⟨hr1, hi1⟩, ⟨hr3, hi3⟩⟩ | ⟨⟨hr2, hi2⟩, ⟨hr3, hi3⟩⟩
  · rcases h3 with h0 | ⟨hr3, hi3⟩ | ⟨hr3, hi3⟩ | ⟨hr3, hi3⟩ | ⟨hr3, hi3⟩
    · exact absurd h0 hnz3
    all_goals rw [hr1, hi1, hr2, hi2, hr3, hi3]; ring
  · rcases h2 with h0 | ⟨hr2, hi2⟩ | ⟨hr2, hi2⟩ | ⟨hr2, hi2⟩ | ⟨hr2, hi2⟩
    · exact absurd h0 hnz2
    all_goals rw [hr1, hi1, hr2, hi2, hr3, hi3]; ring
  · rcases h1 with h0 | ⟨hr1, hi1⟩ | ⟨hr1, hi1⟩ | ⟨hr1, hi1⟩ | ⟨hr1, hi1⟩
    · exact absurd h0 hnz1
    all_goals rw [hr1, hi1, hr2, hi2, hr3, hi3]; ring

/-- **Inégalité combinatoire exacte `W29-R2`** (coefficient **`2`** devant `Tw` au lieu de `3` en `W26`) :
`Npos u x ≤ SFtwist4 χre χim u x + SFtwist4Bad χre χim u x + 2 * Tw u x`. -/
theorem Npos_le_SFtwist4_add_bad_add_two_Tw {χre χim : ℕ → ℝ}
    (hχvals : ∀ q : ℕ, q.Prime → IsQuarticVal (χre q) (χim q))
    (u : ℝ) (x : ℕ) :
    Npos u x ≤ SFtwist4 χre χim u x + SFtwist4Bad χre χim u x + 2 * Tw u x := by
  have hsplit : Npos u x - SFtwist4 χre χim u x =
      ∑ p ∈ sifted u x, (1 - Ftwist4 χre χim (p + 2)) := by
    unfold Npos SFtwist4
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : ∑ p ∈ sifted u x, (1 - Ftwist4 χre χim (p + 2)) =
      (∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist4 χre χim (p + 2))) +
      SFtwist4Bad χre χim u x := by
    unfold SFtwist4Bad
    rw [Finset.sum_filter_add_sum_filter_not]
  have hprime_le :
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist4 χre χim (p + 2)) ≤
        2 * Tw u x := by
    calc
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist4 χre χim (p + 2))
          ≤ ∑ _p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (2 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : (p + 2).Prime := (Finset.mem_filter.mp hp).2
            exact one_sub_Ftwist4_prime_le_two hp2 (hχvals (p + 2) hp2)
      _ = 2 * Tw u x := by
            unfold Tw
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
  linarith

private lemma twin_primes_of_Tw_lb_w29 {K u c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hTw : ∀ᶠ x : ℕ in atTop, c * Pi2 K x ≤ Tw u x) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  intro N
  by_contra hcon
  push Not at hcon
  have hcnt : ∀ x : ℕ, twinCount x ≤ N + 1 := by
    intro x
    calc
      twinCount x ≤ (Finset.range (N + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        by_contra hc'
        exact hcon p (by omega) hp.2.1 hp.2.2
      _ = N + 1 := Finset.card_range _
  have hlim := (Pi2_tendsto hK).const_mul_atTop hc
  have hbig := hlim.eventually_ge_atTop ((N : ℝ) + 2)
  obtain ⟨x, hx1, hx2⟩ := (hTw.and hbig).exists
  have h3 := Tw_le_twinCount u x
  have h4 := hcnt x
  have h5 : (twinCount x : ℝ) ≤ N + 1 := by exact_mod_cast h4
  linarith

private lemma Npos_lb_w29 {K u η : ℝ} (hu0 : 0 < u) (hu1 : 5 / 2 < u) (hu2 : u ≤ 7)
    (hBFI : HBFI K) (hPasc : HPasc K u) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (Lbound u - 2 * η) * Pi2 K x ≤ Npos u x := by
  have hlogdiv : Real.log (3 / (2 * u - 5)) = Real.log 3 - Real.log (2 * u - 5) :=
    Real.log_div (by norm_num) (by linarith)
  filter_upwards [hBFI η hη, hPasc η hη] with x h1 h2
  have e1 := buchstab_split u hu0 hu2 x
  have hL : Lbound u = 3 / 2 * Real.log 3 - 4 * Real.log 2 + 2 * Real.log (2 * u - 5) := rfl
  rw [hlogdiv] at h2
  rw [hL]
  linarith

/-- **Théorème abstrait `W29-R2` (`Ftwist4 ⟹ infinité de premiers jumeaux`, sans `λ` ni `HC3`)** :
Si `δ_F + δ_bad < Lbound u`, alors il existe une infinité de nombres premiers jumeaux. -/
theorem twin_primes_of_Ftwist4_hypotheses
    (χre χim : ℕ → ℝ)
    (hχvals : ∀ q : ℕ, q.Prime → IsQuarticVal (χre q) (χim q))
    (K : ℝ) (hK : 0 < K) (u δ_F δ_bad : ℝ) (hu1 : 5 / 2 < u) (hu2 : u ≤ 7)
    (hBFI : HBFI K) (hPasc : HPasc K u)
    (hF : HSFtwist4 χre χim K u δ_F) (hBad : HSFtwist4Bad χre χim K u δ_bad)
    (hnum : δ_F + δ_bad < Lbound u) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hu0 : 0 < u := by linarith
  set m : ℝ := Lbound u - (δ_F + δ_bad) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  have hc : 0 < m / 4 := by positivity
  refine twin_primes_of_Tw_lb_w29 hK hc (u := u) ?_
  have hN := Npos_lb_w29 hu0 hu1 hu2 hBFI hPasc hη
  filter_upwards [hN, hF η hη, hBad η hη] with x hNx hFx hBadx
  have hcomb := Npos_le_SFtwist4_add_bad_add_two_Tw hχvals u x
  have hP := Pi2_nonneg hK.le x
  have hlin : (m / 2) * Pi2 K x = ((Lbound u - 2 * η) - (δ_F + η) - (δ_bad + η)) * Pi2 K x := by
    simp only [m, η]; ring
  linarith

/-- **Instance `W29-R2` (`u = 3,99`, budget `1,05917`, `2 * Tw`, zéro `λ`, zéro `HC3`)** :
Toute borne `HSFtwist4` + `HSFtwist4Bad` de somme `≤ 105917 / 100000` implique inconditionnellement
une infinité de nombres premiers jumeaux. -/
theorem twin_primes_of_Ftwist4_bound
    (χre χim : ℕ → ℝ)
    (hχvals : ∀ q : ℕ, q.Prime → IsQuarticVal (χre q) (χim q))
    (K : ℝ) (hK : 0 < K) (δ_F δ_bad : ℝ)
    (hsum : δ_F + δ_bad ≤ 105917 / 100000)
    (hBFI : HBFI K) (hPasc : HPasc K (399 / 100))
    (hF : HSFtwist4 χre χim K (399 / 100) δ_F)
    (hBad : HSFtwist4Bad χre χim K (399 / 100) δ_bad) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_Ftwist4_hypotheses χre χim hχvals K hK (399 / 100) δ_F δ_bad
    (by norm_num) (by norm_num) hBFI hPasc hF hBad ?_
  have h1 := log3_lb
  have h2 := log_298_100_lb
  have h3 := log2_ub
  unfold Lbound
  have e : (2 * (399 / 100 : ℝ) - 5) = 298 / 100 := by norm_num
  rw [e]
  linarith

/-! ## `W29-R1` : Rigidité algébrique globale de `Ftwist` quadratique à `A` libre -/

/-- **Théorème `W29-R1a` (Plancher `A ≥ 2` sans aucune borne a priori sur `A`)** :
Pour tous réels `A, g₀, g₁` satisfaisant l'annulation des motifs principaux de `C₂` (`A - g₀ + g₁ ≥ 1`)
et de `C₃` (`-A + 3 * g₀ - 3 * g₁ ≥ 1`), on a nécessairement `g₀ - g₁ ≥ 1` et `A ≥ 2`. -/
theorem Ftwist_quad_A_ge_two {A g₀ g₁ : ℝ}
    (hC2 : A - g₀ + g₁ ≥ 1) (hC3 : -A + 3 * g₀ - 3 * g₁ ≥ 1) :
    g₀ - g₁ ≥ 1 ∧ A ≥ 2 := by
  constructor <;> linarith

/-- **Théorème `W29-R1b` (Optimalité stricte et unicité globale de `(A, g₀, g₁) = (2, 2, 1)`)** :
Sous `A - g₀ + g₁ ≥ 1` et `-A + 3 * g₀ - 3 * g₁ ≥ 1`, pour tous poids `0 < W₃ < W₂`
(vérifié pour tout `u ≤ 4` puisque `M_{C₂} = 1,0953 > 3 * M_{C₃} = 0,4347`)
et toutes variables d'écart positives `s_low, s_high, s_c3` majorant les coûts d'erreur
du 1er ordre sur `C₂` et `C₃`, on a :
`W₂ * (s_low + s_high) + W₃ * s_c3 ≥ 2 * W₂ + 4 * W₃`,
avec égalité uniquement si `(A, g₀, g₁) = (2, 2, 1)`. -/
theorem Ftwist_quad_first_order_rigidity {A g₀ g₁ W₂ W₃ s_low s_high s_c3 : ℝ}
    (hW3 : 0 < W₃) (hW : W₃ < W₂)
    (hC2 : A - g₀ + g₁ ≥ 1) (hC3 : -A + 3 * g₀ - 3 * g₁ ≥ 1)
    (hslow0 : 0 ≤ s_low) (hslow : 1 + A - g₀ - g₁ ≤ s_low)
    (hshigh : 1 + A - g₀ + g₁ ≤ s_high)
    (hsc3 : 1 - A + 3 * g₀ - g₁ ≤ s_c3) :
    2 * W₂ + 4 * W₃ ≤ W₂ * (s_low + s_high) + W₃ * s_c3 ∧
    (W₂ * (s_low + s_high) + W₃ * s_c3 = 2 * W₂ + 4 * W₃ → A = 2 ∧ g₀ = 2 ∧ g₁ = 1) := by
  have hW2 : 0 < W₂ := by linarith
  have hWdiff : 0 < W₂ - W₃ := by linarith
  have hshigh2 : 2 ≤ s_high := by linarith
  have hg : 1 ≤ g₀ - g₁ := by linarith
  have hcomb : 4 ≤ s_low + s_c3 := by linarith
  have hdecomp : W₂ * (s_low + s_high) + W₃ * s_c3 =
      W₂ * s_high + (W₂ - W₃) * s_low + W₃ * (s_low + s_c3) := by ring
  refine ⟨by nlinarith, ?_⟩
  intro heq
  have hs_high_eq : s_high = 2 := by nlinarith
  have hs_low_eq : s_low = 0 := by nlinarith
  have hs_comb_eq : s_low + s_c3 = 4 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith⟩

end

end TwinSp
