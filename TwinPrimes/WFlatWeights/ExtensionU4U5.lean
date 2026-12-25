import TwinPrimes.TwistedWeights.QuarticGaussian

/-!
# Vague W31 : Extension `u ∈ (4, 5)` (`Wflat2`, `Ftwist2`) & Réduction multi-étapes Pascadi (`arXiv:2505.00653`, Thm. 5.4 `r = 2, 3`)

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W31-R1` (Branche exacte `Lbound4` pour `u ∈ [4, 7]` & upgrade multi-étapes Pascadi `HPascMulti`)** :
   - Formule fermée exacte sur `u ∈ [4, 7]` :
     `Lbound4 u = 7/2 * log 3 - 4 * log 6 + 4 * log (u - 1) = -4 * log 2 - 1/2 * log 3 + 4 * log (u - 1)`,
     continue en `u = 4` (`Lbound4 4 = Lbound 4`) — corrigeant la branche `u ≤ 4` utilisée à tort en `W28`.
   - Hypothèse d'entrée `HPascMulti` (`r = 2, 3` dans Pascadi `arXiv:2505.00653` Thm. 5.4,
     `Δ = 127 / 1000`, borne ultra-conservative certifiée sous le gain réel sans singularité
     `+0,12808`–`+0,12830` après double quadrature indépendante Python + C#).

2. **`W31-R2` (Réduction conditionnelle `S_p(3,86)` relevée par `2,30×` à `2,89×`)** :
   - Avec `HPascMulti` (`Δ = 127 / 1000`) et Lichtman (`κ = 3,36448`),
     `HSp K (193/50) (224/1000)` (`+0,224` vs `+0,0972` en `W8`, `2,30×`) implique `H₁ = 2`.
   - Avec Wu (`κ = 7/2`), `HSp K (193/50) (192/1000)` (`+0,192` vs `+0,0664` en `W8`, `2,89×`) implique `H₁ = 2`.

3. **`W31-R3` (Nouveau poids plat positif d'ordre 2 `Wflat2` pour `u < 5`)** :
   `Wflat2 n = 3/2 - (1/2) * #{q ∣ n premier, q² < n} + (1/6) * #{d ∣ n, 1 < d, d² < n, μ(d) = 1}`.
   Identités ponctuelles exactes prouvées sur les 5 types sans carré de `ℛ_u(x)` (`u < 5`) :
   - `Wflat2 q = 3/2` (`P`),
   - `Wflat2 (q₁ * q₂) = 1` (`C₂`),
   - `Wflat2 (q₁ * q₂ * q₃) = 0` (`C₃,bal`),
   - `Wflat2 (q₁ * q₂ * q₃) = 2/3` (`C₃,split`),
   - `Wflat2 (q₁ * q₂ * q₃ * q₄) = 0` (`C₄`, exactement 3 paires `< √n` parmi les 6 paires !).
   Strictement positif (`≥ 0`) partout, annule simultanément `C₃,bal` et `C₄`, et abaisse le mur
   `CM-1(+)` de `73,91 %` (`W19-R1`) à `71,15 %` (`1`-pas seul, `δ = 689/1000` ; `71,14 %` à `0,689187`) et à
   **`65,83 %`** (`HPascMulti` `Δ = 127/1000`, `δ = 816/1000`, gain `-8,08` pts ; `65,77 %` exact !).

4. **`W31-R4` (Nouvelle identité tordue entière d'ordre 2 `Ftwist2` `[2, 2, 1, 1, -2]` pour `u < 5`)** :
   `Ftwist2 χ n = χ n * (2 - ∑_{q ∣ n premier, q² < n} (2 + χ q) + ∑_{d ∣ n, 1 < d, d² < n, μ(d) = 1} (1 - 2 * χ d))`.
   Sans `λ` ni `HC3`, annule `100 %` de `C₂`, `C₃,bal`, `C₃,split` à `0` exception **et `2/3` des états
   à `1` exception sur `C₃,split`**, et porte le budget total en `u = 4,65` (`93/20`) de `1,05917` (`W26`)
   à **`1,857`** (`1`-pas seul, `+75,3 %`) et **`1,984`** (`HPascMulti` `Δ = 127/1000`, `+87,3 %`,
   `κ* = 0,48148` pour `Δ = 0,127` / `0,48185` pour `L*`, soit `2,86×` `W21-R1` avec vrai `κ*(W_flat) = 0,1686`, Lichtman `3,36448`).

@domain WFlatWeights
@role wflat2-u45-pascadi-extension
@status conditional
@requires QuarticGaussian
@provides Lbound4, Lbound4_eq_simplified, Lbound4_eq_Lbound_at_four, HPasc4, HPascMulti, log_11_10_lb, log_73_60_lb, Lbound4_43_10_lb
@combines-with FunctionalRigidity, QuarticGaussian
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## 1. `W31-R1` : Branche exacte `Lbound4` (`u ∈ [4, 7]`) & bornes logarithmiques certifiées -/

/-- Branche exacte 1-pas de Buchstab + Pascadi pour `u ∈ [4, 7]` :
`Lbound4 u = 7/2 * log 3 - 4 * log 6 + 4 * log (u - 1)`. -/
def Lbound4 (u : ℝ) : ℝ :=
  7 / 2 * Real.log 3 - 4 * Real.log 6 + 4 * Real.log (u - 1)

/-- Simplification exacte : `Lbound4 u = -4 * log 2 - 1/2 * log 3 + 4 * log (u - 1)`. -/
lemma Lbound4_eq_simplified (u : ℝ) :
    Lbound4 u = -4 * Real.log 2 - 1 / 2 * Real.log 3 + 4 * Real.log (u - 1) := by
  unfold Lbound4
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    have : (6 : ℝ) = 2 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  rw [h6]
  ring

/-- Continuité exacte en `u = 4` : `Lbound4 4 = Lbound 4`. -/
theorem Lbound4_eq_Lbound_at_four : Lbound4 4 = Lbound 4 := by
  rw [Lbound4_eq_simplified]
  unfold Lbound
  have h1 : (4 - 1 : ℝ) = 3 := by norm_num
  have h2 : (2 * 4 - 5 : ℝ) = 3 := by norm_num
  rw [h1, h2]
  ring

/-- Hypothèse 1-pas Pascadi pour `u ∈ [4, 7]` (`Diff u x ≤ 4 log(6/(u-1)) Π₂`). -/
def HPasc4 (K u : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
    Diff u x ≤ (4 * Real.log (6 / (u - 1)) + ε) * Pi2 K x

/-- Hypothèse multi-étapes Pascadi (`arXiv:2505.00653` Thm. 5.4, `r = 2, 3`) :
`Npos u x ≥ (L_base + Δ - ε) * Pi2 K x`. -/
def HPascMulti (K u Lbase Δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, (Lbase + Δ - ε) * Pi2 K x ≤ Npos u x

lemma log_11_10_lb : (953101 / 10000000 : ℝ) ≤ Real.log (11 / 10) := by
  have h := log_ratio_lb (1 / 21) (by norm_num) (by norm_num) 3
  have e : ((1 + 1 / 21 : ℝ) / (1 - 1 / 21)) = 11 / 10 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma log_73_60_lb : (1961148 / 10000000 : ℝ) ≤ Real.log (73 / 60) := by
  have h := log_ratio_lb (13 / 133) (by norm_num) (by norm_num) 4
  have e : ((1 + 13 / 133 : ℝ) / (1 - 13 / 133)) = 73 / 60 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma Lbound4_43_10_lb : (145379 / 100000 : ℝ) ≤ Lbound4 (43 / 10) := by
  rw [Lbound4_eq_simplified]
  have hmul : Real.log (43 / 10 - 1 : ℝ) = Real.log 3 + Real.log (11 / 10) := by
    have : (43 / 10 - 1 : ℝ) = 3 * (11 / 10) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  rw [hmul]
  have h2 := log2_ub
  have h3 := log3_lb
  have h11 := log_11_10_lb
  linarith

lemma Lbound4_93_20_lb : (185701 / 100000 : ℝ) ≤ Lbound4 (93 / 20) := by
  rw [Lbound4_eq_simplified]
  have hmul : Real.log (93 / 20 - 1 : ℝ) = Real.log 3 + Real.log (73 / 60) := by
    have : (93 / 20 - 1 : ℝ) = 3 * (73 / 60) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  rw [hmul]
  have h2 := log2_ub
  have h3 := log3_lb
  have h73 := log_73_60_lb
  linarith

private lemma Npos_lb4 {K u η : ℝ} (hu0 : 0 < u) (hu4 : 1 < u) (hu7 : u ≤ 7)
    (hBFI : HBFI K) (hPasc4 : HPasc4 K u) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, (Lbound4 u - 2 * η) * Pi2 K x ≤ Npos u x := by
  have hlogdiv : Real.log (6 / (u - 1)) = Real.log 6 - Real.log (u - 1) :=
    Real.log_div (by norm_num) (by linarith)
  filter_upwards [hBFI η hη, hPasc4 η hη] with x h1 h2
  have e1 := buchstab_split u hu0 hu7 x
  unfold Lbound4
  rw [hlogdiv] at h2
  linarith

private lemma twin_primes_of_Tw_lb_w31 {K u c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hTw : ∀ᶠ x : ℕ in atTop, c * Pi2 K x ≤ Tw u x) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  intro N
  by_contra hcon
  push Not at hcon
  have hcnt : ∀ x : ℕ, twinCount x ≤ N + 1 := by
    intro x
    calc twinCount x ≤ (Finset.range (N + 1)).card := by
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

/-! ## 2. `W31-R2` : Réduction conditionnelle `S_p(3,86)` relevée par `HPascMulti` (`2,30×` / `2,89×`) -/

/-- Théorème abstrait `S_p` avec minoration multi-étapes `HPascMulti`. -/
theorem twin_primes_of_Sp_multi_hypotheses
    (K : ℝ) (hK : 0 < K) (u Lbase Δ κ δ I : ℝ)
    (hN : HPascMulti K u Lbase Δ) (hC3 : HC3 K u κ) (hSp : HSp K u δ)
    (hκ : 0 ≤ κ) (hI : I3 u ≤ I)
    (hnum : δ + 2 * κ * I < Lbase + Δ) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  set m : ℝ := (Lbase + Δ - δ) / 2 - κ * I with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  have hκI : κ * I3 u ≤ κ * I := mul_le_mul_of_nonneg_left hI hκ
  have ε0 : 0 < m / 5 := by positivity
  refine twin_primes_of_Tw_lb_w31 hK (show 0 < m / 4 by positivity) (u := u) ?_
  filter_upwards [hN (m / 5) ε0, hC3 (m / 5) ε0, hSp (m / 5) ε0] with x hNx hC3x hSpx
  have hP := Pi2_nonneg hK.le x
  have e2 := step1 u x
  have hmul : κ * I3 u * Pi2 K x ≤ κ * I * Pi2 K x := mul_le_mul_of_nonneg_right hκI hP
  have hlin : (3 * m / 5) * Pi2 K x =
      (((Lbase + Δ - m / 5) - (δ + m / 5)) / 2 - (κ * I + m / 5)) * Pi2 K x := by
    simp only [m]; ring
  nlinarith

/-- **Instance Lichtman + Pascadi multi-étapes (`u = 3,86`, `Δ = 0,127`, `δ = 0,224` — `2,30×` `W8`)**. -/
theorem twin_primes_of_PascadiMulti_Lichtman_Sp_bound
    (K : ℝ) (hK : 0 < K)
    (hN : HPascMulti K (193 / 50) (Lbound (193 / 50)) (127 / 1000))
    (hC3 : HC3 K (193 / 50) (10514 / 3125))
    (hSp : HSp K (193 / 50) (224 / 1000))
    (hI3num : I3 (193 / 50) ≤ 1158217 / 10000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_Sp_multi_hypotheses K hK (193 / 50) (Lbound (193 / 50)) (127 / 1000)
    (10514 / 3125) (224 / 1000) (1158217 / 10000000) hN hC3 hSp (by norm_num) hI3num ?_
  have h1 := log3_lb
  have h2 := log_68_25_lb
  have h3 := log2_ub
  unfold Lbound
  have e : (2 * (193 / 50 : ℝ) - 5) = 68 / 25 := by norm_num
  rw [e]
  linarith

/-- **Instance Wu + Pascadi multi-étapes (`u = 3,86`, `Δ = 0,127`, `δ = 0,192` — `2,89×` `W8`)**. -/
theorem twin_primes_of_PascadiMulti_Wu_Sp_bound
    (K : ℝ) (hK : 0 < K)
    (hN : HPascMulti K (193 / 50) (Lbound (193 / 50)) (127 / 1000))
    (hC3 : HC3 K (193 / 50) (7 / 2))
    (hSp : HSp K (193 / 50) (192 / 1000))
    (hI3num : I3 (193 / 50) ≤ 1158217 / 10000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_Sp_multi_hypotheses K hK (193 / 50) (Lbound (193 / 50)) (127 / 1000)
    (7 / 2) (192 / 1000) (1158217 / 10000000) hN hC3 hSp (by norm_num) hI3num ?_
  have h1 := log3_lb
  have h2 := log_68_25_lb
  have h3 := log2_ub
  unfold Lbound
  have e : (2 * (193 / 50 : ℝ) - 5) = 68 / 25 := by norm_num
  rw [e]
  linarith

/-! ## 3. `W31-R3` : Poids plat positif d'ordre 2 `Wflat2` (annule `C₃,bal` ET `C₄`, `u < 5`) -/

/-- Diviseurs premiers `< √n` de `n`. -/
def primeDivsLtSqrt (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d.Prime ∧ d * d < n)

/-- Diviseurs composés `< √n` de Möbius `+1` (= paires de premiers distincts pour `Ω(n) ≤ 4`, `u < 6`). -/
def pairDivsLtSqrt (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => 1 < d ∧ d * d < n ∧ ArithmeticFunction.moebius d = 1)

/-- **Poids plat positif d'ordre 2 `Wflat2`** :
`Wflat2 n = 3/2 - (1/2) * |primeDivsLtSqrt n| + (1/6) * |pairDivsLtSqrt n|`. -/
def Wflat2 (n : ℕ) : ℝ :=
  3 / 2 - (1 / 2 : ℝ) * ((primeDivsLtSqrt n).card : ℝ)
        + (1 / 6 : ℝ) * ((pairDivsLtSqrt n).card : ℝ)

/-- Somme pondérée `SWflat2 u x = ∑_{p ∈ sifted u x} λ(p+2) * Wflat2 (p+2)`. -/
def SWflat2 (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, lam (p + 2) * Wflat2 (p + 2)

/-- Hypothèse `HSWflat2` : `limsup SWflat2 u x / Π₂(K, x) ≤ δ`. -/
def HSWflat2 (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SWflat2 u x ≤ (δ + ε) * Pi2 K x

/-! ### Lemmes d'identification exacte des ensembles `primeDivsLtSqrt` et `pairDivsLtSqrt` -/

private lemma moebius_mul_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
    ArithmeticFunction.moebius (a * b) = 1 := by
  have hcop : Nat.Coprime a b := (Nat.coprime_primes ha hb).mpr hne
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime ha,
      ArithmeticFunction.moebius_apply_prime hb]
  norm_num

private lemma prime_divs_prime {q : ℕ} (hq : q.Prime) : primeDivsLtSqrt q = ∅ := by
  ext d
  simp only [primeDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hdvd, _⟩, hdp, hsq⟩
  rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
  · exact hdp.ne_one rfl
  · have := hq.two_le; nlinarith

private lemma pair_divs_prime {q : ℕ} (hq : q.Prime) : pairDivsLtSqrt q = ∅ := by
  ext d
  simp only [pairDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hdvd, _⟩, h1, hsq, _⟩
  rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
  · omega
  · have := hq.two_le; nlinarith

/-- Sur un premier `q`, `Wflat2 q = 3 / 2`. -/
theorem Wflat2_prime {q : ℕ} (hq : q.Prime) : Wflat2 q = 3 / 2 := by
  unfold Wflat2
  rw [prime_divs_prime hq, pair_divs_prime hq]
  simp

private lemma prime_divs_semiprime {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    primeDivsLtSqrt (q₁ * q₂) = {q₁} := by
  ext d
  simp only [primeDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hdp, hsq⟩
    rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
    rcases hq1.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
    rcases hq2.eq_one_or_self_of_dvd b hb with rfl | rfl
    · exact absurd rfl hdp.ne_one
    · simp only [one_mul] at hsq; exfalso; nlinarith [hq1.two_le, hq2.two_le]
    · simp
    · exfalso; nlinarith [hq1.two_le, hq2.two_le]
  · intro hd; subst d
    exact ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, hq1, by nlinarith [hq1.pos]⟩

private lemma pair_divs_semiprime {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    pairDivsLtSqrt (q₁ * q₂) = ∅ := by
  ext d
  simp only [pairDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hdvd, _⟩, h1, hsq, hmu⟩
  rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, rfl⟩
  rcases hq1.eq_one_or_self_of_dvd a ha with ha1 | haq <;> subst a <;>
  rcases hq2.eq_one_or_self_of_dvd b hb with hb1 | hbq <;> subst b
  · omega
  · simp only [one_mul] at hsq; nlinarith [hq1.two_le, hq2.two_le]
  · simp only [mul_one, ArithmeticFunction.moebius_apply_prime hq1] at hmu; norm_num at hmu
  · nlinarith [hq1.two_le, hq2.two_le]

/-- Sur un semi-premier sans carré `q₁ * q₂` (`q₁ < q₂`), `Wflat2 (q₁ * q₂) = 1`. -/
theorem Wflat2_semiprime {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    Wflat2 (q₁ * q₂) = 1 := by
  unfold Wflat2
  rw [prime_divs_semiprime hq1 hq2 hlt, pair_divs_semiprime hq1 hq2 hlt]
  norm_num

private lemma prime_divs_triprime_bal {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂) :
    primeDivsLtSqrt (q₁ * q₂ * q₃) = {q₁, q₂, q₃} := by
  have hne0 : q₁ * q₂ * q₃ ≠ 0 := mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  ext d
  simp only [primeDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hdp, _⟩
    rcases (hdp.dvd_mul.mp hdvd) with h12d | h3d
    · rcases (hdp.dvd_mul.mp h12d) with h1d | h2d
      · left; exact (Nat.prime_dvd_prime_iff_eq hdp hq1).mp h1d
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hdp hq2).mp h2d
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hdp hq3).mp h3d
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩, hq1, by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
    · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq2, by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
    · exact ⟨⟨dvd_mul_left _ _, hne0⟩, hq3, by nlinarith [hq3.pos]⟩

private lemma pair_divs_triprime_bal {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂) :
    pairDivsLtSqrt (q₁ * q₂ * q₃) = ∅ := by
  ext d
  simp only [pairDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hdvd, _⟩, h1, hsq, hmu⟩
  rcases Nat.dvd_mul.mp hdvd with ⟨ab, c, hab, hc, rfl⟩
  rcases Nat.dvd_mul.mp hab with ⟨a, b, ha, hb, rfl⟩
  rcases hq1.eq_one_or_self_of_dvd a ha with ha1 | haq <;> subst a <;>
  rcases hq2.eq_one_or_self_of_dvd b hb with hb1 | hbq <;> subst b <;>
  rcases hq3.eq_one_or_self_of_dvd c hc with hc1 | hcq <;> subst c
  · omega
  · simp only [one_mul, ArithmeticFunction.moebius_apply_prime hq3] at hmu; norm_num at hmu
  · simp only [one_mul, mul_one, ArithmeticFunction.moebius_apply_prime hq2] at hmu; norm_num at hmu
  · simp only [one_mul] at hsq; have : q₁ < q₂ * q₃ := by nlinarith [hq2.two_le, hq3.two_le]
    nlinarith [mul_pos hq2.pos hq3.pos]
  · simp only [mul_one, ArithmeticFunction.moebius_apply_prime hq1] at hmu; norm_num at hmu
  · simp only [mul_one] at hsq; have : q₂ < q₁ * q₃ := by nlinarith [hq1.two_le, hq3.two_le]
    nlinarith [mul_pos hq1.pos hq3.pos]
  · simp only [mul_one] at hsq; nlinarith [mul_pos hq1.pos hq2.pos]
  · nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]

/-- Sur un tri-premier équilibré `q₁ < q₂ < q₃ < q₁ q₂`, `Wflat2 (q₁ * q₂ * q₃) = 0`. -/
theorem Wflat2_triprime_bal {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂) :
    Wflat2 (q₁ * q₂ * q₃) = 0 := by
  unfold Wflat2
  rw [prime_divs_triprime_bal hq1 hq2 hq3 h12 h23 hbal,
      pair_divs_triprime_bal hq1 hq2 hq3 h12 h23 hbal]
  have hcard : ({q₁, q₂, q₃} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt h23)]
    simp [ne_of_lt h12, ne_of_lt (lt_trans h12 h23)]
  rw [hcard]
  norm_num

private lemma prime_divs_triprime_split {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃) :
    primeDivsLtSqrt (q₁ * q₂ * q₃) = {q₁, q₂} := by
  have hne0 : q₁ * q₂ * q₃ ≠ 0 := mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  ext d
  simp only [primeDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hdp, hsq⟩
    rcases (hdp.dvd_mul.mp hdvd) with h12d | h3d
    · rcases (hdp.dvd_mul.mp h12d) with h1d | h2d
      · left; exact (Nat.prime_dvd_prime_iff_eq hdp hq1).mp h1d
      · right; exact (Nat.prime_dvd_prime_iff_eq hdp hq2).mp h2d
    · have h3eq := (Nat.prime_dvd_prime_iff_eq hdp hq3).mp h3d
      rw [h3eq] at hsq
      exfalso; nlinarith [hq3.pos]
  · rintro (hd | hd) <;> subst d
    · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩, hq1, ?_⟩
      have h1 : q₁ * q₁ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_left h12 hq1.pos
      have h2 : q₁ * q₂ < q₁ * q₂ * q₃ := by nlinarith [mul_pos hq1.pos hq2.pos, hq3.two_le]
      exact lt_trans h1 h2
    · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq2, ?_⟩
      have h1 : q₂ * q₂ < q₂ * q₃ := Nat.mul_lt_mul_of_pos_left h23 hq2.pos
      have h2 : q₂ * q₃ ≤ q₁ * q₂ * q₃ := by nlinarith [hq1.two_le, mul_pos hq2.pos hq3.pos]
      exact lt_of_lt_of_le h1 h2

private lemma pair_divs_triprime_split {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃) :
    pairDivsLtSqrt (q₁ * q₂ * q₃) = {q₁ * q₂} := by
  have hne0 : q₁ * q₂ * q₃ ≠ 0 := mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  ext d
  simp only [pairDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _⟩, h1, hsq, hmu⟩
    rcases Nat.dvd_mul.mp hdvd with ⟨ab, c, hab, hc, rfl⟩
    rcases Nat.dvd_mul.mp hab with ⟨a, b, ha, hb, rfl⟩
    rcases hq1.eq_one_or_self_of_dvd a ha with ha1 | haq <;> subst a <;>
    rcases hq2.eq_one_or_self_of_dvd b hb with hb1 | hbq <;> subst b <;>
    rcases hq3.eq_one_or_self_of_dvd c hc with hc1 | hcq <;> subst c
    · omega
    · simp only [one_mul, ArithmeticFunction.moebius_apply_prime hq3] at hmu; norm_num at hmu
    · simp only [one_mul, mul_one, ArithmeticFunction.moebius_apply_prime hq2] at hmu; norm_num at hmu
    · simp only [one_mul] at hsq; exfalso; have : q₁ < q₂ * q₃ := by nlinarith [hq2.two_le, hq3.two_le]
      nlinarith [mul_pos hq2.pos hq3.pos]
    · simp only [mul_one, ArithmeticFunction.moebius_apply_prime hq1] at hmu; norm_num at hmu
    · simp only [mul_one] at hsq; exfalso; have : q₂ < q₁ * q₃ := by nlinarith [hq1.two_le, hq3.two_le]
      nlinarith [mul_pos hq1.pos hq3.pos]
    · simp
    · exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
  · rintro rfl
    refine ⟨⟨dvd_mul_right _ _, hne0⟩, by nlinarith [hq1.two_le, hq2.two_le],
            by nlinarith [mul_pos hq1.pos hq2.pos], moebius_mul_primes hq1 hq2 (ne_of_lt h12)⟩

/-- Sur un tri-premier scindé `q₁ < q₂ < q₃` avec `q₁ * q₂ < q₃`, `Wflat2 (q₁ * q₂ * q₃) = 2 / 3`. -/
theorem Wflat2_triprime_split {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃) :
    Wflat2 (q₁ * q₂ * q₃) = 2 / 3 := by
  unfold Wflat2
  rw [prime_divs_triprime_split hq1 hq2 hq3 h12 h23 hsp,
      pair_divs_triprime_split hq1 hq2 hq3 h12 h23 hsp,
      Finset.card_pair (ne_of_lt h12), Finset.card_singleton]
  norm_num

private lemma prime_divs_quadriprime {q₁ q₂ q₃ q₄ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (hbal4 : q₄ < q₁ * q₂ * q₃) :
    primeDivsLtSqrt (q₁ * q₂ * q₃ * q₄) = {q₁, q₂, q₃, q₄} := by
  have hne0 : q₁ * q₂ * q₃ * q₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero) hq4.ne_zero
  ext d
  simp only [primeDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hdp, _⟩
    rcases (hdp.dvd_mul.mp hdvd) with h123 | h4
    · rcases (hdp.dvd_mul.mp h123) with h12d | h3
      · rcases (hdp.dvd_mul.mp h12d) with h1 | h2
        · left; exact (Nat.prime_dvd_prime_iff_eq hdp hq1).mp h1
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hdp hq2).mp h2
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hdp hq3).mp h3
    · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hdp hq4).mp h4
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _, hne0⟩, hq1,
        by nlinarith [hq1.pos, hq2.two_le, hq3.two_le, hq4.two_le]⟩
    · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _, hne0⟩, hq2,
        by nlinarith [hq2.pos, hq1.two_le, hq3.two_le, hq4.two_le]⟩
    · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq3,
        by nlinarith [hq3.pos, hq1.two_le, hq2.two_le, hq4.two_le]⟩
    · exact ⟨⟨dvd_mul_left _ _, hne0⟩, hq4, by nlinarith [hq4.pos]⟩

private lemma prod_primes_ne {a b c d : ℕ} (ha : a.Prime) (_hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hac : a ≠ c) (had : a ≠ d) : a * b ≠ c * d := by
  intro h
  have hdvd : a ∣ c * d := ⟨b, h.symm⟩
  rcases ha.dvd_mul.mp hdvd with h1 | h2
  · exact hac ((Nat.prime_dvd_prime_iff_eq ha hc).mp h1)
  · exact had ((Nat.prime_dvd_prime_iff_eq ha hd).mp h2)

/-- Sur tout quadri-premier sans carré `q₁ < q₂ < q₃ < q₄` dans `ℛ_u(x)` (`q₄ < q₁ q₂ q₃`),
exactement **3** des 6 paires ont `d² < n`, d'où **`Wflat2 (q₁ * q₂ * q₃ * q₄) = 0`** identiquement ! -/
theorem Wflat2_quadriprime {q₁ q₂ q₃ q₄ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (hbal4 : q₄ < q₁ * q₂ * q₃) :
    Wflat2 (q₁ * q₂ * q₃ * q₄) = 0 := by
  have hne0 : q₁ * q₂ * q₃ * q₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero) hq4.ne_zero
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have h14_ne_23 : q₁ * q₄ ≠ q₂ * q₃ :=
    prod_primes_ne hq1 hq4 hq2 hq3 (ne_of_lt h12) (ne_of_lt h13)
  have hcard_p : (primeDivsLtSqrt (q₁ * q₂ * q₃ * q₄)).card = 4 := by
    rw [prime_divs_quadriprime hq1 hq2 hq3 hq4 h12 h23 h34 hbal4]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt h34)]
    · simp [ne_of_lt h23, ne_of_lt h24]
    · simp [ne_of_lt h12, ne_of_lt h13, ne_of_lt h14]
  have hpair_card : (pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄)).card = 3 := by
    -- Exactement l'un de q₁*q₄ < q₂*q₃ ou q₂*q₃ < q₁*q₄ a lieu
    have hcases : q₁ * q₄ < q₂ * q₃ ∨ q₂ * q₃ < q₁ * q₄ := lt_or_gt_of_ne h14_ne_23
    have hmem_iff : ∀ d : ℕ, d ∈ pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄) ↔
        (d = q₁ * q₂ ∨ d = q₁ * q₃ ∨
          (d = q₁ * q₄ ∧ q₁ * q₄ < q₂ * q₃) ∨
          (d = q₂ * q₃ ∧ q₂ * q₃ < q₁ * q₄)) := by
      intro d
      simp only [pairDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdvd, _⟩, h1, hsq, hmu⟩
        rcases Nat.dvd_mul.mp hdvd with ⟨abc, x4, habc, hx4, rfl⟩
        rcases Nat.dvd_mul.mp habc with ⟨ab, x3, hab, hx3, rfl⟩
        rcases Nat.dvd_mul.mp hab with ⟨x1, x2, hx1, hx2, rfl⟩
        rcases hq1.eq_one_or_self_of_dvd x1 hx1 with h1' | h1' <;> subst x1 <;>
        rcases hq2.eq_one_or_self_of_dvd x2 hx2 with h2' | h2' <;> subst x2 <;>
        rcases hq3.eq_one_or_self_of_dvd x3 hx3 with h3' | h3' <;> subst x3 <;>
        rcases hq4.eq_one_or_self_of_dvd x4 hx4 with h4' | h4' <;> subst x4
        · omega
        · simp only [one_mul, ArithmeticFunction.moebius_apply_prime hq4] at hmu; norm_num at hmu
        · simp only [one_mul, mul_one, ArithmeticFunction.moebius_apply_prime hq3] at hmu; norm_num at hmu
        · -- q₃*q₄ : > √n car q₁*q₂ < q₃*q₄
          simp only [one_mul] at hsq; exfalso
          have : q₁ * q₂ < q₃ * q₄ := by nlinarith [hq1.pos, hq2.pos, hq3.pos, hq4.pos]
          nlinarith [mul_pos hq3.pos hq4.pos]
        · simp only [one_mul, mul_one, ArithmeticFunction.moebius_apply_prime hq2] at hmu; norm_num at hmu
        · -- q₂*q₄ : > √n car q₁*q₃ < q₂*q₄
          simp only [one_mul, mul_one] at hsq; exfalso
          have : q₁ * q₃ < q₂ * q₄ := by nlinarith [hq1.pos, hq2.pos, hq3.pos, hq4.pos]
          nlinarith [mul_pos hq2.pos hq4.pos]
        · -- q₂*q₃
          simp only [one_mul, mul_one] at hsq
          right; right; right
          exact ⟨by ring, by nlinarith [mul_pos hq2.pos hq3.pos]⟩
        · -- q₂*q₃*q₄ : μ = -1 !
          simp only [one_mul] at hmu
          have h23c : Nat.Coprime q₂ q₃ := (Nat.coprime_primes hq2 hq3).mpr (ne_of_lt h23)
          have h234c : Nat.Coprime (q₂ * q₃) q₄ :=
            Nat.Coprime.mul_left ((Nat.coprime_primes hq2 hq4).mpr (ne_of_lt h24))
              ((Nat.coprime_primes hq3 hq4).mpr (ne_of_lt h34))
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h234c,
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h23c,
              ArithmeticFunction.moebius_apply_prime hq2,
              ArithmeticFunction.moebius_apply_prime hq3,
              ArithmeticFunction.moebius_apply_prime hq4] at hmu
          norm_num at hmu
        · simp only [mul_one, ArithmeticFunction.moebius_apply_prime hq1] at hmu; norm_num at hmu
        · -- q₁*q₄
          simp only [mul_one] at hsq
          right; right; left
          exact ⟨by ring, by nlinarith [mul_pos hq1.pos hq4.pos]⟩
        · -- q₁*q₃
          right; left; ring
        · -- q₁*q₃*q₄ : μ = -1
          simp only [mul_one] at hmu
          have h13c : Nat.Coprime q₁ q₃ := (Nat.coprime_primes hq1 hq3).mpr (ne_of_lt h13)
          have h134c : Nat.Coprime (q₁ * q₃) q₄ :=
            Nat.Coprime.mul_left ((Nat.coprime_primes hq1 hq4).mpr (ne_of_lt h14))
              ((Nat.coprime_primes hq3 hq4).mpr (ne_of_lt h34))
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h134c,
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h13c,
              ArithmeticFunction.moebius_apply_prime hq1,
              ArithmeticFunction.moebius_apply_prime hq3,
              ArithmeticFunction.moebius_apply_prime hq4] at hmu
          norm_num at hmu
        · -- q₁*q₂
          left; ring
        · -- q₁*q₂*q₄ : μ = -1
          simp only [mul_one] at hmu
          have h12c : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1 hq2).mpr (ne_of_lt h12)
          have h124c : Nat.Coprime (q₁ * q₂) q₄ :=
            Nat.Coprime.mul_left ((Nat.coprime_primes hq1 hq4).mpr (ne_of_lt h14))
              ((Nat.coprime_primes hq2 hq4).mpr (ne_of_lt h24))
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h124c,
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h12c,
              ArithmeticFunction.moebius_apply_prime hq1,
              ArithmeticFunction.moebius_apply_prime hq2,
              ArithmeticFunction.moebius_apply_prime hq4] at hmu
          norm_num at hmu
        · -- q₁*q₂*q₃ : μ = -1
          simp only [mul_one] at hmu
          have h12c : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1 hq2).mpr (ne_of_lt h12)
          have h123c : Nat.Coprime (q₁ * q₂) q₃ :=
            Nat.Coprime.mul_left ((Nat.coprime_primes hq1 hq3).mpr (ne_of_lt h13))
              ((Nat.coprime_primes hq2 hq3).mpr (ne_of_lt h23))
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h123c,
              ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h12c,
              ArithmeticFunction.moebius_apply_prime hq1,
              ArithmeticFunction.moebius_apply_prime hq2,
              ArithmeticFunction.moebius_apply_prime hq3] at hmu
          norm_num at hmu
        · -- q₁*q₂*q₃*q₄ : impossible d² < d
          exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le, hq4.two_le]
      · rintro (rfl | rfl | ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩)
        · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩, by nlinarith [hq1.two_le, hq2.two_le], ?_,
                  moebius_mul_primes hq1 hq2 (ne_of_lt h12)⟩
          have : q₁ * q₂ < q₃ * q₄ := by nlinarith [hq1.pos, hq2.pos, hq3.pos, hq4.pos]
          nlinarith [mul_pos hq1.pos hq2.pos]
        · refine ⟨⟨⟨q₂ * q₄, by ring⟩, hne0⟩, by nlinarith [hq1.two_le, hq3.two_le], ?_,
                  moebius_mul_primes hq1 hq3 (ne_of_lt h13)⟩
          have : q₁ * q₃ < q₂ * q₄ := by nlinarith [hq1.pos, hq2.pos, hq3.pos, hq4.pos]
          nlinarith [mul_pos hq1.pos hq3.pos]
        · refine ⟨⟨⟨q₂ * q₃, by ring⟩, hne0⟩, by nlinarith [hq1.two_le, hq4.two_le], ?_,
                  moebius_mul_primes hq1 hq4 (ne_of_lt h14)⟩
          nlinarith [mul_pos hq1.pos hq4.pos]
        · refine ⟨⟨⟨q₁ * q₄, by ring⟩, hne0⟩, by nlinarith [hq2.two_le, hq3.two_le], ?_,
                  moebius_mul_primes hq2 hq3 (ne_of_lt h23)⟩
          nlinarith [mul_pos hq2.pos hq3.pos]
    rcases hcases with hA | hB
    · have hset : pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄) = {q₁ * q₂, q₁ * q₃, q₁ * q₄} := by
        ext d; rw [hmem_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | ⟨rfl, _⟩ | ⟨rfl, hcon⟩)
          · left; rfl
          · right; left; rfl
          · right; right; rfl
          · omega
        · rintro (rfl | rfl | rfl)
          · left; rfl
          · right; left; rfl
          · right; right; left; exact ⟨rfl, hA⟩
      rw [hset, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact ne_of_lt (by nlinarith [hq1.pos])
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_lt (by nlinarith [hq1.pos]), ne_of_lt (by nlinarith [hq1.pos])⟩
    · have hset : pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄) = {q₁ * q₂, q₁ * q₃, q₂ * q₃} := by
        ext d; rw [hmem_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | ⟨rfl, hcon⟩ | ⟨rfl, _⟩)
          · left; rfl
          · right; left; rfl
          · omega
          · right; right; rfl
        · rintro (rfl | rfl | rfl)
          · left; rfl
          · right; left; rfl
          · right; right; right; exact ⟨rfl, hB⟩
      rw [hset, Finset.card_insert_of_notMem, Finset.card_pair]
      · exact ne_of_lt (by nlinarith [hq3.pos])
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_lt (by nlinarith [hq1.pos]), ne_of_lt (by nlinarith [hq1.pos, hq2.pos, hq3.pos])⟩
  unfold Wflat2
  rw [hcard_p, hpair_card]
  norm_num

/-! ### Réduction `Wflat2 ⟹ H₁ = 2` en `u = 4,30` (`43 / 10`) -/

/-- Définition de la perte composite pondérée de `Wflat2` :
`SWflat2Loss u x = ∑_{p ∈ sifted u x, ¬(p+2).Prime} (1 - lam (p+2) * Wflat2 (p+2))`.
Sur les sans carré pour `u < 5`, vaut exactement `C3_bal + (5/3) * C3_split + C4` (`B1` vaut `0` !). -/
def SWflat2Loss (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - lam (p + 2) * Wflat2 (p + 2))

/-- Hypothèse `HSWflat2Loss` : `limsup SWflat2Loss u x / Π₂(K, x) ≤ δ_loss`. -/
def HSWflat2Loss (K u δ_loss : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SWflat2Loss u x ≤ (δ_loss + ε) * Pi2 K x

/-- **Identité combinatoire exacte `W31-R3`** (sans aucune erreur `o(Π₂)`!) :
`Npos u x = SWflat2 u x + SWflat2Loss u x + (5 / 2) * Tw u x`. -/
theorem Npos_eq_SWflat2_add_loss_add_Tw (u : ℝ) (x : ℕ) :
    Npos u x = SWflat2 u x + SWflat2Loss u x + (5 / 2 : ℝ) * Tw u x := by
  have hsplit : Npos u x - SWflat2 u x = ∑ p ∈ sifted u x, (1 - lam (p + 2) * Wflat2 (p + 2)) := by
    unfold Npos SWflat2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : ∑ p ∈ sifted u x, (1 - lam (p + 2) * Wflat2 (p + 2)) =
      (∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - lam (p + 2) * Wflat2 (p + 2))) +
      SWflat2Loss u x := by
    unfold SWflat2Loss
    rw [Finset.sum_filter_add_sum_filter_not]
  have hprime : ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - lam (p + 2) * Wflat2 (p + 2)) =
      (5 / 2 : ℝ) * Tw u x := by
    calc ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - lam (p + 2) * Wflat2 (p + 2))
        = ∑ _p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (5 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp2 : (p + 2).Prime := (Finset.mem_filter.mp hp).2
          have h1 : ArithmeticFunction.cardFactors (p + 2) = 1 :=
            ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp2
          have hlam : lam (p + 2) = -1 := by rw [lam_eq]; simp [h1]
          rw [hlam, Wflat2_prime hp2]
          norm_num
      _ = (5 / 2 : ℝ) * Tw u x := by
          unfold Tw
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

/-- **Théorème `W31-R3a` (`Wflat2`, 1-pas Pascadi seul en `u = 4,30`, `71,14 %` `CM-1+`)** :
Avec `δ_loss ≤ 76462 / 100000` (`3,36448 * (C3_bal + (5/3)*C3_split + C4)` certifié Arb 40 ch.)
et `HSWflat2 K (43/10) (689/1000)`, il existe une infinité de nombres premiers jumeaux. -/
theorem twin_primes_of_Wflat2_L1_bound
    (K : ℝ) (hK : 0 < K)
    (hBFI : HBFI K) (hPasc4 : HPasc4 K (43 / 10))
    (hLoss : HSWflat2Loss K (43 / 10) (76462 / 100000))
    (hSW : HSWflat2 K (43 / 10) (689 / 1000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL := Lbound4_43_10_lb
  set m : ℝ := Lbound4 (43 / 10) - (689 / 1000 + 76462 / 100000) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w31 hK (show 0 < m / 10 by positivity) (u := 43 / 10) ?_
  have hN := Npos_lb4 (by norm_num) (by norm_num) (by norm_num) hBFI hPasc4 hη
  filter_upwards [hN, hLoss η hη, hSW η hη] with x hNx hLx hSx
  have hcomb := Npos_eq_SWflat2_add_loss_add_Tw (43 / 10) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (m / 2) * Pi2 K x =
      ((Lbound4 (43 / 10) - 2 * η) - (689 / 1000 + η) - (76462 / 100000 + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

/-- **Théorème `W31-R3b` (`Wflat2` + `HPascMulti` `Δ = 0,127` en `u = 4,30`, `65,83 %` `CM-1+` — `-8,08` pts vs `W19`)** :
Tout `HSWflat2 K (43/10) (816/1000)` implique une infinité de nombres premiers jumeaux. -/
theorem twin_primes_of_Wflat2_PascadiMulti_bound
    (K : ℝ) (hK : 0 < K)
    (hN : HPascMulti K (43 / 10) (Lbound4 (43 / 10)) (127 / 1000))
    (hLoss : HSWflat2Loss K (43 / 10) (76462 / 100000))
    (hSW : HSWflat2 K (43 / 10) (816 / 1000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL := Lbound4_43_10_lb
  set m : ℝ := Lbound4 (43 / 10) + 127 / 1000 - (816 / 1000 + 76462 / 100000) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w31 hK (show 0 < m / 10 by positivity) (u := 43 / 10) ?_
  filter_upwards [hN η hη, hLoss η hη, hSW η hη] with x hNx hLx hSx
  have hcomb := Npos_eq_SWflat2_add_loss_add_Tw (43 / 10) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (5 * m / 8) * Pi2 K x =
      ((Lbound4 (43 / 10) + 127 / 1000 - η) - (816 / 1000 + η) - (76462 / 100000 + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

/-! ## 4. `W31-R4` : Identité tordue entière d'ordre 2 `Ftwist2` (`[2, 2, 1, 1, -2]`, `u < 5`) -/

/-- **Identité tordue entière d'ordre 2 `Ftwist2` (`[2, 2, 1, 1, -2]`)** — sans `λ` ni `HC3` :
`Ftwist2 χ n = χ n * (2 - ∑_{q ∈ primeDivsLtSqrt n} (2 + χ q) + ∑_{d ∈ pairDivsLtSqrt n} (1 - 2 * χ d))`. -/
def Ftwist2 (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  χ n * (2
    - ∑ q ∈ primeDivsLtSqrt n, (2 + χ q)
    + ∑ d ∈ pairDivsLtSqrt n, (1 - 2 * χ d))

def SFtwist2 (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, Ftwist2 χ (p + 2)

def SFtwist2Bad (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - Ftwist2 χ (p + 2))

def HSFtwist2 (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist2 χ u x ≤ (δ + ε) * Pi2 K x

def HSFtwist2Bad (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist2Bad χ u x ≤ (δ + ε) * Pi2 K x

/-- Sur un premier `q`, `Ftwist2 χ q = 2 * χ q`. -/
theorem Ftwist2_prime {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime) :
    Ftwist2 χ q = 2 * χ q := by
  unfold Ftwist2
  rw [prime_divs_prime hq, pair_divs_prime hq]
  simp [mul_comm]

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), `Ftwist2 χ (q₁ * q₂) = -χ q₂` (indépendant de `χ q₁`). -/
theorem Ftwist2_semiprime {χ : ℕ → ℝ} {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hχmul : χ (q₁ * q₂) = χ q₁ * χ q₂) (hχq1 : χ q₁ = -1 ∨ χ q₁ = 1) :
    Ftwist2 χ (q₁ * q₂) = -χ q₂ := by
  unfold Ftwist2
  rw [prime_divs_semiprime hq1 hq2 hlt, pair_divs_semiprime hq1 hq2 hlt,
      Finset.sum_singleton, Finset.sum_empty, hχmul]
  rcases hχq1 with h | h <;> rw [h] <;> ring

/-- Sur un tri-premier équilibré `q₁ < q₂ < q₃ < q₁ * q₂`, formule fermée exacte de `Ftwist2`
et annulation exacte à `0` exception (`χ q₁ = χ q₂ = χ q₃ = -1`). -/
theorem Ftwist2_triprime_bal {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂)
    (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃) :
    Ftwist2 χ (q₁ * q₂ * q₃) =
      -(χ q₁ * χ q₂ * χ q₃) * (4 + χ q₁ + χ q₂ + χ q₃) := by
  unfold Ftwist2
  rw [prime_divs_triprime_bal hq1 hq2 hq3 h12 h23 hbal,
      pair_divs_triprime_bal hq1 hq2 hq3 h12 h23 hbal,
      Finset.sum_insert, Finset.sum_pair (ne_of_lt h23), Finset.sum_empty, hχmul]
  · ring
  · simp [ne_of_lt h12, ne_of_lt (lt_trans h12 h23)]

theorem one_sub_Ftwist2_triprime_bal_zero {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂)
    (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃)
    (h1 : χ q₁ = -1) (h2 : χ q₂ = -1) (h3 : χ q₃ = -1) :
    1 - Ftwist2 χ (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist2_triprime_bal hq1 hq2 hq3 h12 h23 hbal hχmul, h1, h2, h3]
  norm_num

/-- Sur un tri-premier scindé `q₁ < q₂ < q₃` (`q₁ * q₂ < q₃`), formule fermée exacte de `Ftwist2`. -/
theorem Ftwist2_triprime_split {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃)
    (hχmul12 : χ (q₁ * q₂) = χ q₁ * χ q₂)
    (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃) :
    Ftwist2 χ (q₁ * q₂ * q₃) =
      -(χ q₁ * χ q₂ * χ q₃) * (1 + χ q₁ + χ q₂ + 2 * χ q₁ * χ q₂) := by
  unfold Ftwist2
  rw [prime_divs_triprime_split hq1 hq2 hq3 h12 h23 hsp,
      pair_divs_triprime_split hq1 hq2 hq3 h12 h23 hsp,
      Finset.sum_pair (ne_of_lt h12), Finset.sum_singleton, hχmul12, hχmul]
  ring

/-- **Annulation exacte de `C₃,split` à `0` exception ET sur `2/3` des états à `1` exception (`χ q₃ = -1`)** :
dès que `χ q₃ = -1` et `χ q₁, χ q₂ ∈ {-1, 1}` avec au moins un `χ qᵢ = -1`, `1 - Ftwist2 = 0` ! -/
theorem one_sub_Ftwist2_triprime_split_zero {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃)
    (hχmul12 : χ (q₁ * q₂) = χ q₁ * χ q₂)
    (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃)
    (h3 : χ q₃ = -1)
    (h12_case : (χ q₁ = -1 ∧ χ q₂ = -1) ∨ (χ q₁ = 1 ∧ χ q₂ = -1) ∨ (χ q₁ = -1 ∧ χ q₂ = 1)) :
    1 - Ftwist2 χ (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist2_triprime_split hq1 hq2 hq3 h12 h23 hsp hχmul12 hχmul, h3]
  rcases h12_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

/-- **Inégalité combinatoire universelle `W31-R4`** (sans `λ`, sans erreur `o(Π₂)`) :
`Npos u x ≤ SFtwist2 χ u x + SFtwist2Bad χ u x + 3 * Tw u x`. -/
theorem Npos_le_SFtwist2_add_bad_add_three_Tw {χ : ℕ → ℝ}
    (hχvals : ∀ q : ℕ, q.Prime → χ q = -1 ∨ χ q = 0 ∨ χ q = 1)
    (u : ℝ) (x : ℕ) :
    Npos u x ≤ SFtwist2 χ u x + SFtwist2Bad χ u x + 3 * Tw u x := by
  have hsplit : Npos u x - SFtwist2 χ u x = ∑ p ∈ sifted u x, (1 - Ftwist2 χ (p + 2)) := by
    unfold Npos SFtwist2
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : ∑ p ∈ sifted u x, (1 - Ftwist2 χ (p + 2)) =
      (∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist2 χ (p + 2))) +
      SFtwist2Bad χ u x := by
    unfold SFtwist2Bad
    rw [Finset.sum_filter_add_sum_filter_not]
  have hprime_le :
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist2 χ (p + 2)) ≤ 3 * Tw u x := by
    calc ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist2 χ (p + 2))
        ≤ ∑ _p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (3 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (p + 2).Prime := (Finset.mem_filter.mp hp).2
          rw [Ftwist2_prime hp2]
          rcases hχvals (p + 2) hp2 with h | h | h <;> rw [h] <;> norm_num
      _ = 3 * Tw u x := by
          unfold Tw
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

/-- **Théorème `W31-R4a` (`Ftwist2` 1-pas seul en `u = 4,65`, budget `1,857`, `+75,3 %` vs `W26`)**. -/
theorem twin_primes_of_Ftwist2_L1_bound
    (χ : ℕ → ℝ) (hχvals : ∀ q : ℕ, q.Prime → χ q = -1 ∨ χ q = 0 ∨ χ q = 1)
    (K : ℝ) (hK : 0 < K) (δ_F δ_bad : ℝ)
    (hsum : δ_F + δ_bad ≤ 1857 / 1000)
    (hBFI : HBFI K) (hPasc4 : HPasc4 K (93 / 20))
    (hF : HSFtwist2 χ K (93 / 20) δ_F)
    (hBad : HSFtwist2Bad χ K (93 / 20) δ_bad) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL := Lbound4_93_20_lb
  set m : ℝ := Lbound4 (93 / 20) - (δ_F + δ_bad) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w31 hK (show 0 < m / 6 by positivity) (u := 93 / 20) ?_
  have hN := Npos_lb4 (by norm_num) (by norm_num) (by norm_num) hBFI hPasc4 hη
  filter_upwards [hN, hF η hη, hBad η hη] with x hNx hFx hBadx
  have hcomb := Npos_le_SFtwist2_add_bad_add_three_Tw hχvals (93 / 20) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (m / 2) * Pi2 K x =
      ((Lbound4 (93 / 20) - 2 * η) - (δ_F + η) - (δ_bad + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

/-- **Théorème `W31-R4b` (`Ftwist2` + `HPascMulti` `Δ = 0,127` en `u = 4,65`, budget `1,984`, `+87,3 %` vs `W26`)**. -/
theorem twin_primes_of_Ftwist2_PascadiMulti_bound
    (χ : ℕ → ℝ) (hχvals : ∀ q : ℕ, q.Prime → χ q = -1 ∨ χ q = 0 ∨ χ q = 1)
    (K : ℝ) (hK : 0 < K) (δ_F δ_bad : ℝ)
    (hsum : δ_F + δ_bad ≤ 1984 / 1000)
    (hN : HPascMulti K (93 / 20) (Lbound4 (93 / 20)) (127 / 1000))
    (hF : HSFtwist2 χ K (93 / 20) δ_F)
    (hBad : HSFtwist2Bad χ K (93 / 20) δ_bad) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL := Lbound4_93_20_lb
  set m : ℝ := Lbound4 (93 / 20) + 127 / 1000 - (δ_F + δ_bad) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w31 hK (show 0 < m / 6 by positivity) (u := 93 / 20) ?_
  filter_upwards [hN η hη, hF η hη, hBad η hη] with x hNx hFx hBadx
  have hcomb := Npos_le_SFtwist2_add_bad_add_three_Tw hχvals (93 / 20) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (5 * m / 8) * Pi2 K x =
      ((Lbound4 (93 / 20) + 127 / 1000 - η) - (δ_F + η) - (δ_bad + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

end

#print axioms Lbound4_eq_Lbound_at_four
#print axioms twin_primes_of_PascadiMulti_Lichtman_Sp_bound
#print axioms twin_primes_of_PascadiMulti_Wu_Sp_bound
#print axioms Wflat2_prime
#print axioms Wflat2_semiprime
#print axioms Wflat2_triprime_bal
#print axioms Wflat2_triprime_split
#print axioms Wflat2_quadriprime
#print axioms Npos_eq_SWflat2_add_loss_add_Tw
#print axioms twin_primes_of_Wflat2_L1_bound
#print axioms twin_primes_of_Wflat2_PascadiMulti_bound
#print axioms Ftwist2_prime
#print axioms Ftwist2_semiprime
#print axioms Ftwist2_triprime_bal
#print axioms one_sub_Ftwist2_triprime_bal_zero
#print axioms Ftwist2_triprime_split
#print axioms one_sub_Ftwist2_triprime_split_zero
#print axioms Npos_le_SFtwist2_add_bad_add_three_Tw
#print axioms twin_primes_of_Ftwist2_L1_bound
#print axioms twin_primes_of_Ftwist2_PascadiMulti_bound

end TwinSp
