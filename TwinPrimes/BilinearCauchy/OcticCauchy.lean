import TwinPrimes.TwistedWeights.SexticEisenstein
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Vague W40 : Réduction bilinéaire partielle `u* = 4,50` (`t_cut = 0,397 < 0,40`), Identité octique entière `Ftwist8Octic` en `ℤ[ζ₈]`, Noyau annulateur de Cauchy `(1 - s)^m`, Invariance de dilution `L02-04` & Plafond `B ≤ 2`

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`).
Tous les théorèmes menant à `∀ N, ∃ p > N, p.Prime ∧ (p + 2).Prime` sont des **réductions conditionnelles**
aux hypothèses analytiques explicites (`hN`, `hLoss`, `heasy`, `hhard`, `hF`, `hBad`, `hCauchy`, `hM₀`) ;
les chiffres marqués `(numérique, non formalisé)` proviennent de quadratures numériques externes non formalisées en Lean.

1. **`W40-R1` (Réduction bilinéaire partielle renforcée en `u* = 9/2 = 4,50`)** :
   - Borne logarithmique exacte `168915 / 100000 ≤ Lbound4 (9 / 2)` et `2 * log (603 / 397) < 8365 / 10000`.
   - `twin_primes_of_partial_bilinear_Wflat2_u450` : en déplaçant `Wflat2` de `u = 4,30` (`W33-R2`) à `u* = 4,50`
     sous `hN` (`Δ = 127/1000`), `hLoss` (`δ_loss ≤ 97950/100000`), `heasy` et `hhard`, la coupure du cœur dur
     descend strictement sous `2/5 = 0,40` jusqu'à **`t_cut = 397/1000 = 0,397`** (`2 * log(603/397)` abandonné
     au pire adversaire `CM-1+`), avec une marge au-dessus de `2 * log(3/2)` multipliée par `3,82×` en quadrature
     GL64 découpée au kink `t₁ = 0,25` (`4,90×` conservateur `Δ = 127/1000` ; `3,56×` MC `L09` ; numérique, non formalisé).

2. **`W40-R2` (Identité cyclotomique octique entière `Ftwist8Octic` en `ℤ[ζ₈]`, zéro `√2`, `2 * Tw`)** :
   - En coordonnées entières `χ(n) = a₀ + a₁ ζ₈ + a₂ ζ₈² + a₃ ζ₈³` (`ζ₈⁴ = -1`, `8` racines + `0`),
     `Ftwist8Octic a₀ a₁ a₂ a₃ n = (-a₀ n + a₂ n + a₃ n) * ∑_{d²<n} μ(d) - ∑_{1<d ∧ d²<n} μ(d) * (a₁ + a₂ + a₃)(n/d)` :
     - **`1 - Ftwist8Octic ≤ 2`** sur tout premier (`2 * Tw`) ;
     - **`1 - Ftwist8Octic = 0`** sur **`3/8`** (`24/64`) des semi-premiers `C₂` (`χ(q₂) ∈ {ζ₈, ζ₈², ζ₈³}`) ;
     - **`1 - Ftwist8Octic = 0`** sur **`100 %`** des `22/22` états à `0` et `1` exception sur `C₃,bal` (zéro erreur `O(δ)`) ;
     - **`1 - Ftwist8Octic = 0`** à `0` exception sur `C₃,split` (`Ftwist8Octic_triprime_split`) ;
     - Seuil symétrique pur 2-symboles en `u = 4,99` : **`31,115 %`** (numérique, non formalisé, distinct
       de la forme harmonique complète d'ordre 2 à `33,731 %`, également numérique et non formalisée) ;
     - Inégalité universelle `Npos ≤ SFtwist8Octic + SFtwist8OcticBad + 2 * Tw` et réduction conditionnelle `H₁ = 2`
       à `u = 4,65` sous `hN, hF, hBad` (`budget 1,984`, marge `m ≥ 10⁻⁵`, sans `λ` ni `HC3` ; note analytique
       externe à Lean : un caractère complexe d'ordre `m ≥ 3` n'admet pas de zéro de Siegel réel).

3. **`W40-R3` (Identité exacte de Cauchy pondérée par `(1 - s)^m` & réduction conditionnelle `H₁ = 2`)** :
   - Pour tout polynôme abstrait `P(s) = ∑_{k ≤ d} a_k s^k`, tout entier `m` et tout `K > d + m`,
     `(1 / K) * ∑_{j < K} (1 - ω_K^j)^m * P(ω_K^j) = a_0` exactement (où `ω_K = exp(2πi/K)`), annulant le pôle
     prétentieux `s = 1` à l'ordre `m` tout en extrayant exactement le terme constant `a_0`.
   - `twin_primes_of_unimodular_cauchy_annihilation` : combiné à `W31-R2`, dès que `a x 0` vérifie `hconst`
     (`(a x 0).re = Sp (193/50) x - M₀ x`), un contrôle `hM₀` + `hCauchy` (modélisant `F_Z - M_Z` hors Lean)
     avec `δ_M + δ_E ≤ 224/1000` implique conditionnellement `H₁ = 2`.

4. **`W40-R4` (Lemme algébrique de dilution par Buchstab signé)** :
   - Identité algébrique définitionnelle : sous `S_z = S_Z + S_mid` et `S_CM_z = N_Z + S_mid`, le rapport
     `((S_CM_z - S_z) / N_z) / (E / N_z)` vaut `(N_Z - S_Z) / E`, indépendant de `z` et `N_z`.

5. **`W40-R5` (`W40-L09-04` — Borne élémentaire `B(W) ≤ 2` sur l'hypercube booléen `(Fin k → Bool)`)** :
   - Pour tout `k ≥ 1` et toute fonction `W : (Fin k → Bool) → ℝ` positive non nulle (convention d'interprétation
     externe `true ↦ λ = -1`, `false ↦ λ = +1`), le rapport de l'espérance conditionnelle à `σ 0 = true` sur
     l'espérance inconditionnelle est borné par `2`.

@domain BilinearCauchy
@role octic-twist-and-cauchy-annihilation
@status conditional
@requires SexticEisenstein
@provides log_7_6_lb, Lbound4_9_2_lb, two_mul_log_603_397_lt, twin_primes_of_Wflat2_PascadiMulti_u450, twin_primes_of_partial_bilinear_Wflat2_u450, IsOcticVal, z8mul0, z8mul1
@combines-with CauchyHardCore, SexticEisenstein
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## 1. `W40-R1` : Réduction bilinéaire partielle renforcée en `u* = 9/2 = 4,50` (`t_cut = 0,397 < 0,40`) -/

lemma log_7_6_lb : (1541506 / 10000000 : ℝ) ≤ Real.log (7 / 6) := by
  have h := log_ratio_lb (1 / 13) (by norm_num) (by norm_num) 4
  have e : ((1 + 1 / 13 : ℝ) / (1 - 1 / 13)) = 7 / 6 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

/-- Borne inférieure certifiée `168915 / 100000 ≤ Lbound4 (9 / 2)` (vrai `≈ 1,689157`). -/
lemma Lbound4_9_2_lb : (168915 / 100000 : ℝ) ≤ Lbound4 (9 / 2) := by
  rw [Lbound4_eq_simplified]
  have hmul : Real.log (9 / 2 - 1 : ℝ) = Real.log 3 + Real.log (7 / 6) := by
    have : (9 / 2 - 1 : ℝ) = 3 * (7 / 6) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  rw [hmul]
  have h2 := log2_ub
  have h3 := log3_lb
  have h76 := log_7_6_lb
  linarith

/-- Borne supérieure certifiée `2 * log (603 / 397) < 8365 / 10000` (`t_cut = 0,397 < 0,40`, vrai `≈ 0,835962`). -/
lemma two_mul_log_603_397_lt : 2 * Real.log (603 / 397 : ℝ) < 8365 / 10000 := by
  have hexp : (603 / 397 : ℝ) < Real.exp (41825 / 100000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (41825 / 100000 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog : Real.log (603 / 397 : ℝ) < 41825 / 100000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  linarith

private lemma twin_primes_of_Tw_lb_w40 {K u c : ℝ} (hK : 0 < K) (hc : 0 < c)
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

/-- **Théorème `W40-R1a` (`Wflat2` en `u* = 9/2 = 4,50` avec `HPascMulti` `Δ = 127/1000`)** :
avec `δ_loss ≤ 97950/100000` (`3,36448 * (C3_bal + (5/3)*C3_split + C4_bal) ≈ 0,979455`) et
`HSWflat2 K (9/2) (8365/10000)`, il existe une infinité de nombres premiers jumeaux. -/
theorem twin_primes_of_Wflat2_PascadiMulti_u450
    (K : ℝ) (hK : 0 < K)
    (hN : HPascMulti K (9 / 2) (Lbound4 (9 / 2)) (127 / 1000))
    (hLoss : HSWflat2Loss K (9 / 2) (97950 / 100000))
    (hSW : HSWflat2 K (9 / 2) (8365 / 10000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL := Lbound4_9_2_lb
  set m : ℝ := Lbound4 (9 / 2) + 127 / 1000 - (8365 / 10000 + 97950 / 100000) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w40 hK (show 0 < m / 10 by positivity) (u := 9 / 2) ?_
  filter_upwards [hN η hη, hLoss η hη, hSW η hη] with x hNx hLx hSx
  have hcomb := Npos_eq_SWflat2_add_loss_add_Tw (9 / 2) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (5 * m / 8) * Pi2 K x =
      ((Lbound4 (9 / 2) + 127 / 1000 - η) - (8365 / 10000 + η) - (97950 / 100000 + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

/-- **Théorème `W40-R1b` (`W40-L09-05` — Réduction bilinéaire partielle en `u* = 4,50`, coupure `t_cut = 0,397 < 0,40`)** :
conditionnellement aux hypothèses `hsplit`, `heasy` (`limsup SW_easy / Π₂ ≤ 0`), `hhard`
(`limsup SW_hard / Π₂ ≤ 2 * log (603 / 397)`), `hN` et `hLoss` (marge Lean `m ≥ 1,5e-4 > 0`),
il existe une infinité de nombres premiers jumeaux (`3,82×` la marge GL64 exacte de `W33-R2` à `t_cut = 2/5`,
`4,90×` avec la borne conservatrice `Δ = 127/1000`, numérique non formalisé). -/
theorem twin_primes_of_partial_bilinear_Wflat2_u450
    (K : ℝ) (hK : 0 < K) (SW_easy SW_hard : ℕ → ℝ)
    (hsplit : ∀ x : ℕ, SWflat2 (9 / 2) x = SW_easy x + SW_hard x)
    (heasy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_easy x ≤ ε * Pi2 K x)
    (hhard : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_hard x ≤ (2 * Real.log (603 / 397 : ℝ) + ε) * Pi2 K x)
    (hN : HPascMulti K (9 / 2) (Lbound4 (9 / 2)) (127 / 1000))
    (hLoss : HSWflat2Loss K (9 / 2) (97950 / 100000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hlt := two_mul_log_603_397_lt
  have hSW : HSWflat2 K (9 / 2) (8365 / 10000) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [heasy (ε / 2) hε2, hhard (ε / 2) hε2] with x he hh
    have hP := Pi2_nonneg hK.le x
    rw [hsplit x]
    nlinarith
  exact twin_primes_of_Wflat2_PascadiMulti_u450 K hK hN hLoss hSW

/-! ## 2. `W40-R2` : Identité cyclotomique octique entière `Ftwist8Octic` en `ℤ[ζ₈]` (`ζ₈⁴ = -1`, `2 * Tw`) -/

/-- Prédicat : `(a₀, a₁, a₂, a₃)` représente une racine 8e de l'unité dans `ℤ[ζ₈]` (`ζ₈⁴ = -1`) ou `0`. -/
def IsOcticVal (a₀ a₁ a₂ a₃ : ℝ) : Prop :=
  (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∨
  (a₀ = 1 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∨
  (a₀ = 0 ∧ a₁ = 1 ∧ a₂ = 0 ∧ a₃ = 0) ∨
  (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 1 ∧ a₃ = 0) ∨
  (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 1) ∨
  (a₀ = -1 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0) ∨
  (a₀ = 0 ∧ a₁ = -1 ∧ a₂ = 0 ∧ a₃ = 0) ∨
  (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = -1 ∧ a₃ = 0) ∨
  (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ a₃ = -1)

/-- Multiplication exacte dans `ℤ[ζ₈]` (`ζ₈⁴ = -1`), sans `√2`. -/
def z8mul0 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) : ℝ := a₀ * b₀ - a₁ * b₃ - a₂ * b₂ - a₃ * b₁
def z8mul1 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) : ℝ := a₀ * b₁ + a₁ * b₀ - a₂ * b₃ - a₃ * b₂
def z8mul2 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) : ℝ := a₀ * b₂ + a₁ * b₁ + a₂ * b₀ - a₃ * b₃
def z8mul3 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) : ℝ := a₀ * b₃ + a₁ * b₂ + a₂ * b₁ + a₃ * b₀

/-- **Identité octique entière à 2 formes linéaires en `ℤ[ζ₈]`** :
`Ftwist8Octic a₀ a₁ a₂ a₃ n = (-a₀ n + a₂ n + a₃ n) * ∑_{d²<n} μ(d) - ∑_{1<d ∧ d²<n} μ(d) * (a₁(n/d) + a₂(n/d) + a₃(n/d))`. -/
def Ftwist8Octic (a₀ a₁ a₂ a₃ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-a₀ n + a₂ n + a₃ n) *
    (∑ d ∈ n.divisors.filter (fun d => d * d < n), (ArithmeticFunction.moebius d : ℝ)) -
  ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d * d < n),
    (ArithmeticFunction.moebius d : ℝ) * (a₁ (n / d) + a₂ (n / d) + a₃ (n / d))

def SFtwist8Octic (a₀ a₁ a₂ a₃ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, Ftwist8Octic a₀ a₁ a₂ a₃ (p + 2)

def SFtwist8OcticBad (a₀ a₁ a₂ a₃ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - Ftwist8Octic a₀ a₁ a₂ a₃ (p + 2))

def HSFtwist8Octic (a₀ a₁ a₂ a₃ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist8Octic a₀ a₁ a₂ a₃ u x ≤ (δ + ε) * Pi2 K x

def HSFtwist8OcticBad (a₀ a₁ a₂ a₃ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist8OcticBad a₀ a₁ a₂ a₃ u x ≤ (δ + ε) * Pi2 K x

/-- Sur un premier `q`, `Ftwist8Octic = -a₀ q + a₂ q + a₃ q`. -/
theorem Ftwist8Octic_prime {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q : ℕ} (hq : q.Prime) :
    Ftwist8Octic a₀ a₁ a₂ a₃ q = -a₀ q + a₂ q + a₃ q := by
  unfold Ftwist8Octic
  have hfilt1 : q.divisors.filter (fun d => d * d < q) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · rfl
      · have := hq.two_le; nlinarith
    · rintro rfl
      exact ⟨⟨one_dvd q, hq.ne_zero⟩, by have := hq.two_le; nlinarith⟩
  have hfilt2 : q.divisors.filter (fun d => 1 < d ∧ d * d < q) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hdvd, _⟩, h1, hsq⟩
    rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · have := hq.two_le; nlinarith
  rw [hfilt1, hfilt2, Finset.sum_singleton, Finset.sum_empty, ArithmeticFunction.moebius_apply_one]
  ring

/-- Sur un premier `q` à valeur dans `ℤ[ζ₈]`, **`1 - Ftwist8Octic ≤ 2`** (`2 * Tw`). -/
theorem one_sub_Ftwist8Octic_prime_le_two {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hval : IsOcticVal (a₀ q) (a₁ q) (a₂ q) (a₃ q)) :
    1 - Ftwist8Octic a₀ a₁ a₂ a₃ q ≤ 2 := by
  rw [Ftwist8Octic_prime hq]
  rcases hval with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    rw [h0, h2, h3] <;> norm_num

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), `Ftwist8Octic = a₁ q₂ + a₂ q₂ + a₃ q₂` (indépendant de `χ(q₁)`). -/
theorem Ftwist8Octic_semiprime {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    Ftwist8Octic a₀ a₁ a₂ a₃ (q₁ * q₂) = a₁ q₂ + a₂ q₂ + a₃ q₂ := by
  unfold Ftwist8Octic
  have h1ne : (1 : ℕ) ≠ q₁ := hq1.ne_one.symm
  have hfilt1 : (q₁ * q₂).divisors.filter (fun d => d * d < q₁ * q₂) = {1, q₁} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨u, v, hu, hv, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd u hu with hu1 | hu2 <;> subst u <;>
      rcases hq2.eq_one_or_self_of_dvd v hv with hv1 | hv2 <;> subst v
      · left; norm_num
      · simp only [one_mul] at hsq; exfalso; nlinarith [hq1.two_le, hq2.two_le]
      · right; norm_num
      · exfalso; nlinarith [hq1.two_le, hq2.two_le]
    · rintro (hd | hd) <;> subst d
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
    · intro hd; subst d
      exact ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, hq1.one_lt, by nlinarith [hq1.pos]⟩
  have hdiv : q₁ * q₂ / q₁ = q₂ := Nat.mul_div_cancel_left q₂ hq1.pos
  rw [hfilt1, hfilt2, Finset.sum_pair h1ne, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq1, hdiv]
  ring

/-- Sur `C₂`, `1 - Ftwist8Octic = 0` dès que `χ(q₂) ∈ {ζ₈, ζ₈², ζ₈³}` (**`3/8`** des états, vs `1/3` sextique). -/
theorem one_sub_Ftwist8Octic_semiprime_eq_zero {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (h123 : a₁ q₂ + a₂ q₂ + a₃ q₂ = 1) :
    1 - Ftwist8Octic a₀ a₁ a₂ a₃ (q₁ * q₂) = 0 := by
  rw [Ftwist8Octic_semiprime hq1 hq2 hlt, h123]; norm_num

/-- Sur un tri-premier équilibré `q₁ < q₂ < q₃ < q₁ q₂`, formule exacte de `Ftwist8Octic`. -/
theorem Ftwist8Octic_triprime_bal {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂) :
    Ftwist8Octic a₀ a₁ a₂ a₃ (q₁ * q₂ * q₃) =
      2 * (a₀ (q₁ * q₂ * q₃) - a₂ (q₁ * q₂ * q₃) - a₃ (q₁ * q₂ * q₃)) +
      (a₁ (q₂ * q₃) + a₂ (q₂ * q₃) + a₃ (q₂ * q₃)) +
      (a₁ (q₁ * q₃) + a₂ (q₁ * q₃) + a₃ (q₁ * q₃)) +
      (a₁ (q₁ * q₂) + a₂ (q₁ * q₂) + a₃ (q₁ * q₂)) := by
  unfold Ftwist8Octic
  have hne0 : q₁ * q₂ * q₃ ≠ 0 := mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  have hfilt2 : (q₁ * q₂ * q₃).divisors.filter (fun d => 1 < d ∧ d * d < q₁ * q₂ * q₃) = {q₁, q₂, q₃} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, h1, hsq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨uv, w, huv, hw, rfl⟩
      rcases Nat.dvd_mul.mp huv with ⟨u, v, hu, hv, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd u hu with hu1 | hu2 <;> subst u <;>
      rcases hq2.eq_one_or_self_of_dvd v hv with hv1 | hv2 <;> subst v <;>
      rcases hq3.eq_one_or_self_of_dvd w hw with hw1 | hw2 <;> subst w
      · omega
      · right; right; norm_num
      · right; left; norm_num
      · exfalso; simp only [one_mul] at hsq
        have : q₁ < q₂ * q₃ := by nlinarith [hq2.two_le, hq3.two_le]
        nlinarith [mul_pos hq2.pos hq3.pos]
      · left; norm_num
      · exfalso; simp only [mul_one] at hsq
        have : q₂ < q₁ * q₃ := by nlinarith [hq1.two_le, hq3.two_le]
        nlinarith [mul_pos hq1.pos hq3.pos]
      · exfalso; simp only [mul_one] at hsq
        nlinarith [mul_pos hq1.pos hq2.pos]
      · exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩, hq1.one_lt,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq2.one_lt,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_left _ _, hne0⟩, hq3.one_lt, by nlinarith [hq3.pos]⟩
  have hfilt1 : (q₁ * q₂ * q₃).divisors.filter (fun d => d * d < q₁ * q₂ * q₃) = {1, q₁, q₂, q₃} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, hsq⟩
      by_cases h1 : d = 1
      · left; exact h1
      · right
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne0)
        have hgt1 : 1 < d := by omega
        have hmem : d ∈ ({q₁, q₂, q₃} : Finset ℕ) := by
          rw [← hfilt2]; exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hne⟩, hgt1, hsq⟩
        simpa using hmem
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨one_dvd _, hne0⟩, by nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_left _ _, hne0⟩, by nlinarith [hq3.pos]⟩
  have hdiv1 : q₁ * q₂ * q₃ / q₁ = q₂ * q₃ := by
    have : q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq1.pos]
  have hdiv2 : q₁ * q₂ * q₃ / q₂ = q₁ * q₃ := by
    have : q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq2.pos]
  have hdiv3 : q₁ * q₂ * q₃ / q₃ = q₁ * q₂ := Nat.mul_div_cancel _ hq3.pos
  rw [hfilt1, hfilt2]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair (ne_of_lt h23)]
  · rw [Finset.sum_insert, Finset.sum_pair (ne_of_lt h23)]
    · rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq1,
          ArithmeticFunction.moebius_apply_prime hq2, ArithmeticFunction.moebius_apply_prime hq3,
          hdiv1, hdiv2, hdiv3]
      push_cast
      ring
    · simp [ne_of_lt h12, ne_of_lt (lt_trans h12 h23)]
  · simp [ne_of_lt h12, ne_of_lt (lt_trans h12 h23)]
  · simp [hq1.ne_one.symm, hq2.ne_one.symm, hq3.ne_one.symm]

/-- **Annulation exacte de `100 %` des `22/22` états à `0` et `1` exception sur `C₃,bal`** (zéro erreur `O(δ)`) :
dès qu'au moins 2 facteurs valent `ζ₈ = (0, 1, 0, 0)` et le 3e est une racine 8e non nulle,
**`1 - Ftwist8Octic = 0`** ! -/
theorem one_sub_Ftwist8Octic_triprime_bal_zero_0_1_exc
    {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂)
    (h12_0 : a₀ (q₁ * q₂) = z8mul0 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂))
    (h12_1 : a₁ (q₁ * q₂) = z8mul1 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂))
    (h12_2 : a₂ (q₁ * q₂) = z8mul2 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂))
    (h12_3 : a₃ (q₁ * q₂) = z8mul3 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂))
    (h13_1 : a₁ (q₁ * q₃) = z8mul1 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h13_2 : a₂ (q₁ * q₃) = z8mul2 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h13_3 : a₃ (q₁ * q₃) = z8mul3 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h23_1 : a₁ (q₂ * q₃) = z8mul1 (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h23_2 : a₂ (q₂ * q₃) = z8mul2 (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h23_3 : a₃ (q₂ * q₃) = z8mul3 (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h123_0 : a₀ (q₁ * q₂ * q₃) = z8mul0 (a₀ (q₁ * q₂)) (a₁ (q₁ * q₂)) (a₂ (q₁ * q₂)) (a₃ (q₁ * q₂)) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h123_2 : a₂ (q₁ * q₂ * q₃) = z8mul2 (a₀ (q₁ * q₂)) (a₁ (q₁ * q₂)) (a₂ (q₁ * q₂)) (a₃ (q₁ * q₂)) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h123_3 : a₃ (q₁ * q₂ * q₃) = z8mul3 (a₀ (q₁ * q₂)) (a₁ (q₁ * q₂)) (a₂ (q₁ * q₂)) (a₃ (q₁ * q₂)) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (hcases :
      ((a₀ q₁ = 0 ∧ a₁ q₁ = 1 ∧ a₂ q₁ = 0 ∧ a₃ q₁ = 0) ∧ (a₀ q₂ = 0 ∧ a₁ q₂ = 1 ∧ a₂ q₂ = 0 ∧ a₃ q₂ = 0) ∧
        IsOcticVal (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃) ∧ ¬(a₀ q₃ = 0 ∧ a₁ q₃ = 0 ∧ a₂ q₃ = 0 ∧ a₃ q₃ = 0)) ∨
      ((a₀ q₁ = 0 ∧ a₁ q₁ = 1 ∧ a₂ q₁ = 0 ∧ a₃ q₁ = 0) ∧ (a₀ q₃ = 0 ∧ a₁ q₃ = 1 ∧ a₂ q₃ = 0 ∧ a₃ q₃ = 0) ∧
        IsOcticVal (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂) ∧ ¬(a₀ q₂ = 0 ∧ a₁ q₂ = 0 ∧ a₂ q₂ = 0 ∧ a₃ q₂ = 0)) ∨
      ((a₀ q₂ = 0 ∧ a₁ q₂ = 1 ∧ a₂ q₂ = 0 ∧ a₃ q₂ = 0) ∧ (a₀ q₃ = 0 ∧ a₁ q₃ = 1 ∧ a₂ q₃ = 0 ∧ a₃ q₃ = 0) ∧
        IsOcticVal (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) ∧ ¬(a₀ q₁ = 0 ∧ a₁ q₁ = 0 ∧ a₂ q₁ = 0 ∧ a₃ q₁ = 0))) :
    1 - Ftwist8Octic a₀ a₁ a₂ a₃ (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist8Octic_triprime_bal hq1 hq2 hq3 h12 h23 hbal,
      h123_0, h123_2, h123_3, h12_0, h12_1, h12_2, h12_3,
      h13_1, h13_2, h13_3, h23_1, h23_2, h23_3]
  unfold z8mul0 z8mul1 z8mul2 z8mul3
  rcases hcases with ⟨⟨h10, h11, h12', h13'⟩, ⟨h20, h21, h22, h23'⟩, hv3, hnz3⟩ |
                     ⟨⟨h10, h11, h12', h13'⟩, ⟨h30, h31, h32, h33⟩, hv2, hnz2⟩ |
                     ⟨⟨h20, h21, h22, h23'⟩, ⟨h30, h31, h32, h33⟩, hv1, hnz1⟩
  · rcases hv3 with h0 | ⟨h30, h31, h32, h33⟩ | ⟨h30, h31, h32, h33⟩ | ⟨h30, h31, h32, h33⟩ |
      ⟨h30, h31, h32, h33⟩ | ⟨h30, h31, h32, h33⟩ | ⟨h30, h31, h32, h33⟩ | ⟨h30, h31, h32, h33⟩ | ⟨h30, h31, h32, h33⟩
    · exact absurd h0 hnz3
    all_goals rw [h10, h11, h12', h13', h20, h21, h22, h23', h30, h31, h32, h33]; norm_num
  · rcases hv2 with h0 | ⟨h20, h21, h22, h23'⟩ | ⟨h20, h21, h22, h23'⟩ | ⟨h20, h21, h22, h23'⟩ |
      ⟨h20, h21, h22, h23'⟩ | ⟨h20, h21, h22, h23'⟩ | ⟨h20, h21, h22, h23'⟩ | ⟨h20, h21, h22, h23'⟩ | ⟨h20, h21, h22, h23'⟩
    · exact absurd h0 hnz2
    all_goals rw [h10, h11, h12', h13', h20, h21, h22, h23', h30, h31, h32, h33]; norm_num
  · rcases hv1 with h0 | ⟨h10, h11, h12', h13'⟩ | ⟨h10, h11, h12', h13'⟩ | ⟨h10, h11, h12', h13'⟩ |
      ⟨h10, h11, h12', h13'⟩ | ⟨h10, h11, h12', h13'⟩ | ⟨h10, h11, h12', h13'⟩ | ⟨h10, h11, h12', h13'⟩ | ⟨h10, h11, h12', h13'⟩
    · exact absurd h0 hnz1
    all_goals rw [h10, h11, h12', h13', h20, h21, h22, h23', h30, h31, h32, h33]; norm_num

/-- Sur un tri-premier scindé `q₁ < q₂ < q₃` (`q₁ * q₂ < q₃`), `∑ μ(d) = 0` et
`Ftwist8Octic = (a₁ + a₂ + a₃)(q₂ q₃) + (a₁ + a₂ + a₃)(q₁ q₃) - (a₁ + a₂ + a₃)(q₃)`. -/
theorem Ftwist8Octic_triprime_split {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃) :
    Ftwist8Octic a₀ a₁ a₂ a₃ (q₁ * q₂ * q₃) =
      (a₁ (q₂ * q₃) + a₂ (q₂ * q₃) + a₃ (q₂ * q₃)) +
      (a₁ (q₁ * q₃) + a₂ (q₁ * q₃) + a₃ (q₁ * q₃)) -
      (a₁ q₃ + a₂ q₃ + a₃ q₃) := by
  unfold Ftwist8Octic
  have hne0 : q₁ * q₂ * q₃ ≠ 0 := mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  have hq12_gt1 : 1 < q₁ * q₂ := by nlinarith [hq1.two_le, hq2.two_le]
  have hq1_ne_q12 : q₁ ≠ q₁ * q₂ := by nlinarith [hq1.pos, hq2.two_le]
  have hq2_ne_q12 : q₂ ≠ q₁ * q₂ := by nlinarith [hq2.pos, hq1.two_le]
  have hfilt2 : (q₁ * q₂ * q₃).divisors.filter (fun d => 1 < d ∧ d * d < q₁ * q₂ * q₃) = {q₁, q₂, q₁ * q₂} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, h1, hsq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨uv, w, huv, hw, rfl⟩
      rcases Nat.dvd_mul.mp huv with ⟨u, v, hu, hv, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd u hu with hu1 | hu2 <;> subst u <;>
      rcases hq2.eq_one_or_self_of_dvd v hv with hv1 | hv2 <;> subst v <;>
      rcases hq3.eq_one_or_self_of_dvd w hw with hw1 | hw2 <;> subst w
      · omega
      · exfalso; simp only [one_mul] at hsq; nlinarith [hq3.pos]
      · right; left; norm_num
      · exfalso; simp only [one_mul] at hsq
        have : q₁ < q₂ * q₃ := by nlinarith [hq2.two_le, hq3.two_le]
        nlinarith [mul_pos hq2.pos hq3.pos]
      · left; norm_num
      · exfalso; simp only [mul_one] at hsq
        have : q₂ < q₁ * q₃ := by nlinarith [hq1.two_le, hq3.two_le]
        nlinarith [mul_pos hq1.pos hq3.pos]
      · right; right; norm_num
      · exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩, hq1.one_lt,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq2.one_lt,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_right _ _, hne0⟩, hq12_gt1, by nlinarith [mul_pos hq1.pos hq2.pos]⟩
  have hfilt1 : (q₁ * q₂ * q₃).divisors.filter (fun d => d * d < q₁ * q₂ * q₃) = {1, q₁, q₂, q₁ * q₂} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, hsq⟩
      by_cases h1 : d = 1
      · left; exact h1
      · right
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne0)
        have hgt1 : 1 < d := by omega
        have hmem : d ∈ ({q₁, q₂, q₁ * q₂} : Finset ℕ) := by
          rw [← hfilt2]; exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hne⟩, hgt1, hsq⟩
        simpa using hmem
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨one_dvd _, hne0⟩, by nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_right _ _, hne0⟩, by nlinarith [mul_pos hq1.pos hq2.pos]⟩
  have hdiv1 : q₁ * q₂ * q₃ / q₁ = q₂ * q₃ := by
    have : q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq1.pos]
  have hdiv2 : q₁ * q₂ * q₃ / q₂ = q₁ * q₃ := by
    have : q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq2.pos]
  have hdiv12 : q₁ * q₂ * q₃ / (q₁ * q₂) = q₃ :=
    Nat.mul_div_cancel_left q₃ (mul_pos hq1.pos hq2.pos)
  have hmu12 : ArithmeticFunction.moebius (q₁ * q₂) = 1 := by
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1 hq2).mpr (ne_of_lt h12)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hq1, ArithmeticFunction.moebius_apply_prime hq2]
    norm_num
  rw [hfilt1, hfilt2]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hq2_ne_q12]
  · rw [Finset.sum_insert, Finset.sum_pair hq2_ne_q12]
    · rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq1,
          ArithmeticFunction.moebius_apply_prime hq2, hmu12, hdiv1, hdiv2, hdiv12]
      push_cast
      ring
    · simp [ne_of_lt h12, hq1_ne_q12]
  · simp [ne_of_lt h12, hq1_ne_q12]
  · simp [hq1.ne_one.symm, hq2.ne_one.symm, ne_of_lt hq12_gt1]

/-- À `0` exception (`χ(q₁) = χ(q₂) = χ(q₃) = ζ₈`), **`1 - Ftwist8Octic = 0`** sur `C₃,split`. -/
theorem one_sub_Ftwist8Octic_triprime_split_zero_exc
    {a₀ a₁ a₂ a₃ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃)
    (h13_1 : a₁ (q₁ * q₃) = z8mul1 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h13_2 : a₂ (q₁ * q₃) = z8mul2 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h13_3 : a₃ (q₁ * q₃) = z8mul3 (a₀ q₁) (a₁ q₁) (a₂ q₁) (a₃ q₁) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h23_1 : a₁ (q₂ * q₃) = z8mul1 (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h23_2 : a₂ (q₂ * q₃) = z8mul2 (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (h23_3 : a₃ (q₂ * q₃) = z8mul3 (a₀ q₂) (a₁ q₂) (a₂ q₂) (a₃ q₂) (a₀ q₃) (a₁ q₃) (a₂ q₃) (a₃ q₃))
    (hq1v : a₀ q₁ = 0 ∧ a₁ q₁ = 1 ∧ a₂ q₁ = 0 ∧ a₃ q₁ = 0)
    (hq2v : a₀ q₂ = 0 ∧ a₁ q₂ = 1 ∧ a₂ q₂ = 0 ∧ a₃ q₂ = 0)
    (hq3v : a₀ q₃ = 0 ∧ a₁ q₃ = 1 ∧ a₂ q₃ = 0 ∧ a₃ q₃ = 0) :
    1 - Ftwist8Octic a₀ a₁ a₂ a₃ (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist8Octic_triprime_split hq1 hq2 hq3 h12 h23 hsp,
      h13_1, h13_2, h13_3, h23_1, h23_2, h23_3]
  unfold z8mul1 z8mul2 z8mul3
  rcases hq1v with ⟨h10, h11, h12', h13'⟩
  rcases hq2v with ⟨h20, h21, h22, h23'⟩
  rcases hq3v with ⟨h30, h31, h32, h33⟩
  rw [h10, h11, h12', h13', h20, h21, h22, h23', h30, h31, h32, h33]
  norm_num

/-- **Inégalité combinatoire universelle `W40-R2`** (coefficient **`2 * Tw`**, zéro `λ`) :
`Npos u x ≤ SFtwist8Octic a₀ a₁ a₂ a₃ u x + SFtwist8OcticBad a₀ a₁ a₂ a₃ u x + 2 * Tw u x`. -/
theorem Npos_le_SFtwist8Octic_add_bad_add_two_Tw {a₀ a₁ a₂ a₃ : ℕ → ℝ}
    (hvals : ∀ q : ℕ, q.Prime → IsOcticVal (a₀ q) (a₁ q) (a₂ q) (a₃ q))
    (u : ℝ) (x : ℕ) :
    Npos u x ≤ SFtwist8Octic a₀ a₁ a₂ a₃ u x + SFtwist8OcticBad a₀ a₁ a₂ a₃ u x + 2 * Tw u x := by
  have hsplit : Npos u x - SFtwist8Octic a₀ a₁ a₂ a₃ u x =
      ∑ p ∈ sifted u x, (1 - Ftwist8Octic a₀ a₁ a₂ a₃ (p + 2)) := by
    unfold Npos SFtwist8Octic
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : ∑ p ∈ sifted u x, (1 - Ftwist8Octic a₀ a₁ a₂ a₃ (p + 2)) =
      (∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist8Octic a₀ a₁ a₂ a₃ (p + 2))) +
      SFtwist8OcticBad a₀ a₁ a₂ a₃ u x := by
    unfold SFtwist8OcticBad
    rw [Finset.sum_filter_add_sum_filter_not]
  have hprime_le :
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist8Octic a₀ a₁ a₂ a₃ (p + 2)) ≤ 2 * Tw u x := by
    calc ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist8Octic a₀ a₁ a₂ a₃ (p + 2))
        ≤ ∑ _p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (p + 2).Prime := (Finset.mem_filter.mp hp).2
          exact one_sub_Ftwist8Octic_prime_le_two hp2 (hvals (p + 2) hp2)
      _ = 2 * Tw u x := by
          unfold Tw
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

/-- **Théorème complet `W40-R2` (`Ftwist8Octic` + `HPascMulti` en `u = 4,65`, budget `1,984`, `2 * Tw`, zéro `λ`)**. -/
theorem twin_primes_of_Ftwist8Octic_PascadiMulti_bound
    (a₀ a₁ a₂ a₃ : ℕ → ℝ) (hvals : ∀ q : ℕ, q.Prime → IsOcticVal (a₀ q) (a₁ q) (a₂ q) (a₃ q))
    (K : ℝ) (hK : 0 < K) (δ_F δ_bad : ℝ)
    (hsum : δ_F + δ_bad ≤ 1984 / 1000)
    (hN : HPascMulti K (93 / 20) (Lbound4 (93 / 20)) (127 / 1000))
    (hF : HSFtwist8Octic a₀ a₁ a₂ a₃ K (93 / 20) δ_F)
    (hBad : HSFtwist8OcticBad a₀ a₁ a₂ a₃ K (93 / 20) δ_bad) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL := Lbound4_93_20_lb
  set m : ℝ := Lbound4 (93 / 20) + 127 / 1000 - (δ_F + δ_bad) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w40 hK (show 0 < m / 4 by positivity) (u := 93 / 20) ?_
  filter_upwards [hN η hη, hF η hη, hBad η hη] with x hNx hFx hBadx
  have hcomb := Npos_le_SFtwist8Octic_add_bad_add_two_Tw hvals (93 / 20) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (5 * m / 8) * Pi2 K x =
      ((Lbound4 (93 / 20) + 127 / 1000 - η) - (δ_F + η) - (δ_bad + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

/-! ## 3. `W40-R3` : Identité discrète exacte de Cauchy pondérée par `(1 - s)^m` (`W40-L02-02` + `W40-G1`) -/

/-- Racine primitive `K`-ième de l'unité `ω_K = exp(2πi / K)`. -/
def rootOfUnityC (K : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (K : ℝ)) * Complex.I)

/-- Orthogonalité exacte sur le groupe cyclique `ℤ/Kℤ` :
pour `0 < r < K`, `∑_{j < K} (ω_K^j)^r = 0`. -/
lemma sum_rootOfUnityC_pow_eq_zero {K r : ℕ} (hr0 : 0 < r) (hrK : r < K) :
    ∑ j ∈ Finset.range K, (rootOfUnityC K ^ j) ^ r = 0 := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (lt_trans hr0 hrK)
  have hrew : ∀ j : ℕ, (rootOfUnityC K ^ j) ^ r = (rootOfUnityC K ^ r) ^ j := by
    intro j; rw [← pow_mul, mul_comm, pow_mul]
  simp_rw [hrew]
  have hne : rootOfUnityC K ^ r ≠ 1 := by
    unfold rootOfUnityC
    rw [← Complex.exp_nat_mul]
    intro heq
    rw [Complex.exp_eq_one_iff] at heq
    obtain ⟨n, hn⟩ := heq
    have him : ((r : ℝ) * (2 * Real.pi / (K : ℝ))) = (n : ℝ) * (2 * Real.pi) := by
      have hEq : ((((r : ℝ) * (2 * Real.pi / (K : ℝ)) : ℝ) : ℂ) * Complex.I) =
          ((((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        linear_combination hn
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hEq)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hdiv : (r : ℝ) / (K : ℝ) = (n : ℝ) := by
      have : ((r : ℝ) / (K : ℝ)) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
        calc ((r : ℝ) / (K : ℝ)) * (2 * Real.pi) = (r : ℝ) * (2 * Real.pi / (K : ℝ)) := by ring
          _ = (n : ℝ) * (2 * Real.pi) := him
      exact mul_right_cancel₀ (ne_of_gt h2pi) this
    have h0 : (0 : ℝ) < (r : ℝ) / (K : ℝ) := div_pos (by exact_mod_cast hr0) hKpos
    have h1 : (r : ℝ) / (K : ℝ) < 1 := (div_lt_one hKpos).mpr (by exact_mod_cast hrK)
    rw [hdiv] at h0 h1
    have hn0 : (0 : ℤ) < n := by exact_mod_cast h0
    have hn1 : n < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hpowK : (rootOfUnityC K ^ r) ^ K = 1 := by
    unfold rootOfUnityC
    rw [← pow_mul, ← Complex.exp_nat_mul]
    have harg : ((r * K : ℕ) : ℂ) * ((2 * Real.pi / (K : ℝ)) * Complex.I) =
        ((r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_trans hr0 hrK))
      push_cast
      field_simp [hKne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I r
  have hgeom := geom_sum_mul (rootOfUnityC K ^ r) K
  rw [hpowK, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- **Identité exacte de Cauchy pondérée par le noyau annulateur `(1 - s)^m` (`W40-G1`)** :
pour tout polynôme `P(s) = ∑_{k ≤ d} a k * s^k`, tout entier `m` et tout `K > d + m`,
`(1 / K) * ∑_{j < K} (1 - ω_K^j)^m * P(ω_K^j) = a 0` exactement (annule `s = 1` à l'ordre `m`). -/
theorem discrete_cauchy_annihilation (a : ℕ → ℂ) (d m K : ℕ) (hK : d + m < K) :
    ((K : ℂ)⁻¹) *
      ∑ j ∈ Finset.range K,
        (1 - rootOfUnityC K ^ j) ^ m * (∑ k ∈ Finset.range (d + 1), a k * (rootOfUnityC K ^ j) ^ k) =
    a 0 := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hKpos)
  -- Développer (1 - s)^m par le binôme de Newton : ∑_{i ≤ m} (-1)^i * C(m, i) * s^i
  have hbinom : ∀ s : ℂ, (1 - s) ^ m = ∑ i ∈ Finset.range (m + 1), ((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * s ^ i := by
    intro s
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
    ring
  simp_rw [hbinom]
  -- Distribuer les sommes finies et échanger avec ∑_j
  have hdist : ∀ j : ℕ,
      (∑ i ∈ Finset.range (m + 1), ((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * (rootOfUnityC K ^ j) ^ i) *
      (∑ k ∈ Finset.range (d + 1), a k * (rootOfUnityC K ^ j) ^ k) =
      ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (d + 1),
        (((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * a k) * (rootOfUnityC K ^ j) ^ (i + k) := by
    intro j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]
    ring
  simp_rw [hdist]
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range (m + 1),
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (d + 1),
        (((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * a k) * (rootOfUnityC K ^ j) ^ (i + k) =
      if i = 0 then (K : ℂ) * a 0 else 0 := by
    intro i hi
    rw [Finset.sum_comm]
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hterm : ∀ k ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range K,
          (((-1 : ℂ) ^ i * (Nat.choose m i : ℂ)) * a k) * (rootOfUnityC K ^ j) ^ (i + k) =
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

/-- **Majoration `L¹` exacte du terme constant par l'intégrale discrète pondérée par `‖1 - ω_K^j‖^m`**. -/
theorem re_const_coeff_le_cauchy_annihilation (a : ℕ → ℂ) (d m K : ℕ) (hK : d + m < K) :
    (a 0).re ≤
      ((K : ℝ)⁻¹) *
        ∑ j ∈ Finset.range K,
          ‖1 - rootOfUnityC K ^ j‖ ^ m *
            ‖∑ k ∈ Finset.range (d + 1), a k * (rootOfUnityC K ^ j) ^ k‖ := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hid := discrete_cauchy_annihilation a d m K hK
  have h1 : (a 0).re ≤ ‖a 0‖ := Complex.re_le_norm (a 0)
  have h2 : ‖a 0‖ =
      ((K : ℝ)⁻¹) *
        ‖∑ j ∈ Finset.range K,
          (1 - rootOfUnityC K ^ j) ^ m * (∑ k ∈ Finset.range (d + 1), a k * (rootOfUnityC K ^ j) ^ k)‖ := by
    rw [← hid, norm_mul, norm_inv, Complex.norm_natCast]
  have h3 :
      ‖∑ j ∈ Finset.range K,
        (1 - rootOfUnityC K ^ j) ^ m * (∑ k ∈ Finset.range (d + 1), a k * (rootOfUnityC K ^ j) ^ k)‖ ≤
      ∑ j ∈ Finset.range K,
        ‖1 - rootOfUnityC K ^ j‖ ^ m *
          ‖∑ k ∈ Finset.range (d + 1), a k * (rootOfUnityC K ^ j) ^ k‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_pow]
  have hinv : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hKpos.le
  linarith [mul_le_mul_of_nonneg_left h3 hinv]

/-- **Théorème `W40-R3` (`W40-L02-02` + `W40-G1` + `W31-R2` — Réduction conditionnelle par Cauchy pondéré)** :
pour des coefficients abstraits `a x k` reliés au terme constant réel par `hconst`
(`(a x 0).re = Sp (193/50) x - M₀ x`), conditionnellement aux hypothèses `hgrid`, `hconst`, `hM₀`, `hCauchy`
(`δ_M + δ_E ≤ 224/1000`), `hN`, `hC3` et `hI3num`, il existe une infinité de nombres premiers jumeaux. -/
theorem twin_primes_of_unimodular_cauchy_annihilation
    (K_c : ℝ) (hK_c : 0 < K_c) (m : ℕ) (δ_M δ_E : ℝ) (hsum : δ_M + δ_E ≤ 224 / 1000)
    (a : ℕ → ℕ → ℂ) (d K_grid : ℕ → ℕ) (M₀ : ℕ → ℝ)
    (hgrid : ∀ x : ℕ, d x + m < K_grid x)
    (hconst : ∀ x : ℕ, (a x 0).re = Sp (193 / 50) x - M₀ x)
    (hM₀ : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, M₀ x ≤ (δ_M + ε) * Pi2 K_c x)
    (hCauchy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      ((K_grid x : ℝ)⁻¹) *
        ∑ j ∈ Finset.range (K_grid x),
          ‖1 - rootOfUnityC (K_grid x) ^ j‖ ^ m *
            ‖∑ k ∈ Finset.range (d x + 1), a x k * (rootOfUnityC (K_grid x) ^ j) ^ k‖
        ≤ (δ_E + ε) * Pi2 K_c x)
    (hN : HPascMulti K_c (193 / 50) (Lbound (193 / 50)) (127 / 1000))
    (hC3 : HC3 K_c (193 / 50) (10514 / 3125))
    (hI3num : I3 (193 / 50) ≤ 1158217 / 10000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hSp : HSp K_c (193 / 50) (224 / 1000) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [hM₀ (ε / 2) hε2, hCauchy (ε / 2) hε2] with x hMx hCx
    have hbound := re_const_coeff_le_cauchy_annihilation (a x) (d x) m (K_grid x) (hgrid x)
    rw [hconst x] at hbound
    have hP := Pi2_nonneg hK_c.le x
    nlinarith
  exact twin_primes_of_PascadiMulti_Lichtman_Sp_bound K_c hK_c hN hC3 hSp hI3num

/-! ## 4. `W40-R4` (`W40-L02-04`) : Lemme algébrique (définitionnel) de dilution par Buchstab signé -/

/-- **Lemme `W40-R4` (Identité algébrique de dilution par Buchstab signé)** :
sous les définitions `S_z = S_Z + S_mid` et `S_CM_z = N_Z + S_mid`,
le rapport `((S_CM_z - S_z) / N_z) / (E / N_z)` vaut exactement `(N_Z - S_Z) / E`
(identité algébrique élémentaire, indépendante de `N_z` et `S_mid`). -/
theorem signed_buchstab_dilution_invariance
    (S_z S_Z S_mid S_CM_z N_z N_Z E : ℝ)
    (hBuch : S_z = S_Z + S_mid)
    (hCM : S_CM_z = N_Z + S_mid)
    (hNz : N_z ≠ 0) (hE : E ≠ 0) :
    ((S_CM_z - S_z) / N_z) / (E / N_z) = (N_Z - S_Z) / E := by
  rw [hCM, hBuch]
  field_simp [hNz, hE]
  ring

/-! ## 5. `W40-R5` (`W40-L09-04`) : Borne élémentaire `B(W) ≤ 2` sur l'hypercube booléen -/

/-- **Lemme `W40-R5` (Borne élémentaire `B(W) ≤ 2` sur `(Fin k → Bool)`)** :
pour tout `k ≥ 1` et toute fonction de poids non négative `W : (Fin k → Bool) → ℝ` de somme positive
(interprétation externe `true ↦ λ = -1`, `false ↦ λ = +1`), le rapport de l'espérance conditionnelle à
`σ 0 = true` sur l'espérance inconditionnelle est `≤ 2`. -/
theorem liouville_conditional_ratio_le_two {k : ℕ} (hk : 1 ≤ k)
    (W : (Fin k → Bool) → ℝ) (hW : ∀ σ, 0 ≤ W σ) (hpos : 0 < ∑ σ, W σ) :
    ((∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ ⟨0, hk⟩ = true), W σ) / (2 : ℝ) ^ (k - 1)) /
      ((∑ σ, W σ) / (2 : ℝ) ^ k) ≤ 2 := by
  have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have hsub : ∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ ⟨0, hk⟩ = true), W σ ≤ ∑ σ, W σ :=
    Finset.sum_le_univ_sum_of_nonneg hW
  rw [h2k]
  have hsimp :
      ((∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ ⟨0, hk⟩ = true), W σ) / (2 : ℝ) ^ (k - 1)) /
        ((∑ σ, W σ) / (2 * (2 : ℝ) ^ (k - 1))) =
      2 * ((∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ ⟨0, hk⟩ = true), W σ) / (∑ σ, W σ)) := by
    field_simp [ne_of_gt h2pos, ne_of_gt hpos]
  rw [hsimp]
  have hrat : (∑ σ ∈ Finset.univ.filter (fun σ : Fin k → Bool => σ ⟨0, hk⟩ = true), W σ) / (∑ σ, W σ) ≤ 1 :=
    (div_le_one hpos).mpr hsub
  linarith

end

#print axioms Lbound4_9_2_lb
#print axioms two_mul_log_603_397_lt
#print axioms twin_primes_of_Wflat2_PascadiMulti_u450
#print axioms twin_primes_of_partial_bilinear_Wflat2_u450
#print axioms Ftwist8Octic_prime
#print axioms one_sub_Ftwist8Octic_prime_le_two
#print axioms Ftwist8Octic_semiprime
#print axioms one_sub_Ftwist8Octic_semiprime_eq_zero
#print axioms Ftwist8Octic_triprime_bal
#print axioms one_sub_Ftwist8Octic_triprime_bal_zero_0_1_exc
#print axioms Ftwist8Octic_triprime_split
#print axioms one_sub_Ftwist8Octic_triprime_split_zero_exc
#print axioms Npos_le_SFtwist8Octic_add_bad_add_two_Tw
#print axioms twin_primes_of_Ftwist8Octic_PascadiMulti_bound
#print axioms sum_rootOfUnityC_pow_eq_zero
#print axioms discrete_cauchy_annihilation
#print axioms re_const_coeff_le_cauchy_annihilation
#print axioms twin_primes_of_unimodular_cauchy_annihilation
#print axioms signed_buchstab_dilution_invariance
#print axioms liouville_conditional_ratio_le_two

end TwinSp
