import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Réduction « borne sur S_p ⟹ infinité de premiers jumeaux »

Aucun `axiom`, aucun `sorry`.
Les résultats analytiques cités sont des hypothèses nommées (binders) des théorèmes.

* `Npos u x`  : #{p ≤ x premier : P⁻(p+2) ≥ x^{1/u}}
* `Sp u x`    : Σ λ(p+2) sur le même ensemble, λ = (-1)^Ω
* `Tw u x`    : sous-ensemble où p+2 est premier
* `C3 u x`    : sous-ensemble où p+2 est composé avec Ω impair (= Ω = 3 pour u < 4, x grand)
* `Diff u x`  : #{p ≤ x premier : x^{1/7} ≤ P⁻(p+2) < x^{1/u}}  (terme soustrait de Buchstab)

@domain SignedSumReduction
@role signed-sum-twin-prime-reduction
@status conditional
@requires none
@provides sifted, Npos, lam, Sp, Tw, C3, Diff, twinCount
@combines-with Lambda2, PublishedInstances, Definition
-/

open Filter

namespace TwinSp

noncomputable section

/-- Ensemble criblé : `p ≤ x` premier avec `minFac (p+2) ≥ x^{1/u}`. -/
def sifted (u : ℝ) (x : ℕ) : Finset ℕ :=
  (Finset.range (x + 1)).filter
    (fun p => p.Prime ∧ (x : ℝ) ^ (1 / u) ≤ ((p + 2).minFac : ℝ))

def Npos (u : ℝ) (x : ℕ) : ℝ := ((sifted u x).card : ℝ)

/-- Fonction de Liouville λ(n) = (-1)^Ω(n). -/
def lam (n : ℕ) : ℝ := (-1 : ℝ) ^ (ArithmeticFunction.cardFactors n)

def Sp (u : ℝ) (x : ℕ) : ℝ := ∑ p ∈ sifted u x, lam (p + 2)

def Tw (u : ℝ) (x : ℕ) : ℝ := (((sifted u x).filter (fun p => (p + 2).Prime)).card : ℝ)

def C3 (u : ℝ) (x : ℕ) : ℝ :=
  (((sifted u x).filter
      (fun p => ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)))).card : ℝ)

/-- Terme soustrait de l'identité de Buchstab : `x^{1/7} ≤ P⁻(p+2) < x^{1/u}`. -/
def Diff (u : ℝ) (x : ℕ) : ℝ :=
  (((Finset.range (x + 1)).filter
      (fun p => p.Prime ∧ (x : ℝ) ^ (1 / (7 : ℝ)) ≤ ((p + 2).minFac : ℝ) ∧
        ((p + 2).minFac : ℝ) < (x : ℝ) ^ (1 / u))).card : ℝ)

/-- Compte des p ≤ x tels que p et p+2 sont premiers. -/
def twinCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card

/-- Π₂(x) = 2 K x / (log x)², K = constante de Hardy–Littlewood C₂ (valeur jamais utilisée). -/
def Pi2 (K : ℝ) (x : ℕ) : ℝ := 2 * K * (x : ℝ) / (Real.log x) ^ 2

/-- I₃(u) = ∫_{1/u}^{1/3} log((1-2t)/t) / (t(1-t)) dt. -/
def I3 (u : ℝ) : ℝ :=
  ∫ t in (1 / u)..(1 / 3 : ℝ), Real.log ((1 - 2 * t) / t) / (t * (1 - t))

/-- L(u) = 3/2 log 3 - 4 log 2 + 2 log(2u-5). -/
def Lbound (u : ℝ) : ℝ :=
  3 / 2 * Real.log 3 - 4 * Real.log 2 + 2 * Real.log (2 * u - 5)

/-! ## Étape 1 : identité exacte (combinatoire pure) -/

lemma lam_eq (n : ℕ) :
    lam n = if Odd (ArithmeticFunction.cardFactors n) then -1 else 1 := by
  unfold lam
  rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.mpr h]
  · simp [h.neg_one_pow, h]

/-- Pour chaque `p` : `(1 - λ(p+2))/2 = 1[p+2 premier] + 1[p+2 composé, Ω impair]`. -/
lemma pointwise (p : ℕ) :
    (1 - lam (p + 2)) / 2 =
      (if (p + 2).Prime then (1 : ℝ) else 0) +
      (if ¬ (p + 2).Prime ∧ Odd (ArithmeticFunction.cardFactors (p + 2)) then (1 : ℝ) else 0) := by
  rw [lam_eq]
  by_cases hp : (p + 2).Prime
  · have h1 : ArithmeticFunction.cardFactors (p + 2) = 1 :=
      ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp
    simp [hp, h1]
  · by_cases ho : Odd (ArithmeticFunction.cardFactors (p + 2))
    · simp [hp, ho]
    · simp [hp, ho]

/-- Identité de l'étape 1 : `Tw = (N - S)/2 - C3`. -/
theorem step1 (u : ℝ) (x : ℕ) : Tw u x = (Npos u x - Sp u x) / 2 - C3 u x := by
  have key : (Npos u x - Sp u x) / 2 = Tw u x + C3 u x := by
    unfold Npos Sp Tw C3
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    have : ((sifted u x).card : ℝ) = ∑ _p ∈ sifted u x, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => pointwise p)
  linarith

/-! ## Étape 2 : découpage de Buchstab (partition d'ensembles) -/

lemma sifted_subset (u : ℝ) (hu : 0 < u) (hu7 : u ≤ 7) (x : ℕ) :
    sifted u x ⊆ sifted 7 x := by
  intro p hp
  unfold sifted at hp ⊢
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  refine ⟨hp.1, hp.2.1, le_trans ?_ hp.2.2⟩
  rcases Nat.eq_zero_or_pos x with h0 | hx
  · subst h0
    simp
    exact Real.rpow_nonneg le_rfl _
  · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    apply Real.rpow_le_rpow_of_exponent_le hx1
    exact one_div_le_one_div_of_le hu hu7

/-- `Npos 7 = Npos u + Diff u` : partition selon `minFac (p+2) < x^{1/u}` ou non. -/
theorem buchstab_split (u : ℝ) (hu : 0 < u) (hu7 : u ≤ 7) (x : ℕ) :
    Npos 7 x = Npos u x + Diff u x := by
  unfold Npos Diff
  have hsub := sifted_subset u hu hu7 x
  have hdiff : (sifted 7 x) \ (sifted u x) =
      (Finset.range (x + 1)).filter
        (fun p => p.Prime ∧ (x : ℝ) ^ (1 / (7 : ℝ)) ≤ ((p + 2).minFac : ℝ) ∧
          ((p + 2).minFac : ℝ) < (x : ℝ) ^ (1 / u)) := by
    ext p
    simp only [sifted, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      by_contra hc
      exact h4 ⟨h1, h2, not_lt.mp hc⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, h3⟩, fun h => absurd h.2.2 (not_le.mpr h4)⟩
  have hc := Finset.card_sdiff_of_subset hsub
  rw [hdiff] at hc
  have : ((sifted 7 x).card : ℝ) = ((sifted u x).card : ℝ) +
      (((Finset.range (x + 1)).filter
        (fun p => p.Prime ∧ (x : ℝ) ^ (1 / (7 : ℝ)) ≤ ((p + 2).minFac : ℝ) ∧
          ((p + 2).minFac : ℝ) < (x : ℝ) ^ (1 / u))).card : ℝ) := by
    have h := Finset.card_le_card hsub
    rw [hc]
    push_cast [Nat.cast_sub h]
    ring
  exact this

/-! ## Comptage des jumeaux -/

lemma Tw_le_twinCount (u : ℝ) (x : ℕ) : Tw u x ≤ (twinCount x : ℝ) := by
  unfold Tw twinCount
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp
  simp only [sifted, Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨hp.1.1, hp.1.2.1, hp.2⟩

lemma Pi2_nonneg {K : ℝ} (hK : 0 ≤ K) (x : ℕ) : 0 ≤ Pi2 K x := by
  unfold Pi2
  positivity

lemma Pi2_tendsto {K : ℝ} (hK : 0 < K) : Tendsto (Pi2 K) atTop atTop := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero)
  -- (log x)^2 / (1*x+0) → 0
  have h2 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / (1 * x + 0)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h1, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    have : 0 < Real.log x := Real.log_pos hx
    have : 0 < x := by linarith
    simp only [Set.mem_Ioi]
    positivity
  have h3 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp h2
  have h4 := h3.const_mul_atTop (show 0 < 2 * K by positivity)
  have h5 : Tendsto (fun x : ℝ => 2 * K * ((fun y : ℝ => y⁻¹) ∘ (fun x : ℝ => (Real.log x) ^ 2 / (1 * x + 0))) x)
      atTop atTop := h4
  have h6 : Tendsto (fun n : ℕ => 2 * K * ((fun y : ℝ => y⁻¹) ∘ (fun x : ℝ => (Real.log x) ^ 2 / (1 * x + 0))) (n : ℝ))
      atTop atTop := h5.comp tendsto_natCast_atTop_atTop
  refine h6.congr' ?_
  filter_upwards with n
  simp [Pi2, Function.comp]
  field_simp

/-! ## Théorème central (abstrait) -/

/-! ## Hypothèses analytiques nommées (aucune n'est un `axiom`) -/

/-- H1 (BFI 1986 Thm 10 + crible linéaire, `z₁ = x^{1/7}`) : liminf N(7)/Π₂ ≥ 7/2 · log 3.
Statut : hypothèse analytique nommée (valeur f(4) = e^γ log 3 / 2). -/
def HBFI (K : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, (7 / 2 * Real.log 3 - ε) * Pi2 K x ≤ Npos 7 x

/-- H2 (Pascadi 2505.00653 Thm 5.4 `thm:primes-ls-weights` sommé + intégration F(s)=2e^γ/s) :
limsup Diff(u)/Π₂ ≤ 4 log 2 + 2 log(3/(2u-5)). Statut : hypothèse analytique nommée. -/
def HPasc (K u : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
    Diff u x ≤ (4 * Real.log 2 + 2 * Real.log (3 / (2 * u - 5)) + ε) * Pi2 K x

/-- H3 (Wu 2004 Lemme 7 : κ = 7/2 ; Lichtman Prop 6.3 : κ = 3.36448) : limsup C3(u)/Π₂ ≤ κ I₃(u).
Statut : hypothèse analytique nommée (le résultat publié porte sur {p₁p₂p₃ − 2}, ici formulé sur C3). -/
def HC3 (K u κ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, C3 u x ≤ (κ * I3 u + ε) * Pi2 K x

/-- H4 (HYPOTHÈSE OUVERTE, barrière de parité) : limsup S_p(u)/Π₂ ≤ δ. -/
def HSp (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, Sp u x ≤ (δ + ε) * Pi2 K x

/-- **Cœur** : hypothèses analytiques explicites → infinité de premiers jumeaux. -/
theorem twin_primes_of_hypotheses
    (K : ℝ) (hK : 0 < K) (u κ δ I : ℝ) (hu1 : 5 / 2 < u) (hu2 : u ≤ 4)
    (hBFI : HBFI K) (hPasc : HPasc K u) (hC3 : HC3 K u κ) (hSp : HSp K u δ)
    (hκ : 0 ≤ κ) (hI : I3 u ≤ I)
    (hnum : δ + 2 * κ * I < Lbound u) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hu0 : 0 < u := by linarith
  have hlogdiv : Real.log (3 / (2 * u - 5)) = Real.log 3 - Real.log (2 * u - 5) :=
    Real.log_div (by norm_num) (by linarith)
  set m : ℝ := (Lbound u - δ) / 2 - κ * I with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  have hκI : κ * I3 u ≤ κ * I := mul_le_mul_of_nonneg_left hI hκ
  -- minoration éventuelle de Tw
  have hTw : ∀ᶠ x : ℕ in atTop, (m / 2) * Pi2 K x ≤ Tw u x := by
    have ε0 : 0 < m / 5 := by positivity
    filter_upwards [hBFI _ ε0, hPasc _ ε0, hC3 _ ε0, hSp _ ε0] with x h1 h2 h3 h4
    have hP := Pi2_nonneg hK.le x
    have e1 := buchstab_split u hu0 (by linarith) x
    have e2 := step1 u x
    have hL : Lbound u = 3 / 2 * Real.log 3 - 4 * Real.log 2 + 2 * Real.log (2 * u - 5) := rfl
    rw [hlogdiv] at h2
    have hsum : (m / 2) * Pi2 K x ≤ ((Npos u x - Sp u x) / 2 - C3 u x) := by
      -- Npos u x ≥ (L - 2ε) Π
      have hN : (Lbound u - 2 * (m / 5)) * Pi2 K x ≤ Npos u x := by
        rw [hL]; nlinarith
      have hmI : m = (Lbound u - δ) / 2 - κ * I := hm
      nlinarith [mul_le_mul_of_nonneg_right hκI hP]
    rw [e2]; exact hsum
  -- Π₂ → ∞ donc Tw → ∞
  intro N
  by_contra hcon
  push Not at hcon
  have hcnt : ∀ x : ℕ, twinCount x ≤ N + 1 := by
    intro x
    unfold twinCount
    calc _ ≤ (Finset.range (N + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          by_contra hc
          exact hcon p (by omega) hp.2.1 hp.2.2
      _ = N + 1 := Finset.card_range _
  have hlim := (Pi2_tendsto hK).const_mul_atTop (show 0 < m / 2 by positivity)
  have hbig := hlim.eventually_ge_atTop ((N : ℝ) + 2)
  obtain ⟨x, hx1, hx2⟩ := (hTw.and hbig).exists
  have h3 := Tw_le_twinCount u x
  have h4 := hcnt x
  have h5 : (twinCount x : ℝ) ≤ N + 1 := by exact_mod_cast h4
  linarith

end

end TwinSp

#print axioms TwinSp.step1
#print axioms TwinSp.buchstab_split
#print axioms TwinSp.twin_primes_of_hypotheses
