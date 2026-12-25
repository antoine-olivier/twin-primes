import TwinPrimes.WFlatWeights.Definition

/-!
# Heath-Brown quantitatif via `W_flat` (vague W21, résultat `W21-R1`)

Formalisation de la réduction prétentieuse / pseudo-zéro de Siegel sur le poids plat `W_flat` :
1. **Inégalités ponctuelles exactes** pour toute fonction réelle `χ : ℕ → ℝ` à valeurs dans
   `{-1, 0, 1}` (ex. caractère quadratique réel primitif modulo `D`) :
   - sur un premier `q` : `(lam q - χ q) * Wflat q ≤ 0` (favorable !) ;
   - sur un semi-premier `q₁ * q₂` (`q₁ < q₂`) :
     `(lam (q₁ * q₂) - χ (q₁ * q₂)) * Wflat (q₁ * q₂) ≤ if χ (q₁ * q₂) = 1 then 0 else 2` ;
   - sur un tri-premier **sans carré et équilibré** `q₁ * q₂ * q₃` (premiers deux à deux distincts,
     `qᵢ < qⱼ * qₖ`, ce que donne `u < 4` sur `sifted u x`) :
     `(lam (q₁ * q₂ * q₃) - χ (q₁ * q₂ * q₃)) * Wflat (q₁ * q₂ * q₃) = 0`.
   **Portée** : ce zéro ne couvre pas tout élément de `C3` (les composés impairs à facteur répété,
   comme `45 = 3² · 5`, n'en font pas partie) ; ceux-ci restent dans le terme d'erreur `o(Π₂)`
   des non sans-carré (voir `TwinPrimes.WFlatWeights.Definition`, `SWflat_lower_bound`).
2. **Théorème de réduction `twin_primes_of_siegel_Wflat_bound`** :
   Si `χ` vérifie `HSchiWflat K (399/100) δ_χ` (annulation de la somme tordue par `χ`) et
   `HSchiErr K (399/100) δ_err` (erreur de prétention `(lam - χ) * Wflat`) avec
   `δ_χ + δ_err ≤ 571610 / 1000000`, alors il existe une infinité de nombres premiers jumeaux.

@domain WFlatWeights
@role wflat-siegel-character-split
@status conditional
@requires Definition
@provides SchiWflat, SchiErr, SWflat_eq_SchiWflat_add_SchiErr, HSchiWflat, HSchiErr, siegel_Wflat_prime_le_zero, siegel_Wflat_semiprime_le, siegel_Wflat_triprime_eq_zero
@combines-with Quadratic, Rigidity, Definition
-/

open Filter

namespace TwinSp

noncomputable section

/-- Somme tordue `S_{χ, W_flat}(u, x) = ∑_{p ∈ sifted u x} χ(p+2) Wflat(p+2)`. -/
def SchiWflat (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, χ (p + 2) * Wflat (p + 2)

/-- Somme d'erreur prétentieuse `∑_{p ∈ sifted u x} (λ(p+2) - χ(p+2)) Wflat(p+2)`. -/
def SchiErr (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, (lam (p + 2) - χ (p + 2)) * Wflat (p + 2)

/-- Identité de décomposition exacte : `SWflat u x = SchiWflat χ u x + SchiErr χ u x`. -/
theorem SWflat_eq_SchiWflat_add_SchiErr (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) :
    SWflat u x = SchiWflat χ u x + SchiErr χ u x := by
  unfold SWflat SchiWflat SchiErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Hypothèse `HSchiWflat` : `limsup SchiWflat χ u x / Π₂(K, x) ≤ δ`. -/
def HSchiWflat (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SchiWflat χ u x ≤ (δ + ε) * Pi2 K x

/-- Hypothèse `HSchiErr` : `limsup SchiErr χ u x / Π₂(K, x) ≤ δ`. -/
def HSchiErr (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SchiErr χ u x ≤ (δ + ε) * Pi2 K x

/-! ## Inégalités ponctuelles exactes sur `(lam n - χ n) * Wflat n` -/

/-- Sur un premier `q`, si `χ q ∈ {-1, 0, 1}`, alors `(lam q - χ q) * Wflat q ≤ 0`. -/
theorem siegel_Wflat_prime_le_zero {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hχ : χ q = -1 ∨ χ q = 0 ∨ χ q = 1) :
    (lam q - χ q) * Wflat q ≤ 0 := by
  have hlam : lam q = -1 := by
    unfold lam
    rw [ArithmeticFunction.cardFactors_apply_prime hq]
    norm_num
  rw [hlam, Wflat_prime hq]
  rcases hχ with h | h | h <;> rw [h] <;> norm_num

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), si `χ(q₁*q₂) ∈ {-1, 0, 1}`, alors
`(lam(q₁*q₂) - χ(q₁*q₂)) * Wflat(q₁*q₂) ≤ if χ(q₁*q₂) = 1 then 0 else 2`. -/
theorem siegel_Wflat_semiprime_le {χ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hχ : χ (q₁ * q₂) = -1 ∨ χ (q₁ * q₂) = 0 ∨ χ (q₁ * q₂) = 1) :
    (lam (q₁ * q₂) - χ (q₁ * q₂)) * Wflat (q₁ * q₂) ≤
      if χ (q₁ * q₂) = 1 then 0 else 2 := by
  have hlam : lam (q₁ * q₂) = 1 := by
    unfold lam
    rw [ArithmeticFunction.cardFactors_mul hq1.ne_zero hq2.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hq1,
        ArithmeticFunction.cardFactors_apply_prime hq2]
    norm_num
  rw [hlam, Wflat_semiprime hq1 hq2 hlt]
  rcases hχ with h | h | h <;> rw [h] <;> norm_num

/-- Sur un tri-premier sans carré et équilibré `q₁ * q₂ * q₃` (premiers distincts, `hb1 hb2 hb3`),
la contribution est nulle. Ne couvre pas tout `C3` (facteur répété exclu par `h12 h13 h23`). -/
theorem siegel_Wflat_triprime_eq_zero {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂) :
    (lam (q₁ * q₂ * q₃) - χ (q₁ * q₂ * q₃)) * Wflat (q₁ * q₂ * q₃) = 0 := by
  rw [Wflat_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3, mul_zero]

/-! ## Réduction Heath-Brown quantitatif -> infinité de premiers jumeaux -/

/-- Passage de `HSchiWflat` + `HSchiErr` à `HSWflat`. -/
theorem HSWflat_of_siegel_split {χ : ℕ → ℝ} {K u δ_χ δ_err δ : ℝ}
    (hK : 0 < K)
    (hχ : HSchiWflat χ K u δ_χ)
    (herr : HSchiErr χ K u δ_err)
    (hsum : δ_χ + δ_err ≤ δ) :
    HSWflat K u δ := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  filter_upwards [hχ (ε / 2) hε2, herr (ε / 2) hε2] with x hx1 hx2
  rw [SWflat_eq_SchiWflat_add_SchiErr χ u x]
  have hP := Pi2_nonneg hK.le x
  have hle : (δ_χ + δ_err + ε) * Pi2 K x ≤ (δ + ε) * Pi2 K x :=
    mul_le_mul_of_nonneg_right (by linarith) hP
  linarith

/-- **Théorème `W21-R1` (Heath-Brown quantitatif via `W_flat`, `u = 3,99`)** :
Toute borne `HSchiWflat` + `HSchiErr` de somme `≤ 0,571610` implique une infinité
de paires `(p, p + 2)` de nombres premiers. -/
theorem twin_primes_of_siegel_Wflat_bound
    (χ : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (δ_χ δ_err : ℝ) (hsum : δ_χ + δ_err ≤ 571610 / 1000000)
    (hBFI : HBFI K) (hPasc : HPasc K (399 / 100))
    (hC3 : HC3 K (399 / 100) (10514 / 3125))
    (hχ : HSchiWflat χ K (399 / 100) δ_χ)
    (herr : HSchiErr χ K (399 / 100) δ_err)
    (hI3num : I3 (399 / 100) ≤ 144915 / 1000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  exact twin_primes_of_Lichtman_Wflat_bound K hK hBFI hPasc hC3
    (HSWflat_of_siegel_split hK hχ herr hsum) hI3num

end

end TwinSp

#print axioms TwinSp.siegel_Wflat_prime_le_zero
#print axioms TwinSp.siegel_Wflat_semiprime_le
#print axioms TwinSp.siegel_Wflat_triprime_eq_zero
#print axioms TwinSp.twin_primes_of_siegel_Wflat_bound
