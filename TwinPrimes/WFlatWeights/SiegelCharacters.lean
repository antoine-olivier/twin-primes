import TwinPrimes.WFlatWeights.Definition

/-!
# Quantitative Heath-Brown via `W_flat` (Wave W21, Result `W21-R1`)

Formalization of the pretentious / Siegel pseudo-zero reduction on the flat weight `W_flat`:
1. **Exact pointwise inequalities** for any real function `χ : ℕ → ℝ` taking values in
   `{-1, 0, 1}` (e.g., primitive real quadratic character modulo `D`):
   - on a prime `q`: `(lam q - χ q) * Wflat q ≤ 0` (favorable!);
   - on a semiprime `q₁ * q₂` (`q₁ < q₂`):
     `(lam (q₁ * q₂) - χ (q₁ * q₂)) * Wflat (q₁ * q₂) ≤ if χ (q₁ * q₂) = 1 then 0 else 2`;
   - on a **squarefree and balanced** triprime `q₁ * q₂ * q₃` (pairwise distinct primes,
     `qᵢ < qⱼ * qₖ`, as ensured by `u < 4` on `sifted u x`):
     `(lam (q₁ * q₂ * q₃) - χ (q₁ * q₂ * q₃)) * Wflat (q₁ * q₂ * q₃) = 0`.
   **Scope**: this zero does not cover every element of `C3` (odd composites with repeated
   factors, such as `45 = 3² · 5`, are not included); these remain in the `o(Π₂)` error term
   of non-squarefree numbers (see `TwinPrimes.WFlatWeights.Definition`, `SWflat_lower_bound`).
2. **Reduction theorem `twin_primes_of_siegel_Wflat_bound`**:
   If `χ` satisfies `HSchiWflat K (399/100) δ_χ` (cancellation of the `χ`-twisted sum) and
   `HSchiErr K (399/100) δ_err` (pretentious error `(lam - χ) * Wflat`) with
   `δ_χ + δ_err ≤ 571610 / 1000000`, then there are infinitely many twin primes.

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

/-- Twisted sum `S_{χ, W_flat}(u, x) = ∑_{p ∈ sifted u x} χ(p+2) Wflat(p+2)`. -/
def SchiWflat (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, χ (p + 2) * Wflat (p + 2)

/-- Pretentious error sum `∑_{p ∈ sifted u x} (λ(p+2) - χ(p+2)) Wflat(p+2)`. -/
def SchiErr (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, (lam (p + 2) - χ (p + 2)) * Wflat (p + 2)

/-- Exact decomposition identity: `SWflat u x = SchiWflat χ u x + SchiErr χ u x`. -/
theorem SWflat_eq_SchiWflat_add_SchiErr (χ : ℕ → ℝ) (u : ℝ) (x : ℕ) :
    SWflat u x = SchiWflat χ u x + SchiErr χ u x := by
  unfold SWflat SchiWflat SchiErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Hypothesis `HSchiWflat`: `limsup SchiWflat χ u x / Π₂(K, x) ≤ δ`. -/
def HSchiWflat (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SchiWflat χ u x ≤ (δ + ε) * Pi2 K x

/-- Hypothesis `HSchiErr`: `limsup SchiErr χ u x / Π₂(K, x) ≤ δ`. -/
def HSchiErr (χ : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SchiErr χ u x ≤ (δ + ε) * Pi2 K x

/-! ## Exact pointwise inequalities on `(lam n - χ n) * Wflat n` -/

/-- On a prime `q`, if `χ q ∈ {-1, 0, 1}`, then `(lam q - χ q) * Wflat q ≤ 0`. -/
theorem siegel_Wflat_prime_le_zero {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hχ : χ q = -1 ∨ χ q = 0 ∨ χ q = 1) :
    (lam q - χ q) * Wflat q ≤ 0 := by
  have hlam : lam q = -1 := by
    unfold lam
    rw [ArithmeticFunction.cardFactors_apply_prime hq]
    norm_num
  rw [hlam, Wflat_prime hq]
  rcases hχ with h | h | h <;> rw [h] <;> norm_num

/-- On a semiprime `q₁ * q₂` (`q₁ < q₂`), if `χ(q₁*q₂) ∈ {-1, 0, 1}`, then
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

/-- On a squarefree and balanced triprime `q₁ * q₂ * q₃` (distinct primes, `hb1 hb2 hb3`),
the contribution vanishes. Does not cover all of `C3` (repeated factors excluded by `h12 h13 h23`). -/
theorem siegel_Wflat_triprime_eq_zero {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂) :
    (lam (q₁ * q₂ * q₃) - χ (q₁ * q₂ * q₃)) * Wflat (q₁ * q₂ * q₃) = 0 := by
  rw [Wflat_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3, mul_zero]

/-! ## Quantitative Heath-Brown reduction -> infinitely many twin primes -/

/-- Passing from `HSchiWflat` + `HSchiErr` to `HSWflat`. -/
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

/-- **Theorem `W21-R1` (Quantitative Heath-Brown via `W_flat`, `u = 3.99`)**:
Any bound `HSchiWflat` + `HSchiErr` with sum `≤ 0.571610` implies infinitely many
prime pairs `(p, p + 2)`. -/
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
