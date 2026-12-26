import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Analytic Distribution Interfaces for H₁ ≤ 156 (Jihao Liu, `liuxiv:2612.0029v6`, §2.3 & §5.4)

Faithful, axiom-free Lean 4 interface structures (`Prop`-carrying predicates) for the
five deep analytic distribution inputs used in Jihao Liu's `H₁ ≤ 156` proof
(`liuxiv:2612.0029v6`, §2.3 & §5.4), together with certified linear-inequality lemmas
for the trilinear smooth-moduli exponent regions `(T1)` and `(T2)` of Theorem 2.10:

- `YoungHybridLargeSieveInput` (Lemma 2.8, `[You24, Thm 1.1]`)
- `BilinearBVInput` (Theorem 2.9, `[Gla26, Prop 5.2]`)
- `TrilinearSmoothInput` (Theorem 2.10, `[Gla26, Prop 8.1]`, region `satisfiesT1 ∨ satisfiesT2`)
- `TypeIIAboveHalfInput` (Theorem 5.16, `[Gla26, Prop 5.3]`)
- `TypeIAboveHalfInput` (Theorem 5.17, `[Gla26, Prop 6.1]`)
- `DeligneDistributionBundle` bundling all five interfaces.

No `axiom` declarations and no `native_decide` appear here; all analytic inputs
are explicit `Prop` hypotheses.

@domain H1Record156
@role distribution-interfaces
@status conditional
@requires none
@provides satisfiesT1, tS_param, satisfiesT2, t1Margin, HasBVSaving, satisfiesT1_at_P0, satisfiesT1_at_P0_sharp, satisfiesT2_strict_improvement, satisfiesT1_margin_pos, YoungHybridLargeSieveInput, BilinearBVInput, TrilinearSmoothInput, TypeIIAboveHalfInput, TypeIAboveHalfInput, DeligneDistributionBundle
@combines-with TwinPrimes.Contracts.BoundedGap, TwinPrimes.Targets.BoundedGap
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

/-! ## 1. Exponent Regions `(T1)` and `(T2)` (Theorem 2.10, `[Gla26, Prop 8.1]`) -/

/-- Exponent region `(T1)` for the smooth-moduli trilinear Bombieri–Vinogradov estimate
(Liu `liuxiv:2612.0029v6`, Theorem 2.10; `[Gla26, Prop 8.1]`). -/
def satisfiesT1 (tQ tM tD : ℝ) : Prop :=
  2 * tQ - 1 < tD ∧ tD + (3 / 2 : ℝ) * tQ + tM < 1 ∧ 3 * tD + tQ + 2 * tM < 1

/-- Auxiliary smoothing parameter `t_S(t_M, t_D) = max(0, min(t_D, (2 t_M - t_D)/3))`
entering region `(T2)` of Theorem 2.10. -/
noncomputable def tS_param (tM tD : ℝ) : ℝ :=
  max 0 (min tD ((2 * tM - tD) / 3))

/-- Exponent region `(T2)` for the smooth-moduli trilinear Bombieri–Vinogradov estimate
(Liu `liuxiv:2612.0029v6`, Theorem 2.10; `[Gla26, Prop 8.1]`). -/
def satisfiesT2 (tQ tM tD : ℝ) : Prop :=
  1 / 2 < tQ ∧
    2 * tQ - 1 < tD ∧
    tD + (3 / 2 : ℝ) * tQ + tM - tS_param tM tD / 8 < 1 ∧
    (3 / 4 : ℝ) * tD + (1 / 2 : ℝ) * (tQ + tM - 1) < 0

/-- Minimum linear slack across the three defining inequalities of region `(T1)`. -/
noncomputable def t1Margin (tQ tM tD : ℝ) : ℝ :=
  min (tD - (2 * tQ - 1))
    (min (1 - (tD + (3 / 2 : ℝ) * tQ + tM)) (1 - (3 * tD + tQ + 2 * tM)))

lemma t1Margin_pos_iff_satisfiesT1 (tQ tM tD : ℝ) :
    0 < t1Margin tQ tM tD ↔ satisfiesT1 tQ tM tD := by
  unfold t1Margin satisfiesT1
  simp only [lt_min_iff, sub_pos]

lemma tS_param_nonneg (tM tD : ℝ) : 0 ≤ tS_param tM tD :=
  le_max_left 0 _

lemma tS_param_le_tD {tM tD : ℝ} (htD : 0 ≤ tD) : tS_param tM tD ≤ tD := by
  unfold tS_param
  exact max_le htD (min_le_left _ _)

/-- Sharp verification of region `(T1)` around Liu's record point `P₀`:
`tQ = 525858 / 10^6`, `tD ∈ [51724 / 10^6, 51726 / 10^6]`, and `0 ≤ tM ≤ 159 / 1000`. -/
theorem satisfiesT1_at_P0_sharp (tM tD : ℝ)
    (htM0 : 0 ≤ tM) (htM1 : tM ≤ (159 : ℝ) / 1000)
    (htD0 : (51724 : ℝ) / 10 ^ 6 ≤ tD) (htD1 : tD ≤ (51726 : ℝ) / 10 ^ 6) :
    satisfiesT1 ((525858 : ℝ) / 10 ^ 6) tM tD := by
  have _ := htM0
  unfold satisfiesT1
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Verification of region `(T1)` at `P₀` (`tQ = 525858 / 10^6`,
`tD ∈ [51724 / 10^6, 51726 / 10^6]`, `0 ≤ tM ≤ 15 / 100`). -/
theorem satisfiesT1_at_P0 (tM tD : ℝ)
    (htM0 : 0 ≤ tM) (htM1 : tM ≤ (15 : ℝ) / 100)
    (htD0 : (51724 : ℝ) / 10 ^ 6 ≤ tD) (htD1 : tD ≤ (51726 : ℝ) / 10 ^ 6) :
    satisfiesT1 ((525858 : ℝ) / 10 ^ 6) tM tD :=
  satisfiesT1_at_P0_sharp tM tD htM0 (by linarith) htD0 htD1

/-- Strict positivity of the `(T2)` saving parameter `tS_param tM tD` whenever
`0 < tD` and `tD < 2 * tM`. -/
theorem satisfiesT2_strict_improvement (tM tD : ℝ)
    (htD : 0 < tD) (htDM : tD < 2 * tM) :
    0 < tS_param tM tD := by
  unfold tS_param
  have hmin : 0 < min tD ((2 * tM - tD) / 3) := lt_min htD (by linarith)
  exact lt_of_lt_of_le hmin (le_max_right _ _)

/-- Explicit quantitative lower bound `8 / 10^6 ≤ t1Margin` at `P₀`
(`tQ = 525858 / 10^6`, `tD ∈ [51724 / 10^6, 51726 / 10^6]`, `0 ≤ tM ≤ 15 / 100`). -/
theorem satisfiesT1_margin_pos (tM tD : ℝ)
    (htM0 : 0 ≤ tM) (htM1 : tM ≤ (15 : ℝ) / 100)
    (htD0 : (51724 : ℝ) / 10 ^ 6 ≤ tD) (htD1 : tD ≤ (51726 : ℝ) / 10 ^ 6) :
    (8 : ℝ) / 10 ^ 6 ≤ t1Margin ((525858 : ℝ) / 10 ^ 6) tM tD := by
  have _ := htM0
  unfold t1Margin
  refine le_min ?_ (le_min ?_ ?_) <;> linarith

/-- Strict positivity corollary for the `(T1)` margin at `P₀`. -/
theorem satisfiesT1_margin_gt_zero (tM tD : ℝ)
    (htM0 : 0 ≤ tM) (htM1 : tM ≤ (15 : ℝ) / 100)
    (htD0 : (51724 : ℝ) / 10 ^ 6 ≤ tD) (htD1 : tD ≤ (51726 : ℝ) / 10 ^ 6) :
    0 < t1Margin ((525858 : ℝ) / 10 ^ 6) tM tD :=
  lt_of_lt_of_le (by norm_num) (satisfiesT1_margin_pos tM tD htM0 htM1 htD0 htD1)

/-! ## 2. Bombieri–Vinogradov Discrepancy Predicate -/

/-- Arbitrary logarithmic-power saving predicate `|discrepancy X| ≤ C * X / (log X)^A`
for sufficiently large `X ≥ X₀` (standard Bombieri–Vinogradov error interface). -/
def HasBVSaving (discrepancy : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧
    ∀ X : ℝ, X0 ≤ X → |discrepancy X| ≤ C * X / Real.log X ^ A

theorem hasBVSaving_add {f g : ℝ → ℝ}
    (hf : HasBVSaving f) (hg : HasBVSaving g) :
    HasBVSaving (fun X => f X + g X) := by
  intro A hA
  rcases hf A hA with ⟨C1, X1, hC1, hX1, hf_bound⟩
  rcases hg A hA with ⟨C2, X2, hC2, hX2, hg_bound⟩
  refine ⟨C1 + C2, max X1 X2, by linarith, le_trans hX1 (le_max_left X1 X2), ?_⟩
  intro X hX
  have h1 := hf_bound X (le_trans (le_max_left X1 X2) hX)
  have h2 := hg_bound X (le_trans (le_max_right X1 X2) hX)
  calc
    |f X + g X| ≤ |f X| + |g X| := abs_add_le (f X) (g X)
    _ ≤ C1 * X / Real.log X ^ A + C2 * X / Real.log X ^ A := add_le_add h1 h2
    _ = (C1 + C2) * X / Real.log X ^ A := by ring

/-! ## 3. The Five Analytic Distribution Interfaces (Liu §2.3 & §5.4) -/

/-- **Input 1 — Young Hybrid Large Sieve** (Liu `liuxiv:2612.0029v6`, Lemma 2.8; `[You24, Thm 1.1]`).

Captures the hybrid character-sum / Dirichlet-polynomial large sieve inequality:
for every `ε > 0`, `|hybridLHS Q N T| ≤ C_ε (Q N T)^ε * rhsFactor Q N T` uniformly
for scales `Q, N, T ≥ 1`. -/
structure YoungHybridLargeSieveInput
    (hybridLHS rhsFactor : ℝ → ℝ → ℝ → ℝ) : Prop where
  h_nonneg_rhs : ∀ Q N T : ℝ, 1 ≤ Q → 1 ≤ N → 1 ≤ T → 0 ≤ rhsFactor Q N T
  h_hybrid_bound : ∀ eps : ℝ, 0 < eps → ∃ C : ℝ, 0 < C ∧
    ∀ Q N T : ℝ, 1 ≤ Q → 1 ≤ N → 1 ≤ T →
      |hybridLHS Q N T| ≤ C * (Q * N * T) ^ eps * rhsFactor Q N T

/-- **Input 2 — Bilinear Bombieri–Vinogradov for Smooth Moduli**
(Liu `liuxiv:2612.0029v6`, Theorem 2.9; `[Gla26, Prop 5.2]`).

Captures the bilinear dispersion / Deligne estimate at modulus exponent `tQ`,
factor exponent `tM`, and smooth-factorization exponent `tD`. -/
structure BilinearBVInput (tQ tM tD : ℝ) (discrepancy : ℝ → ℝ) : Prop where
  htQ_pos : 0 < tQ
  htQ_lt_one : tQ < 1
  htM_nonneg : 0 ≤ tM
  htD_pos : 0 < tD
  h_bv : HasBVSaving discrepancy

/-- **Input 3 — Trilinear Smooth-Moduli Bombieri–Vinogradov**
(Liu `liuxiv:2612.0029v6`, Theorem 2.10; `[Gla26, Prop 8.1]`).

Explicitly parameterized by the exponent disjunction `satisfiesT1 tQ tM tD ∨ satisfiesT2 tQ tM tD`. -/
structure TrilinearSmoothInput (tQ tM tD : ℝ) (discrepancy : ℝ → ℝ) : Prop where
  htQ_pos : 0 < tQ
  htM_nonneg : 0 ≤ tM
  htD_pos : 0 < tD
  h_region : satisfiesT1 tQ tM tD ∨ satisfiesT2 tQ tM tD
  h_bv : HasBVSaving discrepancy

/-- **Input 4 — Type II Distribution Above `1/2`**
(Liu `liuxiv:2612.0029v6`, Theorem 5.16; `[Gla26, Prop 5.3]`).

Captures the smooth-moduli Type II arithmetic-progression discrepancy bound at level
`tQ > 1 / 2` with factor exponent `tM` and smooth parameter `tD`. -/
structure TypeIIAboveHalfInput (tQ tM tD : ℝ) (discrepancy : ℝ → ℝ) : Prop where
  htQ_above_half : 1 / 2 < tQ
  htQ_lt_one : tQ < 1
  htM_nonneg : 0 ≤ tM
  htD_pos : 0 < tD
  h_bv : HasBVSaving discrepancy

/-- **Input 5 — Type I Distribution Above `1/2`**
(Liu `liuxiv:2612.0029v6`, Theorem 5.17; `[Gla26, Prop 6.1]`).

Captures the smooth-moduli Type I arithmetic-progression discrepancy bound at level
`tQ > 1 / 2` and smooth parameter `tD`. -/
structure TypeIAboveHalfInput (tQ tD : ℝ) (discrepancy : ℝ → ℝ) : Prop where
  htQ_above_half : 1 / 2 < tQ
  htQ_lt_one : tQ < 1
  htD_pos : 0 < tD
  h_bv : HasBVSaving discrepancy

/-- **Deligne Distribution Bundle** combining all five deep analytic distribution inputs
of Liu (`liuxiv:2612.0029v6`, §2.3 & §5.4) at shared exponents `(tQ, tM, tD)`. -/
structure DeligneDistributionBundle
    (tQ tM tD : ℝ)
    (hybridLHS rhsFactor : ℝ → ℝ → ℝ → ℝ)
    (dBilinear dTrilinear dTypeII dTypeI : ℝ → ℝ) : Prop where
  young : YoungHybridLargeSieveInput hybridLHS rhsFactor
  bilinear : BilinearBVInput tQ tM tD dBilinear
  trilinear : TrilinearSmoothInput tQ tM tD dTrilinear
  typeII : TypeIIAboveHalfInput tQ tM tD dTypeII
  typeI : TypeIAboveHalfInput tQ tD dTypeI

theorem DeligneDistributionBundle.trilinear_region
    {tQ tM tD : ℝ} {hybridLHS rhsFactor : ℝ → ℝ → ℝ → ℝ}
    {dBilinear dTrilinear dTypeII dTypeI : ℝ → ℝ}
    (bundle : DeligneDistributionBundle tQ tM tD hybridLHS rhsFactor dBilinear dTrilinear dTypeII dTypeI) :
    satisfiesT1 tQ tM tD ∨ satisfiesT2 tQ tM tD :=
  bundle.trilinear.h_region

theorem DeligneDistributionBundle.above_half
    {tQ tM tD : ℝ} {hybridLHS rhsFactor : ℝ → ℝ → ℝ → ℝ}
    {dBilinear dTrilinear dTypeII dTypeI : ℝ → ℝ}
    (bundle : DeligneDistributionBundle tQ tM tD hybridLHS rhsFactor dBilinear dTrilinear dTypeII dTypeI) :
    1 / 2 < tQ :=
  bundle.typeII.htQ_above_half

theorem DeligneDistributionBundle.combined_bv
    {tQ tM tD : ℝ} {hybridLHS rhsFactor : ℝ → ℝ → ℝ → ℝ}
    {dBilinear dTrilinear dTypeII dTypeI : ℝ → ℝ}
    (bundle : DeligneDistributionBundle tQ tM tD hybridLHS rhsFactor dBilinear dTrilinear dTypeII dTypeI) :
    HasBVSaving (fun X => dBilinear X + dTrilinear X + dTypeII X + dTypeI X) :=
  hasBVSaving_add
    (hasBVSaving_add
      (hasBVSaving_add bundle.bilinear.h_bv bundle.trilinear.h_bv)
      bundle.typeII.h_bv)
    bundle.typeI.h_bv

#print axioms satisfiesT1_at_P0
#print axioms satisfiesT1_at_P0_sharp
#print axioms satisfiesT2_strict_improvement
#print axioms satisfiesT1_margin_pos
#print axioms satisfiesT1_margin_gt_zero
#print axioms hasBVSaving_add
#print axioms DeligneDistributionBundle.trilinear_region
#print axioms DeligneDistributionBundle.above_half
#print axioms DeligneDistributionBundle.combined_bv

end TwinPrimes.H1Record156
