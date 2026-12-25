import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Pretentious Distance, Triangle Inequality, Repulsion, and Angle Separation

Formalizes the finite-prime pretentious distance `pretDist P w f g` on a prime set `P`
with nonnegative weights `w` and 1-bounded functions `f, g : κ → ℂ`:

1. **Metric properties**: nonnegativity (`pretDistSq_nonneg`, `pretDist_nonneg`),
   symmetry (`pretDist_symm`), unit-circle norm identity (`pretDistSq_eq_half_sq_of_norm_one`),
   and the triangle inequality (`pretDist_triangle`) proved via the 5D Euclidean embedding
   `u₁, u₂, u₃ : κ → Fin 5 → ℝ` with slack coordinates `√(1 - ‖·‖^2)` and
   `Finset.sum_mul_sq_le_sq_mul_sq` over `P ×ˢ Finset.univ`.
2. **Right-invariance and pairwise repulsion**: unitary twist invariance
   (`pretDist_mul_right`) and two-character repulsion (`pret_repulsion_pair`).
3. **Bilinear pretentious-pair counting bound**: definitions of `pretPairs` and
   `closePairs`, fiber square bound (`pretPairs_fiber_sq_le_closePairs`), and the
   global Cauchy–Schwarz bound (`pretPairs_card_sq_le_alpha`).
4. **Angle separation and filtered characters**: Jordan/cosine quadratic lower bound
   (`angle_sep_one_sub_re`), pretentious distance lower bound from `1`
   (`filtered_char_pretDist_one_lb`), and separation from any aligned model
   (`filtered_char_vs_aligned_model`).

Scope: pure finite-sum complex algebra, 5D Euclidean geometry, Cauchy–Schwarz, and
trigonometric bounds; analytic character sums and prime weights are external.

@domain BoundedGapSieve
@role pretentious-repulsion
@status proved
@requires none
@provides pretDistSq, pretDist, pretDistSq_nonneg, pretDist_nonneg, pretDist_symm, pretDistSq_eq_half_sq_of_norm_one, pretDist_triangle, pretDist_mul_right, pret_repulsion_pair, pretPairs, closePairs, pretPairs_fiber_sq_le_closePairs, pretPairs_card_sq_le_alpha, angle_sep_one_sub_re, filtered_char_pretDist_one_lb, filtered_char_vs_aligned_model
@combines-with K11ProjectionCauchy, K11RectangularObstruction, BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.K11PretentiousRepulsion

open scoped BigOperators
open Classical

/-! ## 1. Pretentious distance and basic properties -/

/-- Squared weighted pretentious distance `∑ p ∈ P, w p * (1 - Re(f(p) * conj(g(p))))`. -/
noncomputable def pretDistSq {κ : Type*} (P : Finset κ) (w : κ → ℝ)
    (f g : κ → ℂ) : ℝ :=
  ∑ p ∈ P, w p * (1 - (f p * starRingEnd ℂ (g p)).re)

/-- Weighted pretentious distance `√(pretDistSq P w f g)`. -/
noncomputable def pretDist {κ : Type*} (P : Finset κ) (w : κ → ℝ)
    (f g : κ → ℂ) : ℝ :=
  Real.sqrt (pretDistSq P w f g)

/-- Nonnegativity of `pretDistSq` for nonnegative weights and 1-bounded functions. -/
theorem pretDistSq_nonneg {κ : Type*} (P : Finset κ) (w : κ → ℝ) (f g : κ → ℂ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hf : ∀ p ∈ P, ‖f p‖ ≤ 1) (hg : ∀ p ∈ P, ‖g p‖ ≤ 1) :
    0 ≤ pretDistSq P w f g := by
  unfold pretDistSq
  refine Finset.sum_nonneg fun p hp => mul_nonneg (hw p hp) ?_
  have hre : (f p * starRingEnd ℂ (g p)).re ≤ ‖f p * starRingEnd ℂ (g p)‖ :=
    Complex.re_le_norm _
  have hnorm : ‖f p * starRingEnd ℂ (g p)‖ ≤ 1 := by
    rw [Complex.norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hf p hp) (norm_nonneg (g p)) (hg p hp)
  linarith

/-- Nonnegativity of `pretDist`. -/
theorem pretDist_nonneg {κ : Type*} (P : Finset κ) (w : κ → ℝ) (f g : κ → ℂ) :
    0 ≤ pretDist P w f g :=
  Real.sqrt_nonneg _

/-- Symmetry of `pretDistSq`. -/
theorem pretDistSq_symm {κ : Type*} (P : Finset κ) (w : κ → ℝ) (f g : κ → ℂ) :
    pretDistSq P w f g = pretDistSq P w g f := by
  unfold pretDistSq
  refine Finset.sum_congr rfl fun p _ => ?_
  have hre : (f p * starRingEnd ℂ (g p)).re = (g p * starRingEnd ℂ (f p)).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]

/-- Symmetry of `pretDist`. -/
theorem pretDist_symm {κ : Type*} (P : Finset κ) (w : κ → ℝ) (f g : κ → ℂ) :
    pretDist P w f g = pretDist P w g f := by
  unfold pretDist
  rw [pretDistSq_symm]

/-- On the unit circle `‖f p‖ = ‖g p‖ = 1`, `pretDistSq` equals
`(1 / 2) * ∑ p ∈ P, w p * ‖f p - g p‖ ^ 2`. -/
theorem pretDistSq_eq_half_sq_of_norm_one {κ : Type*} (P : Finset κ) (w : κ → ℝ)
    (f g : κ → ℂ) (hf : ∀ p ∈ P, ‖f p‖ = 1) (hg : ∀ p ∈ P, ‖g p‖ = 1) :
    pretDistSq P w f g = (1 / 2 : ℝ) * ∑ p ∈ P, w p * ‖f p - g p‖ ^ 2 := by
  unfold pretDistSq
  rw [Finset.mul_sum P _ _]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsub : ‖f p - g p‖ ^ 2 = 2 * (1 - (f p * starRingEnd ℂ (g p)).re) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hf p hp, hg p hp]
    ring
  rw [hsub]
  ring

/-! ## 2. Triangle inequality via 5D Euclidean embedding -/

/-- Triangle inequality for `pretDist` on 1-bounded functions with nonnegative weights,
proved via a 5D unit-sphere embedding `u₁, u₂, u₃ : κ → Fin 5 → ℝ` and Cauchy–Schwarz
over `P ×ˢ Finset.univ`. -/
theorem pretDist_triangle {κ : Type*} (P : Finset κ) (w : κ → ℝ) (f g h : κ → ℂ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hf : ∀ p ∈ P, ‖f p‖ ≤ 1) (hg : ∀ p ∈ P, ‖g p‖ ≤ 1) (hh : ∀ p ∈ P, ‖h p‖ ≤ 1) :
    pretDist P w f h ≤ pretDist P w f g + pretDist P w g h := by
  let u₁ : κ → Fin 5 → ℝ := fun p j =>
    match j.1 with
    | 0 => (f p).re
    | 1 => (f p).im
    | 2 => Real.sqrt (1 - ‖f p‖ ^ 2)
    | _ => 0
  let u₂ : κ → Fin 5 → ℝ := fun p j =>
    match j.1 with
    | 0 => (g p).re
    | 1 => (g p).im
    | 3 => Real.sqrt (1 - ‖g p‖ ^ 2)
    | _ => 0
  let u₃ : κ → Fin 5 → ℝ := fun p j =>
    match j.1 with
    | 0 => (h p).re
    | 1 => (h p).im
    | 4 => Real.sqrt (1 - ‖h p‖ ^ 2)
    | _ => 0
  have hnorm_sq (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hu₁_sq (p : κ) (hp : p ∈ P) : ∑ j : Fin 5, u₁ p j ^ 2 = 1 := by
    rw [Fin.sum_univ_five]
    have h0 : u₁ p 0 = (f p).re := rfl
    have h1 : u₁ p 1 = (f p).im := rfl
    have h2 : u₁ p 2 = Real.sqrt (1 - ‖f p‖ ^ 2) := rfl
    have h3 : u₁ p 3 = 0 := rfl
    have h4 : u₁ p 4 = 0 := rfl
    rw [h0, h1, h2, h3, h4]
    have hnn : 0 ≤ 1 - ‖f p‖ ^ 2 := by nlinarith [norm_nonneg (f p), hf p hp]
    rw [Real.sq_sqrt hnn, hnorm_sq (f p)]
    ring
  have hu₂_sq (p : κ) (hp : p ∈ P) : ∑ j : Fin 5, u₂ p j ^ 2 = 1 := by
    rw [Fin.sum_univ_five]
    have h0 : u₂ p 0 = (g p).re := rfl
    have h1 : u₂ p 1 = (g p).im := rfl
    have h2 : u₂ p 2 = 0 := rfl
    have h3 : u₂ p 3 = Real.sqrt (1 - ‖g p‖ ^ 2) := rfl
    have h4 : u₂ p 4 = 0 := rfl
    rw [h0, h1, h2, h3, h4]
    have hnn : 0 ≤ 1 - ‖g p‖ ^ 2 := by nlinarith [norm_nonneg (g p), hg p hp]
    rw [Real.sq_sqrt hnn, hnorm_sq (g p)]
    ring
  have hu₃_sq (p : κ) (hp : p ∈ P) : ∑ j : Fin 5, u₃ p j ^ 2 = 1 := by
    rw [Fin.sum_univ_five]
    have h0 : u₃ p 0 = (h p).re := rfl
    have h1 : u₃ p 1 = (h p).im := rfl
    have h2 : u₃ p 2 = 0 := rfl
    have h3 : u₃ p 3 = 0 := rfl
    have h4 : u₃ p 4 = Real.sqrt (1 - ‖h p‖ ^ 2) := rfl
    rw [h0, h1, h2, h3, h4]
    have hnn : 0 ≤ 1 - ‖h p‖ ^ 2 := by nlinarith [norm_nonneg (h p), hh p hp]
    rw [Real.sq_sqrt hnn, hnorm_sq (h p)]
    ring
  have hu₁₂ (p : κ) : ∑ j : Fin 5, u₁ p j * u₂ p j = (f p * starRingEnd ℂ (g p)).re := by
    rw [Fin.sum_univ_five]
    have h0₁ : u₁ p 0 = (f p).re := rfl
    have h1₁ : u₁ p 1 = (f p).im := rfl
    have h2₁ : u₁ p 2 = Real.sqrt (1 - ‖f p‖ ^ 2) := rfl
    have h3₁ : u₁ p 3 = 0 := rfl
    have h4₁ : u₁ p 4 = 0 := rfl
    have h0₂ : u₂ p 0 = (g p).re := rfl
    have h1₂ : u₂ p 1 = (g p).im := rfl
    have h2₂ : u₂ p 2 = 0 := rfl
    have h3₂ : u₂ p 3 = Real.sqrt (1 - ‖g p‖ ^ 2) := rfl
    have h4₂ : u₂ p 4 = 0 := rfl
    rw [h0₁, h1₁, h2₁, h3₁, h4₁, h0₂, h1₂, h2₂, h3₂, h4₂]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hu₂₃ (p : κ) : ∑ j : Fin 5, u₂ p j * u₃ p j = (g p * starRingEnd ℂ (h p)).re := by
    rw [Fin.sum_univ_five]
    have h0₂ : u₂ p 0 = (g p).re := rfl
    have h1₂ : u₂ p 1 = (g p).im := rfl
    have h2₂ : u₂ p 2 = 0 := rfl
    have h3₂ : u₂ p 3 = Real.sqrt (1 - ‖g p‖ ^ 2) := rfl
    have h4₂ : u₂ p 4 = 0 := rfl
    have h0₃ : u₃ p 0 = (h p).re := rfl
    have h1₃ : u₃ p 1 = (h p).im := rfl
    have h2₃ : u₃ p 2 = 0 := rfl
    have h3₃ : u₃ p 3 = 0 := rfl
    have h4₃ : u₃ p 4 = Real.sqrt (1 - ‖h p‖ ^ 2) := rfl
    rw [h0₂, h1₂, h2₂, h3₂, h4₂, h0₃, h1₃, h2₃, h3₃, h4₃]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hu₁₃ (p : κ) : ∑ j : Fin 5, u₁ p j * u₃ p j = (f p * starRingEnd ℂ (h p)).re := by
    rw [Fin.sum_univ_five]
    have h0₁ : u₁ p 0 = (f p).re := rfl
    have h1₁ : u₁ p 1 = (f p).im := rfl
    have h2₁ : u₁ p 2 = Real.sqrt (1 - ‖f p‖ ^ 2) := rfl
    have h3₁ : u₁ p 3 = 0 := rfl
    have h4₁ : u₁ p 4 = 0 := rfl
    have h0₃ : u₃ p 0 = (h p).re := rfl
    have h1₃ : u₃ p 1 = (h p).im := rfl
    have h2₃ : u₃ p 2 = 0 := rfl
    have h3₃ : u₃ p 3 = 0 := rfl
    have h4₃ : u₃ p 4 = Real.sqrt (1 - ‖h p‖ ^ 2) := rfl
    rw [h0₁, h1₁, h2₁, h3₁, h4₁, h0₃, h1₃, h2₃, h3₃, h4₃]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hdiff_sq (ua ub : Fin 5 → ℝ) (z₁ z₂ : ℂ)
      (ha : ∑ j : Fin 5, ua j ^ 2 = 1)
      (hb : ∑ j : Fin 5, ub j ^ 2 = 1)
      (hab : ∑ j : Fin 5, ua j * ub j = (z₁ * starRingEnd ℂ z₂).re) :
      ∑ j : Fin 5, (ua j - ub j) ^ 2 = 2 * (1 - (z₁ * starRingEnd ℂ z₂).re) := by
    have hexp : ∑ j : Fin 5, (ua j - ub j) ^ 2 =
        (∑ j : Fin 5, ua j ^ 2) + (∑ j : Fin 5, ub j ^ 2) -
          2 * ∑ j : Fin 5, ua j * ub j := by
      calc ∑ j : Fin 5, (ua j - ub j) ^ 2
          = ∑ j : Fin 5, (ua j ^ 2 + ub j ^ 2 - 2 * (ua j * ub j)) :=
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin 5, ua j ^ 2) + (∑ j : Fin 5, ub j ^ 2) -
              2 * ∑ j : Fin 5, ua j * ub j := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum Finset.univ _ _]
    rw [hexp, ha, hb, hab]
    ring
  let S : Finset (κ × Fin 5) := P ×ˢ (Finset.univ : Finset (Fin 5))
  have hS_eq (va vb : κ → Fin 5 → ℝ) (fa fb : κ → ℂ)
      (hd : ∀ p ∈ P, ∑ j : Fin 5, (va p j - vb p j) ^ 2 =
        2 * (1 - (fa p * starRingEnd ℂ (fb p)).re)) :
      ∑ x ∈ S, (Real.sqrt (w x.1) * (va x.1 x.2 - vb x.1 x.2)) ^ 2 =
        2 * pretDistSq P w fa fb := by
    dsimp only [S]
    rw [Finset.sum_product]
    unfold pretDistSq
    rw [Finset.mul_sum P _ _]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hinner : ∑ j : Fin 5, (Real.sqrt (w p) * (va p j - vb p j)) ^ 2 =
        w p * ∑ j : Fin 5, (va p j - vb p j) ^ 2 := by
      rw [Finset.mul_sum Finset.univ _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw p hp)]
    rw [hinner, hd p hp]
    ring
  let A : κ × Fin 5 → ℝ := fun x => Real.sqrt (w x.1) * (u₁ x.1 x.2 - u₂ x.1 x.2)
  let B : κ × Fin 5 → ℝ := fun x => Real.sqrt (w x.1) * (u₂ x.1 x.2 - u₃ x.1 x.2)
  have hA : ∑ x ∈ S, A x ^ 2 = 2 * pretDistSq P w f g :=
    hS_eq u₁ u₂ f g fun p hp =>
      hdiff_sq (u₁ p) (u₂ p) (f p) (g p) (hu₁_sq p hp) (hu₂_sq p hp) (hu₁₂ p)
  have hB : ∑ x ∈ S, B x ^ 2 = 2 * pretDistSq P w g h :=
    hS_eq u₂ u₃ g h fun p hp =>
      hdiff_sq (u₂ p) (u₃ p) (g p) (h p) (hu₂_sq p hp) (hu₃_sq p hp) (hu₂₃ p)
  have hAB : ∑ x ∈ S, (A x + B x) ^ 2 = 2 * pretDistSq P w f h := by
    have hsum_AB : ∀ x ∈ S, (A x + B x) ^ 2 =
        (Real.sqrt (w x.1) * (u₁ x.1 x.2 - u₃ x.1 x.2)) ^ 2 := by
      intro x _
      dsimp only [A, B]
      ring
    rw [Finset.sum_congr rfl hsum_AB]
    exact hS_eq u₁ u₃ f h fun p hp =>
      hdiff_sq (u₁ p) (u₃ p) (f p) (h p) (hu₁_sq p hp) (hu₃_sq p hp) (hu₁₃ p)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S A B
  have hSA_nn : 0 ≤ ∑ x ∈ S, A x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSB_nn : 0 ≤ ∑ x ∈ S, B x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross : ∑ x ∈ S, A x * B x ≤
      Real.sqrt (∑ x ∈ S, A x ^ 2) * Real.sqrt (∑ x ∈ S, B x ^ 2) := by
    rw [← Real.sqrt_mul hSA_nn]
    exact Real.le_sqrt_of_sq_le hcs
  have hSC_eq : ∑ x ∈ S, (A x + B x) ^ 2 =
      (∑ x ∈ S, A x ^ 2) + (∑ x ∈ S, B x ^ 2) + 2 * ∑ x ∈ S, A x * B x := by
    calc ∑ x ∈ S, (A x + B x) ^ 2
        = ∑ x ∈ S, (A x ^ 2 + B x ^ 2 + 2 * (A x * B x)) :=
            Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x ∈ S, A x ^ 2) + (∑ x ∈ S, B x ^ 2) + 2 * ∑ x ∈ S, A x * B x := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum S _ _]
  have hSC_le : ∑ x ∈ S, (A x + B x) ^ 2 ≤
      (Real.sqrt (∑ x ∈ S, A x ^ 2) + Real.sqrt (∑ x ∈ S, B x ^ 2)) ^ 2 := by
    have hsqA : Real.sqrt (∑ x ∈ S, A x ^ 2) ^ 2 = ∑ x ∈ S, A x ^ 2 := Real.sq_sqrt hSA_nn
    have hsqB : Real.sqrt (∑ x ∈ S, B x ^ 2) ^ 2 = ∑ x ∈ S, B x ^ 2 := Real.sq_sqrt hSB_nn
    nlinarith
  have hsqrtA : Real.sqrt (∑ x ∈ S, A x ^ 2) = Real.sqrt 2 * pretDist P w f g := by
    rw [hA, Real.sqrt_mul (by norm_num)]
    rfl
  have hsqrtB : Real.sqrt (∑ x ∈ S, B x ^ 2) = Real.sqrt 2 * pretDist P w g h := by
    rw [hB, Real.sqrt_mul (by norm_num)]
    rfl
  have htwo_sq : 2 * pretDistSq P w f h ≤ 2 * (pretDist P w f g + pretDist P w g h) ^ 2 := by
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc 2 * pretDistSq P w f h
        = ∑ x ∈ S, (A x + B x) ^ 2 := hAB.symm
      _ ≤ (Real.sqrt (∑ x ∈ S, A x ^ 2) + Real.sqrt (∑ x ∈ S, B x ^ 2)) ^ 2 := hSC_le
      _ = (Real.sqrt 2 * pretDist P w f g + Real.sqrt 2 * pretDist P w g h) ^ 2 := by
            rw [hsqrtA, hsqrtB]
      _ = Real.sqrt 2 ^ 2 * (pretDist P w f g + pretDist P w g h) ^ 2 := by ring
      _ = 2 * (pretDist P w f g + pretDist P w g h) ^ 2 := by rw [hsqrt2]
  exact (Real.sqrt_le_left (add_nonneg (pretDist_nonneg P w f g) (pretDist_nonneg P w g h))).mpr
    (by linarith)

/-! ## 3. Right-invariance and pairwise repulsion -/

/-- Unitary right-multiplication invariance for `pretDistSq`. -/
theorem pretDistSq_mul_right {κ : Type*} (P : Finset κ) (w : κ → ℝ) (f g β : κ → ℂ)
    (hβ : ∀ p ∈ P, ‖β p‖ = 1) :
    pretDistSq P w (f * β) (g * β) = pretDistSq P w f g := by
  unfold pretDistSq
  refine Finset.sum_congr rfl fun p hp => ?_
  have hβ_mul : β p * starRingEnd ℂ (β p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ p hp]
    simp
  have hre : ((f * β) p * starRingEnd ℂ ((g * β) p)).re = (f p * starRingEnd ℂ (g p)).re := by
    calc ((f * β) p * starRingEnd ℂ ((g * β) p)).re
        = (f p * β p * (starRingEnd ℂ (g p) * starRingEnd ℂ (β p))).re := by
            simp only [Pi.mul_apply, map_mul]
      _ = (f p * starRingEnd ℂ (g p) * (β p * starRingEnd ℂ (β p))).re := by
            congr 1
            ring
      _ = (f p * starRingEnd ℂ (g p)).re := by
            rw [hβ_mul, mul_one]
  rw [hre]

/-- Unitary right-multiplication invariance for `pretDist`. -/
theorem pretDist_mul_right {κ : Type*} (P : Finset κ) (w : κ → ℝ) (f g β : κ → ℂ)
    (hβ : ∀ p ∈ P, ‖β p‖ = 1) :
    pretDist P w (f * β) (g * β) = pretDist P w f g := by
  unfold pretDist
  rw [pretDistSq_mul_right P w f g β hβ]

/-- Pairwise pretentious repulsion: if `α₁ * β` and `α₂ * β` are both within `Δ` of `g`,
then `α₁` and `α₂` are within `2 * Δ` of each other. -/
theorem pret_repulsion_pair {κ : Type*} (P : Finset κ) (w : κ → ℝ)
    (α₁ α₂ β g : κ → ℂ) (Δ : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hα₁ : ∀ p ∈ P, ‖α₁ p‖ ≤ 1)
    (hα₂ : ∀ p ∈ P, ‖α₂ p‖ ≤ 1)
    (hβ : ∀ p ∈ P, ‖β p‖ = 1)
    (hg : ∀ p ∈ P, ‖g p‖ ≤ 1)
    (h₁ : pretDist P w (α₁ * β) g ≤ Δ)
    (h₂ : pretDist P w (α₂ * β) g ≤ Δ) :
    pretDist P w α₁ α₂ ≤ 2 * Δ := by
  have h1' : ∀ p ∈ P, ‖(α₁ * β) p‖ ≤ 1 := fun p hp => by
    simp only [Pi.mul_apply, Complex.norm_mul, hβ p hp, mul_one]
    exact hα₁ p hp
  have h2' : ∀ p ∈ P, ‖(α₂ * β) p‖ ≤ 1 := fun p hp => by
    simp only [Pi.mul_apply, Complex.norm_mul, hβ p hp, mul_one]
    exact hα₂ p hp
  have htri := pretDist_triangle P w (α₁ * β) g (α₂ * β) hw h1' hg h2'
  rw [pretDist_mul_right P w α₁ α₂ β hβ, pretDist_symm P w g (α₂ * β)] at htri
  linarith

/-! ## 4. Bilinear pretentious-pair counting bound -/

/-- Pairs `(i, j) ∈ I ×ˢ J` with `pretDist P w (α i * β j) g ≤ Δ`. -/
noncomputable def pretPairs {ι γ κ : Type*} (I : Finset ι) (J : Finset γ)
    (P : Finset κ) (w : κ → ℝ) (α : ι → κ → ℂ) (β : γ → κ → ℂ) (g : κ → ℂ)
    (Δ : ℝ) : Finset (ι × γ) :=
  (I ×ˢ J).filter (fun ij => pretDist P w (α ij.1 * β ij.2) g ≤ Δ)

/-- Close pairs `(i₁, i₂) ∈ I ×ˢ I` with `pretDist P w (α i₁) (α i₂) ≤ δ`. -/
noncomputable def closePairs {ι κ : Type*} (I : Finset ι)
    (P : Finset κ) (w : κ → ℝ) (α : ι → κ → ℂ) (δ : ℝ) : Finset (ι × ι) :=
  (I ×ˢ I).filter (fun ii => pretDist P w (α ii.1) (α ii.2) ≤ δ)

/-- Each fiber of `pretPairs` over `j ∈ J` has squared cardinality at most `(closePairs I P w α (2 * Δ)).card`. -/
theorem pretPairs_fiber_sq_le_closePairs {ι γ κ : Type*}
    (I : Finset ι) (J : Finset γ) (P : Finset κ) (w : κ → ℝ)
    (α : ι → κ → ℂ) (β : γ → κ → ℂ) (g : κ → ℂ) (Δ : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hα : ∀ i ∈ I, ∀ p ∈ P, ‖α i p‖ ≤ 1)
    (hβ : ∀ j ∈ J, ∀ p ∈ P, ‖β j p‖ = 1)
    (hg : ∀ p ∈ P, ‖g p‖ ≤ 1)
    (j : γ) (hj : j ∈ J) :
    (I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)).card ^ 2 ≤
      (closePairs I P w α (2 * Δ)).card := by
  let F := I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)
  have hsub : F ×ˢ F ⊆ closePairs I P w α (2 * Δ) := by
    intro ⟨i₁, i₂⟩ hij
    rw [Finset.mem_product] at hij
    have hi₁ := Finset.mem_filter.mp hij.1
    have hi₂ := Finset.mem_filter.mp hij.2
    have hi₁_mem : (i₁, j) ∈ pretPairs I J P w α β g Δ := hi₁.2
    have hi₂_mem : (i₂, j) ∈ pretPairs I J P w α β g Δ := hi₂.2
    unfold pretPairs at hi₁_mem hi₂_mem
    have h₁ : pretDist P w (α i₁ * β j) g ≤ Δ := (Finset.mem_filter.mp hi₁_mem).2
    have h₂ : pretDist P w (α i₂ * β j) g ≤ Δ := (Finset.mem_filter.mp hi₂_mem).2
    have hrep := pret_repulsion_pair P w (α i₁) (α i₂) (β j) g Δ hw
      (hα i₁ hi₁.1) (hα i₂ hi₂.1) (hβ j hj) hg h₁ h₂
    unfold closePairs
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi₁.1, hi₂.1⟩, hrep⟩
  calc F.card ^ 2 = F.card * F.card := sq F.card
    _ = (F ×ˢ F).card := (Finset.card_product F F).symm
    _ ≤ (closePairs I P w α (2 * Δ)).card := Finset.card_le_card hsub

/-- Global Cauchy–Schwarz bound on `pretPairs`:
`(pretPairs I J P w α β g Δ).card ^ 2 ≤ J.card ^ 2 * (closePairs I P w α (2 * Δ)).card`. -/
theorem pretPairs_card_sq_le_alpha {ι γ κ : Type*}
    (I : Finset ι) (J : Finset γ) (P : Finset κ) (w : κ → ℝ)
    (α : ι → κ → ℂ) (β : γ → κ → ℂ) (g : κ → ℂ) (Δ : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hα : ∀ i ∈ I, ∀ p ∈ P, ‖α i p‖ ≤ 1)
    (hβ : ∀ j ∈ J, ∀ p ∈ P, ‖β j p‖ = 1)
    (hg : ∀ p ∈ P, ‖g p‖ ≤ 1) :
    (pretPairs I J P w α β g Δ).card ^ 2 ≤
      J.card ^ 2 * (closePairs I P w α (2 * Δ)).card := by
  have hcard : (pretPairs I J P w α β g Δ).card =
      ∑ j ∈ J, (I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)).card := by
    have h1 : (pretPairs I J P w α β g Δ).card =
        ∑ ij ∈ I ×ˢ J, if pretDist P w (α ij.1 * β ij.2) g ≤ Δ then 1 else 0 := by
      unfold pretPairs
      exact (Finset.sum_boole (R := ℕ) _ (I ×ˢ J)).symm
    rw [h1, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiff : (pretDist P w (α i * β j) g ≤ Δ) ↔
        (i, j) ∈ pretPairs I J P w α β g Δ := by
      unfold pretPairs
      simp only [Finset.mem_filter, Finset.mem_product, hi, hj, true_and]
    simp only [hiff]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℕ))
    (fun j => (I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)).card)
  simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one] at hcs
  have hsum_le :
      ∑ j ∈ J, (I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)).card ^ 2 ≤
        J.card * (closePairs I P w α (2 * Δ)).card := by
    calc ∑ j ∈ J, (I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)).card ^ 2
        ≤ ∑ _j ∈ J, (closePairs I P w α (2 * Δ)).card :=
            Finset.sum_le_sum fun j hj =>
              pretPairs_fiber_sq_le_closePairs I J P w α β g Δ hw hα hβ hg j hj
      _ = J.card * (closePairs I P w α (2 * Δ)).card := by
            rw [Finset.sum_const, smul_eq_mul]
  calc (pretPairs I J P w α β g Δ).card ^ 2
      = (∑ j ∈ J, (I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)).card) ^ 2 := by
          rw [hcard]
    _ ≤ J.card *
          ∑ j ∈ J, (I.filter (fun i => (i, j) ∈ pretPairs I J P w α β g Δ)).card ^ 2 := hcs
    _ ≤ J.card * (J.card * (closePairs I P w α (2 * Δ)).card) :=
          Nat.mul_le_mul_left J.card hsum_le
    _ = J.card ^ 2 * (closePairs I P w α (2 * Δ)).card := by ring

/-! ## 5. Angle separation and filtered characters -/

/-- Quadratic lower bound `8 * η^2 ≤ 1 - Re(z)` for unit complex numbers separated from `1`
by normalized angle `η ≤ |arg z| / (2 * π)`. -/
theorem angle_sep_one_sub_re {z : ℂ} {η : ℝ}
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 2) (hz : ‖z‖ = 1)
    (harg : η ≤ |Complex.arg z| / (2 * Real.pi)) :
    8 * η ^ 2 ≤ 1 - z.re := by
  have _ := hη_le
  have hre : z.re = Real.cos (Complex.arg z) := by
    simpa [hz] using (Complex.norm_mul_cos_arg z).symm
  have hcos : Real.cos (Complex.arg z) ≤ 1 - 2 / Real.pi ^ 2 * (Complex.arg z) ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi z)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hle_abs : 2 * Real.pi * η ≤ |Complex.arg z| := by
    have hmul := (le_div_iff₀ h2pi_pos).mp harg
    rw [mul_comm η (2 * Real.pi)] at hmul
    exact hmul
  have hsq : (2 * Real.pi * η) ^ 2 ≤ (Complex.arg z) ^ 2 := by
    rw [← sq_abs (Complex.arg z)]
    exact pow_le_pow_left₀ (by positivity) hle_abs 2
  have hmul : 2 / Real.pi ^ 2 * (2 * Real.pi * η) ^ 2 ≤ 2 / Real.pi ^ 2 * (Complex.arg z) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hid : 2 / Real.pi ^ 2 * (2 * Real.pi * η) ^ 2 = 8 * η ^ 2 := by
    have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
    field_simp
    ring
  linarith

/-- Lower bound on `pretDist P w χ 1` for a unit character `χ` whose argument on `P`
is bounded away from `0` by `2 * π * η`. -/
theorem filtered_char_pretDist_one_lb {κ : Type*} (P : Finset κ) (w : κ → ℝ)
    (χ : κ → ℂ) (η : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 2)
    (hχ_norm : ∀ p ∈ P, ‖χ p‖ = 1)
    (hχ_arg : ∀ p ∈ P, η ≤ |Complex.arg (χ p)| / (2 * Real.pi)) :
    2 * Real.sqrt 2 * η * Real.sqrt (∑ p ∈ P, w p) ≤ pretDist P w χ (fun _ => 1) := by
  have hsum_lb : 8 * η ^ 2 * (∑ p ∈ P, w p) ≤ pretDistSq P w χ (fun _ => 1) := by
    unfold pretDistSq
    rw [Finset.mul_sum P _ _]
    refine Finset.sum_le_sum fun p hp => ?_
    have hsep := angle_sep_one_sub_re hη_nn hη_le (hχ_norm p hp) (hχ_arg p hp)
    have hre : (χ p * starRingEnd ℂ (1 : ℂ)).re = (χ p).re := by simp
    rw [hre, mul_comm (8 * η ^ 2) (w p)]
    exact mul_le_mul_of_nonneg_left hsep (hw p hp)
  unfold pretDist
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : (2 * Real.sqrt 2 * η * Real.sqrt (∑ p ∈ P, w p)) ^ 2 =
      8 * η ^ 2 * (∑ p ∈ P, w p) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hw_sum : Real.sqrt (∑ p ∈ P, w p) ^ 2 = ∑ p ∈ P, w p :=
      Real.sq_sqrt (Finset.sum_nonneg hw)
    calc (2 * Real.sqrt 2 * η * Real.sqrt (∑ p ∈ P, w p)) ^ 2
        = 4 * Real.sqrt 2 ^ 2 * η ^ 2 * Real.sqrt (∑ p ∈ P, w p) ^ 2 := by ring
      _ = 4 * 2 * η ^ 2 * (∑ p ∈ P, w p) := by rw [h2, hw_sum]
      _ = 8 * η ^ 2 * (∑ p ∈ P, w p) := by ring
  rw [hsq]
  exact hsum_lb

/-- Repulsion of a filtered character `χ` from any 1-bounded model `g` aligned with `1`
(`pretDist P w g 1 ≤ δ`). -/
theorem filtered_char_vs_aligned_model {κ : Type*} (P : Finset κ) (w : κ → ℝ)
    (χ g : κ → ℂ) (η δ : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 2)
    (hχ_norm : ∀ p ∈ P, ‖χ p‖ = 1)
    (hχ_arg : ∀ p ∈ P, η ≤ |Complex.arg (χ p)| / (2 * Real.pi))
    (hg_norm : ∀ p ∈ P, ‖g p‖ ≤ 1)
    (hg_align : pretDist P w g (fun _ => 1) ≤ δ) :
    2 * Real.sqrt 2 * η * Real.sqrt (∑ p ∈ P, w p) - δ ≤ pretDist P w χ g := by
  have hlb := filtered_char_pretDist_one_lb P w χ η hw hη_nn hη_le hχ_norm hχ_arg
  have htri := pretDist_triangle P w χ g (fun _ => 1) hw
    (fun p hp => (hχ_norm p hp).le) hg_norm (fun _ _ => by simp)
  linarith

#print axioms pretDistSq_nonneg
#print axioms pretDist_nonneg
#print axioms pretDistSq_symm
#print axioms pretDist_symm
#print axioms pretDistSq_eq_half_sq_of_norm_one
#print axioms pretDist_triangle
#print axioms pretDistSq_mul_right
#print axioms pretDist_mul_right
#print axioms pret_repulsion_pair
#print axioms pretPairs_fiber_sq_le_closePairs
#print axioms pretPairs_card_sq_le_alpha
#print axioms angle_sep_one_sub_re
#print axioms filtered_char_pretDist_one_lb
#print axioms filtered_char_vs_aligned_model

end TwinPrimes.BoundedGapSieve.K11PretentiousRepulsion
