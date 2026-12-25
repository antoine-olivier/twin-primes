import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Optimality and Families for the Conjugate M2 Bilateral Form

Formalizes the optimality of the `5/9` conjugate barrier on `D_t^2`, its extension
to ramp weights and `[5/9, 1]` interpolation with `U_2`, and the cubic three-mark
family on the nine nonnegative pair classes `(N, PC2, C2P, C2C2, PC3, C3P, C2C3, C3C2, C3C3)`:

1. **Cell and multiband `5/9` optimality**:
   - `conjugate_five_ninths_cell_optimal`: on a pure `(C_3, C_3)` cell (`N = 0, S_0 = 1,
     S_1 = 6, S_2 = 9`), `N ≥ α * S_2 - (S_1 - S_0)` forces `α ≤ 5/9`.
   - `conjugate_five_ninths_multiband_optimal`: for any convex combination `c` of bands
     satisfying `∑ c_k (1 - U_k) ≤ 0` and `∑ c_k ((1 - 3 U_k)^2 - 9 W_k^2) ≤ 0`,
     necessarily `∑ c_k ((1 - U_k)^2 - W_k^2) ≤ -4/9`.
2. **Hinge and logarithmic ramp weights**:
   - `hinge_weight_c3_ge_two`: for `1/3 < c` and `a₁ + a₂ + a₃ = 1`, the hinge weight
     `w(a) = max 0 (2(c - a)/(3c - 1))` sums to at least `2` on `C_3`.
   - `conjugate_ramp_c3_eq_two` and `conjugate_ramp_bilateral_le_N`: the logarithmic ramp
     `a(α) = (1 - 2t - α)/(1 - 3t)` (`t < 1/3`) sums to exactly `2` on `C_3`, and
     `[Ψ, Ψ] - [Σ̃, Σ̃] ≤ N` holds pointwise for all `a, b ≥ 0`.
3. **Interpolation `γ ∈ [5/9, 1]` with `U_2` and the cubic three-mark triangle**:
   - `bilateral_gamma_U2_le_N` and `bilateral_gamma_one_le_N`: for `5/9 ≤ γ ≤ 1`,
     `S_0 - S_1 + γ S_2 - ((9γ - 5)/6) U_2 ≤ N` with zero `[C_3, C_3]` term.
   - `cubic_three_mark_family_le_N` and vertices A `(0, 2/9)`, B `(1/3, 1/3)`, C `(2/3, 2/3)`:
     for `0 ≤ α ≤ 2/3`, `α ≤ β`, `(2 + 3α)/9 ≤ β`,
     `S_0 - S_1 + S_2 + α U_2 - β S_{2,1} ≤ N`.

Scope: pure real algebraic identities and inequalities; zero analytic hypotheses,
`0 sorry`, `0 native_decide`, standard axioms only.

@domain ParityBarriers
@role optimality-and-families
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Algebra.BigOperators.Ring.Finset, Mathlib.Data.Fintype.BigOperators, Mathlib.Tactic
@provides rampWeight, rampSigma, conjugate_five_ninths_cell_optimal, conjugate_five_ninths_multiband_optimal, hinge_weight_c3_ge_two, conjugate_ramp_c3_eq_two, conjugate_ramp_bilateral_identity, conjugate_ramp_bilateral_le_N, bilateral_gamma_U2_le_N, bilateral_gamma_one_le_N, cubic_three_mark_family_le_N, cubic_vertex_A_le_N, cubic_vertex_B_le_N, cubic_vertex_C_le_N
@combines-with TwinPrimes.ParityBarriers.ConjugateBilateral, TwinPrimes.ParityBarriers.ParityObstruction
-/

open scoped BigOperators

namespace TwinPrimes.ParityBarriers.BilateralConjugateOpt

/-- Logarithmic ramp weight `a(α) = (1 - 2t - α) / (1 - 3t)` for parameter `t < 1/3`. -/
noncomputable def rampWeight (t α : ℝ) : ℝ :=
  (1 - 2 * t - α) / (1 - 3 * t)

/-- Ramp-weighted conjugate observable `Σ̃ = a C_2 + 2 C_3` on `D_t`. -/
def rampSigma (a C2 C3 : ℝ) : ℝ :=
  a * C2 + 2 * C3

/-! ### 1. Optimality of `5/9` on a `(C_3, C_3)` cell and across convex bands -/

/-- On a pure `(C_3, C_3)` cell (`N = 0, S_0 = 1, S_1 = 6, S_2 = 9`), any lower bound
`N ≥ α * S_2 - (S_1 - S_0)` forces `α ≤ 5/9`. -/
theorem conjugate_five_ninths_cell_optimal (α : ℝ) :
    let N : ℝ := 0
    let S0 : ℝ := 1
    let S1 : ℝ := 6
    let S2 : ℝ := 9
    N ≥ α * S2 - (S1 - S0) → α ≤ 5 / 9 := by
  dsimp only
  intro h
  linarith

/-- Multiband optimality of `5/9`: for any convex combination `c : Fin n → ℝ`,
if `∑ c_k (1 - U_k) ≤ 0` and `∑ c_k ((1 - 3 U_k)^2 - 9 W_k^2) ≤ 0`, then
`∑ c_k ((1 - U_k)^2 - W_k^2) ≤ -4/9`. -/
theorem conjugate_five_ninths_multiband_optimal {n : ℕ}
    (c U W : Fin n → ℝ)
    (_hc_nonneg : ∀ k : Fin n, 0 ≤ c k)
    (hc_sum : (∑ k : Fin n, c k) = 1)
    (h_lin : (∑ k : Fin n, c k * (1 - U k)) ≤ 0)
    (h_quad : (∑ k : Fin n, c k * ((1 - 3 * U k) ^ 2 - 9 * (W k) ^ 2)) ≤ 0) :
    (∑ k : Fin n, c k * ((1 - U k) ^ 2 - (W k) ^ 2)) ≤ -(4 / 9 : ℝ) := by
  have hid :
      9 * (∑ k : Fin n, c k * ((1 - U k) ^ 2 - (W k) ^ 2)) =
        (∑ k : Fin n, c k * ((1 - 3 * U k) ^ 2 - 9 * (W k) ^ 2))
        + 12 * (∑ k : Fin n, c k * (1 - U k))
        - 4 * (∑ k : Fin n, c k) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hc_sum] at hid
  linarith

/-! ### 2. Hinge weight and logarithmic ramp form `[Ψ, Ψ] - [Σ̃, Σ̃] ≤ N` -/

/-- Hinge weight lower bound on `C_3`: for `1/3 < c` and `a₁ + a₂ + a₃ = 1`,
the truncated linear hinge `w(a) = max 0 (2(c - a)/(3c - 1))` satisfies
`2 ≤ w(a₁) + w(a₂) + w(a₃)`. -/
theorem hinge_weight_c3_ge_two (c a₁ a₂ a₃ : ℝ)
    (hc : 1 / 3 < c) (hsum : a₁ + a₂ + a₃ = 1) :
    let w : ℝ → ℝ := fun a => max 0 (2 * (c - a) / (3 * c - 1))
    2 ≤ w a₁ + w a₂ + w a₃ := by
  intro w
  have hden : 0 < 3 * c - 1 := by linarith
  have h1 : 2 * (c - a₁) / (3 * c - 1) ≤ w a₁ := le_max_right _ _
  have h2 : 2 * (c - a₂) / (3 * c - 1) ≤ w a₂ := le_max_right _ _
  have h3 : 2 * (c - a₃) / (3 * c - 1) ≤ w a₃ := le_max_right _ _
  have hsum_rhs :
      2 * (c - a₁) / (3 * c - 1) + 2 * (c - a₂) / (3 * c - 1) +
        2 * (c - a₃) / (3 * c - 1) = 2 := by
    rw [← add_div, ← add_div, div_eq_iff hden.ne']
    linarith
  linarith

/-- On `C_3` (`α₁ + α₂ + α₃ = 1`), the logarithmic ramp `a(α) = (1 - 2t - α)/(1 - 3t)`
sums to `2` for every `t < 1/3`. -/
theorem conjugate_ramp_c3_eq_two (t α₁ α₂ α₃ : ℝ)
    (ht : t < 1 / 3) (hsum : α₁ + α₂ + α₃ = 1) :
    rampWeight t α₁ + rampWeight t α₂ + rampWeight t α₃ = 2 := by
  unfold rampWeight
  have hden : 1 - 3 * t ≠ 0 := by linarith
  rw [← add_div, ← add_div, div_eq_iff hden]
  linarith

/-- Exact pointwise expansion of `[Ψ, Ψ] - [Σ̃, Σ̃]` with ramp weights `a, b` on `C_2`:
the `[C_3, C_3]` term `4 C_3 C_3' - 4 C_3 C_3'` vanishes identically. -/
theorem conjugate_ramp_bilateral_identity (P C2 C3 P' C2' C3' a b : ℝ) :
    (P - 2 * C3) * (P' - 2 * C3') - rampSigma a C2 C3 * rampSigma b C2' C3' =
      P * P' - a * b * (C2 * C2') - 2 * (P * C3' + C3 * P')
      - 2 * (a * C2 * C3' + b * C3 * C2') := by
  unfold rampSigma
  ring

/-- Pointwise ramp inequality `[Ψ, Ψ] - [Σ̃, Σ̃] ≤ N` (`N = P * P'`) for all
nonnegative weights `P, C2, C3, P', C2', C3' ≥ 0` and ramp coefficients `a, b ≥ 0`. -/
theorem conjugate_ramp_bilateral_le_N
    {P C2 C3 P' C2' C3' a b : ℝ}
    (hP : 0 ≤ P) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hP' : 0 ≤ P') (hC2' : 0 ≤ C2') (hC3' : 0 ≤ C3')
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (P - 2 * C3) * (P' - 2 * C3') - rampSigma a C2 C3 * rampSigma b C2' C3' ≤ P * P' := by
  rw [conjugate_ramp_bilateral_identity]
  have h1 : 0 ≤ a * b * (C2 * C2') := mul_nonneg (mul_nonneg ha hb) (mul_nonneg hC2 hC2')
  have h2 : 0 ≤ P * C3' := mul_nonneg hP hC3'
  have h3 : 0 ≤ C3 * P' := mul_nonneg hC3 hP'
  have h4 : 0 ≤ a * C2 * C3' := mul_nonneg (mul_nonneg ha hC2) hC3'
  have h5 : 0 ≤ b * C3 * C2' := mul_nonneg (mul_nonneg hb hC3) hC2'
  linarith

/-! ### 3. `γ ∈ [5/9, 1]` interpolation with `U_2` and the cubic three-mark family -/

/-- Bilateral `γ`-interpolation with `U_2 = 3 (M_{3,L} + M_{3,R})` on the nine pair
masses of `D_t^2`: for all `5/9 ≤ γ ≤ 1`,
`S_0 - S_1 + γ S_2 - ((9γ - 5)/6) U_2 ≤ N`, with identically zero `[C_3, C_3]` term. -/
theorem bilateral_gamma_U2_le_N
    (γ N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (hγ_lo : 5 / 9 ≤ γ) (hγ_hi : γ ≤ 1)
    (hC2C2 : 0 ≤ C2C2) (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    let S2 := C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3
    let M3L := C3P + C3C2 + C3C3
    let M3R := PC3 + C2C3 + C3C3
    let U2 := 3 * (M3L + M3R)
    S0 - S1 + γ * S2 - ((9 * γ - 5) / 6) * U2 ≤ N := by
  dsimp only
  have hid :
      (N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3)
      - (PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3)
      + γ * (C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3)
      - ((9 * γ - 5) / 6) * (3 * ((C3P + C3C2 + C3C3) + (PC3 + C2C3 + C3C3))) =
        N - (1 - γ) * C2C2 - ((9 * γ - 1) / 2) * (PC3 + C3P)
        - ((3 * γ + 1) / 2) * (C2C3 + C3C2) := by
    ring
  rw [hid]
  have h1 : 0 ≤ (1 - γ) * C2C2 := mul_nonneg (by linarith) hC2C2
  have h2 : 0 ≤ ((9 * γ - 1) / 2) * (PC3 + C3P) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ ((3 * γ + 1) / 2) * (C2C3 + C3C2) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Endpoint `γ = 1`: `S_0 - S_1 + S_2 - 2 (M_{3,L} + M_{3,R}) ≤ N` (independent of
`C2C2` and `C3C3`). -/
theorem bilateral_gamma_one_le_N
    (N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    let S2 := C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3
    let M3L := C3P + C3C2 + C3C3
    let M3R := PC3 + C2C3 + C3C3
    S0 - S1 + S2 - 2 * (M3L + M3R) ≤ N := by
  dsimp only
  linarith

/-- Cubic three-mark family on `D_t^2`: for `0 ≤ α ≤ 2/3`, `α ≤ β`, and
`(2 + 3α)/9 ≤ β`, `S_0 - S_1 + S_2 + α U_2 - β S_{2,1} ≤ N`. -/
theorem cubic_three_mark_family_le_N
    (α β N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (_hα_lo : 0 ≤ α) (hα_hi : α ≤ 2 / 3)
    (hαβ : α ≤ β) (hβ_lo : (2 + 3 * α) / 9 ≤ β)
    (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) (hC3C3 : 0 ≤ C3C3) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    let S2 := C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3
    let M3L := C3P + C3C2 + C3C3
    let M3R := PC3 + C2C3 + C3C3
    let U2 := 3 * (M3L + M3R)
    let S21 := 3 * C2C3 + 3 * C3C2 + 18 * C3C3
    S0 - S1 + S2 + α * U2 - β * S21 ≤ N := by
  dsimp only
  have hid :
      (N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3)
      - (PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3)
      + (C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3)
      + α * (3 * ((C3P + C3C2 + C3C3) + (PC3 + C2C3 + C3C3)))
      - β * (3 * C2C3 + 3 * C3C2 + 18 * C3C3) =
        N - (2 - 3 * α) * (PC3 + C3P) - 3 * (β - α) * (C2C3 + C3C2)
        - (18 * β - 6 * α - 4) * C3C3 := by
    ring
  rw [hid]
  have h1 : 0 ≤ (2 - 3 * α) * (PC3 + C3P) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 3 * (β - α) * (C2C3 + C3C2) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (18 * β - 6 * α - 4) * C3C3 := mul_nonneg (by linarith) hC3C3
  linarith

/-- Vertex A `(α = 0, β = 2/9)` of the cubic three-mark triangle:
`S_0 - S_1 + S_2 - (2/9) S_{2,1} ≤ N`. -/
theorem cubic_vertex_A_le_N
    (N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) (hC3C3 : 0 ≤ C3C3) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    let S2 := C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3
    let S21 := 3 * C2C3 + 3 * C3C2 + 18 * C3C3
    S0 - S1 + S2 - (2 / 9 : ℝ) * S21 ≤ N := by
  have h := cubic_three_mark_family_le_N 0 (2 / 9) N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPC3 hC3P hC2C3 hC3C2 hC3C3
  dsimp only at h ⊢
  linarith

/-- Vertex B `(α = 1/3, β = 1/3)` of the cubic three-mark triangle:
`S_0 - S_1 + S_2 + (1/3) U_2 - (1/3) S_{2,1} ≤ N` (both `[C_2, C_3]` and `[C_3, C_3]` cancel). -/
theorem cubic_vertex_B_le_N
    (N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) (hC3C3 : 0 ≤ C3C3) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    let S2 := C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3
    let M3L := C3P + C3C2 + C3C3
    let M3R := PC3 + C2C3 + C3C3
    let U2 := 3 * (M3L + M3R)
    let S21 := 3 * C2C3 + 3 * C3C2 + 18 * C3C3
    S0 - S1 + S2 + (1 / 3 : ℝ) * U2 - (1 / 3 : ℝ) * S21 ≤ N :=
  cubic_three_mark_family_le_N (1 / 3) (1 / 3) N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPC3 hC3P hC2C3 hC3C2 hC3C3

/-- Vertex C `(α = 2/3, β = 2/3)` of the cubic three-mark triangle:
`S_0 - S_1 + S_2 + (2/3) U_2 - (2/3) S_{2,1} ≤ N` (`[P, C_3]` and `[C_2, C_3]` both cancel). -/
theorem cubic_vertex_C_le_N
    (N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) (hC3C3 : 0 ≤ C3C3) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    let S2 := C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3
    let M3L := C3P + C3C2 + C3C3
    let M3R := PC3 + C2C3 + C3C3
    let U2 := 3 * (M3L + M3R)
    let S21 := 3 * C2C3 + 3 * C3C2 + 18 * C3C3
    S0 - S1 + S2 + (2 / 3 : ℝ) * U2 - (2 / 3 : ℝ) * S21 ≤ N :=
  cubic_three_mark_family_le_N (2 / 3) (2 / 3) N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPC3 hC3P hC2C3 hC3C2 hC3C3

#print axioms conjugate_five_ninths_cell_optimal
#print axioms conjugate_five_ninths_multiband_optimal
#print axioms hinge_weight_c3_ge_two
#print axioms conjugate_ramp_c3_eq_two
#print axioms conjugate_ramp_bilateral_identity
#print axioms conjugate_ramp_bilateral_le_N
#print axioms bilateral_gamma_U2_le_N
#print axioms bilateral_gamma_one_le_N
#print axioms cubic_three_mark_family_le_N
#print axioms cubic_vertex_A_le_N
#print axioms cubic_vertex_B_le_N
#print axioms cubic_vertex_C_le_N

end TwinPrimes.ParityBarriers.BilateralConjugateOpt
