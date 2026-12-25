import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import TwinPrimes.BoundedGapSieve.K11DoubleInversion
import TwinPrimes.BoundedGapSieve.K11RectangularObstruction

/-!
# Mode Spectral Factorization and Coupled Double-Inversion Bridge

Formalizes the finite spectral mode decomposition, tail truncation bounds,
bilinear multiplicative mode factorization, and bridges to both
`K11RectangularObstruction.rectSum` and `K11DoubleInversion.H`:

1. **Spectral decomposition & truncation bounds**:
   - `spectralSum`: `∑ j ∈ J₀, q j * S j I J`.
   - `spectral_decomp_split`: exact split `Jcal \ J₀` for `J₀ ⊆ Jcal`.
   - `truncation_linf_bound`: `L^1 - L^∞` bound
     `‖S_tot I J - spectralSum J₀ q S I J‖ ≤ (∑ j ∈ Jcal \ J₀, ‖q j‖) * (Jcal \ J₀).sup' hne (fun j => ‖S j I J‖)`.
   - `truncation_cauchy_schwarz`: `L^2` Cauchy–Schwarz bound
     `‖S_tot I J - spectralSum J₀ q S I J‖ ≤ Real.sqrt (∑ j ∈ Jcal \ J₀, ‖q j‖ ^ 2) * Real.sqrt (∑ j ∈ Jcal \ J₀, ‖S j I J‖ ^ 2)`.
2. **Coupled multiplicative modes & bilinear rank-one lift**:
   - `coupledHom (z χ : ℕ →* R) : ℕ →* R` (`n ↦ z n * χ n`).
   - `bilinear_mode_factorization`: exact factorization of
     `∑ u ∈ I, ∑ v ∈ J, a u * b v * z (M u * N v) * χ (M u * N v)`.
   - `rankOneKernel` and `rectSum_mode_lift` bridging to `K11RectangularObstruction.rectSum`.
3. **Double-inversion vanishing for coupled modes**:
   - `H_coupled_eq_zero_of_rp_le`, `H_coupled_eq_zero_of_r_le`,
     `spectral_H_eq_zero_of_rp_le`, `spectral_H_eq_zero_of_r_le`
     lifting `K11DoubleInversion.H_eq_zero_of_rp_le` and `H_eq_zero_of_r_le`
     to `coupledHom z χ` and finite spectral sums thereof.

@domain BoundedGapSieve
@role mode-spectral-factorization
@status proved
@requires K11DoubleInversion, K11RectangularObstruction
@provides spectralSum, spectral_decomp_split, truncation_linf_bound, truncation_cauchy_schwarz, coupledHom, bilinear_mode_factorization, rankOneKernel, rectSum_mode_lift, H_coupled_eq_zero_of_rp_le, H_coupled_eq_zero_of_r_le, spectral_H_eq_zero_of_rp_le, spectral_H_eq_zero_of_r_le
@combines-with K11ProjectionCauchy, K11MobiusVanishing, K11ClippingMargin
-/

namespace TwinPrimes.BoundedGapSieve.K11ModeFactorization

open scoped BigOperators

/-! ## 1. Spectral mode decomposition and truncation bounds -/

/-- Spectral mode sum `∑ j ∈ J₀, q j * S j I J`. -/
def spectralSum {ι α β E : Type*} [AddCommMonoid E] [Mul E]
    (J₀ : Finset ι) (q : ι → E) (S : ι → Finset α → Finset β → E)
    (I : Finset α) (J : Finset β) : E :=
  ∑ j ∈ J₀, q j * S j I J

/-- Exact split of the full spectral sum on `Jcal` into retained modes `J₀ ⊆ Jcal`
and residual tail `Jcal \ J₀`. -/
theorem spectral_decomp_split {ι α β E : Type*} [DecidableEq ι] [AddCommGroup E] [Mul E]
    {J₀ Jcal : Finset ι} (hsub : J₀ ⊆ Jcal)
    (q : ι → E) (S : ι → Finset α → Finset β → E) (I : Finset α) (J : Finset β) :
    spectralSum Jcal q S I J - spectralSum J₀ q S I J =
      spectralSum (Jcal \ J₀) q S I J := by
  unfold spectralSum
  have h := (Finset.sum_sdiff hsub :
    (∑ j ∈ Jcal \ J₀, q j * S j I J) + ∑ j ∈ J₀, q j * S j I J =
      ∑ j ∈ Jcal, q j * S j I J)
  rw [← h]
  exact add_sub_cancel_right _ _

/-- `L^1 - L^∞` tail truncation bound for `S_tot I J = spectralSum Jcal q S I J`. -/
theorem truncation_linf_bound {ι α β E : Type*} [DecidableEq ι] [SeminormedRing E]
    {J₀ Jcal : Finset ι} (hsub : J₀ ⊆ Jcal) (hne : (Jcal \ J₀).Nonempty)
    (S_tot : Finset α → Finset β → E)
    (q : ι → E) (S : ι → Finset α → Finset β → E)
    (I : Finset α) (J : Finset β)
    (hdecomp : S_tot I J = spectralSum Jcal q S I J) :
    ‖S_tot I J - spectralSum J₀ q S I J‖ ≤
      (∑ j ∈ Jcal \ J₀, ‖q j‖) * (Jcal \ J₀).sup' hne (fun j => ‖S j I J‖) := by
  rw [hdecomp, spectral_decomp_split hsub]
  unfold spectralSum
  calc ‖∑ j ∈ Jcal \ J₀, q j * S j I J‖
      ≤ ∑ j ∈ Jcal \ J₀, ‖q j * S j I J‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Jcal \ J₀, ‖q j‖ * ‖S j I J‖ := by
        refine Finset.sum_le_sum fun j _ => norm_mul_le (q j) (S j I J)
    _ ≤ ∑ j ∈ Jcal \ J₀, ‖q j‖ * (Jcal \ J₀).sup' hne (fun k => ‖S k I J‖) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => ‖S k I J‖) hj) (norm_nonneg _)
    _ = (∑ j ∈ Jcal \ J₀, ‖q j‖) * (Jcal \ J₀).sup' hne (fun j => ‖S j I J‖) := by
        rw [← Finset.sum_mul]

/-- `L^2` Cauchy–Schwarz tail truncation bound for `S_tot I J = spectralSum Jcal q S I J`. -/
theorem truncation_cauchy_schwarz {ι α β E : Type*} [DecidableEq ι] [SeminormedRing E]
    {J₀ Jcal : Finset ι} (hsub : J₀ ⊆ Jcal)
    (S_tot : Finset α → Finset β → E)
    (q : ι → E) (S : ι → Finset α → Finset β → E)
    (I : Finset α) (J : Finset β)
    (hdecomp : S_tot I J = spectralSum Jcal q S I J) :
    ‖S_tot I J - spectralSum J₀ q S I J‖ ≤
      Real.sqrt (∑ j ∈ Jcal \ J₀, ‖q j‖ ^ 2) *
        Real.sqrt (∑ j ∈ Jcal \ J₀, ‖S j I J‖ ^ 2) := by
  rw [hdecomp, spectral_decomp_split hsub]
  unfold spectralSum
  have h1 : ‖∑ j ∈ Jcal \ J₀, q j * S j I J‖ ≤ ∑ j ∈ Jcal \ J₀, ‖q j‖ * ‖S j I J‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le (q j) (S j I J))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Jcal \ J₀) (fun j => ‖q j‖) (fun j => ‖S j I J‖)
  have hnn1 : 0 ≤ ∑ j ∈ Jcal \ J₀, ‖q j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ j ∈ Jcal \ J₀, ‖q j‖ * ‖S j I J‖ ≤
      Real.sqrt (∑ j ∈ Jcal \ J₀, ‖q j‖ ^ 2) * Real.sqrt (∑ j ∈ Jcal \ J₀, ‖S j I J‖ ^ 2) := by
    rw [← Real.sqrt_mul hnn1]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

/-! ## 2. Coupled multiplicative modes and rectangular rank-one lift -/

/-- Pointwise product of two multiplicative homomorphisms `z, χ : ℕ →* R`. -/
def coupledHom {R : Type*} [CommMonoid R] (z χ : ℕ →* R) : ℕ →* R where
  toFun n := z n * χ n
  map_one' := by simp
  map_mul' x y := by rw [map_mul, map_mul, mul_mul_mul_comm]

@[simp]
lemma coupledHom_apply {R : Type*} [CommMonoid R] (z χ : ℕ →* R) (n : ℕ) :
    coupledHom z χ n = z n * χ n := rfl

/-- Exact bilinear factorization of a coupled multiplicative mode over `I × J`. -/
theorem bilinear_mode_factorization {α β R : Type*} [CommSemiring R]
    (I : Finset α) (J : Finset β)
    (a : α → R) (b : β → R) (M : α → ℕ) (N : β → ℕ) (z χ : ℕ →* R) :
    ∑ u ∈ I, ∑ v ∈ J, a u * b v * z (M u * N v) * χ (M u * N v) =
      (∑ u ∈ I, a u * z (M u) * χ (M u)) * (∑ v ∈ J, b v * z (N v) * χ (N v)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, map_mul]
  ring

/-- Rank-one separable kernel `(u, v) ↦ f u * g v`. -/
def rankOneKernel {α β R : Type*} [Mul R] (f : α → R) (g : β → R) (u : α) (v : β) : R :=
  f u * g v

/-- Exact factorization of `K11RectangularObstruction.rectSum` on a `rankOneKernel`. -/
theorem rectSum_rankOneKernel {α β : Type*}
    (f : α → ℝ) (g : β → ℝ) (μ : α → ℝ) (γ : β → ℝ)
    (I : Finset α) (J : Finset β) :
    K11RectangularObstruction.rectSum (rankOneKernel f g) μ γ I J =
      (∑ u ∈ I, μ u * f u) * (∑ v ∈ J, γ v * g v) := by
  unfold K11RectangularObstruction.rectSum rankOneKernel
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- Bridge to `K11RectangularObstruction.rectSum`: a real-valued coupled multiplicative mode
kernel lifts to `rectSum` of `rankOneKernel` and factors into the product of row and column sums. -/
theorem rectSum_mode_lift {α β : Type*}
    (μ : α → ℝ) (γ : β → ℝ) (I : Finset α) (J : Finset β)
    (M : α → ℕ) (N : β → ℕ) (z χ : ℕ →* ℝ) :
    K11RectangularObstruction.rectSum (fun u v => coupledHom z χ (M u * N v)) μ γ I J =
      K11RectangularObstruction.rectSum
        (rankOneKernel (fun u => coupledHom z χ (M u)) (fun v => coupledHom z χ (N v)))
        μ γ I J ∧
    K11RectangularObstruction.rectSum
        (rankOneKernel (fun u => coupledHom z χ (M u)) (fun v => coupledHom z χ (N v)))
        μ γ I J =
      (∑ u ∈ I, μ u * z (M u) * χ (M u)) * (∑ v ∈ J, γ v * z (N v) * χ (N v)) := by
  refine ⟨?_, ?_⟩
  · unfold K11RectangularObstruction.rectSum rankOneKernel
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp only
    rw [map_mul]
  · rw [rectSum_rankOneKernel]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      simp only [coupledHom_apply]
      ring
    · refine Finset.sum_congr rfl fun v _ => ?_
      simp only [coupledHom_apply]
      ring

/-! ## 3. Bridge to `K11DoubleInversion.H` -/

/-- Double-inversion vanishing (`r * p ≤ A`) for a coupled multiplicative homomorphism `z * χ`. -/
theorem H_coupled_eq_zero_of_rp_le {R : Type*} [CommRing R]
    (z χ : ℕ →* R) {A B r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hBA : B ≤ A) (hAt : A ^ 2 < r * p * q) (hrp : r * p ≤ A) :
    K11DoubleInversion.H (coupledHom z χ) A B (r * p * q) = 0 :=
  K11DoubleInversion.H_eq_zero_of_rp_le (coupledHom z χ) ht hp hq hpq hBA hAt hrp

/-- Double-inversion vanishing (`r ≤ B` and `A < r * p`) for a coupled homomorphism `z * χ`. -/
theorem H_coupled_eq_zero_of_r_le {R : Type*} [CommRing R]
    (z χ : ℕ →* R) {A B r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hB1 : 1 ≤ B) (hBA : B ^ 2 < A) (hAt : A ^ 2 < r * p * q)
    (hrB : r ≤ B) (hArp : A < r * p) :
    K11DoubleInversion.H (coupledHom z χ) A B (r * p * q) = 0 :=
  K11DoubleInversion.H_eq_zero_of_r_le (coupledHom z χ) ht hp hq hpq hB1 hBA hAt hrB hArp

/-- Spectral mode sum of `K11DoubleInversion.H` vanishes when `r * p ≤ A`. -/
theorem spectral_H_eq_zero_of_rp_le {ι R : Type*} [CommRing R]
    (J₀ : Finset ι) (c : ι → R) (z : ι → ℕ →* R) (χ : ℕ →* R)
    {A B r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hBA : B ≤ A) (hAt : A ^ 2 < r * p * q) (hrp : r * p ≤ A) :
    ∑ j ∈ J₀, c j * K11DoubleInversion.H (coupledHom (z j) χ) A B (r * p * q) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [H_coupled_eq_zero_of_rp_le (z j) χ ht hp hq hpq hBA hAt hrp, mul_zero]

/-- Spectral mode sum of `K11DoubleInversion.H` vanishes when `r ≤ B` and `A < r * p`. -/
theorem spectral_H_eq_zero_of_r_le {ι R : Type*} [CommRing R]
    (J₀ : Finset ι) (c : ι → R) (z : ι → ℕ →* R) (χ : ℕ →* R)
    {A B r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hB1 : 1 ≤ B) (hBA : B ^ 2 < A) (hAt : A ^ 2 < r * p * q)
    (hrB : r ≤ B) (hArp : A < r * p) :
    ∑ j ∈ J₀, c j * K11DoubleInversion.H (coupledHom (z j) χ) A B (r * p * q) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [H_coupled_eq_zero_of_r_le (z j) χ ht hp hq hpq hB1 hBA hAt hrB hArp, mul_zero]

#print axioms spectral_decomp_split
#print axioms truncation_linf_bound
#print axioms truncation_cauchy_schwarz
#print axioms bilinear_mode_factorization
#print axioms rectSum_rankOneKernel
#print axioms rectSum_mode_lift
#print axioms H_coupled_eq_zero_of_rp_le
#print axioms H_coupled_eq_zero_of_r_le
#print axioms spectral_H_eq_zero_of_rp_le
#print axioms spectral_H_eq_zero_of_r_le

end TwinPrimes.BoundedGapSieve.K11ModeFactorization
