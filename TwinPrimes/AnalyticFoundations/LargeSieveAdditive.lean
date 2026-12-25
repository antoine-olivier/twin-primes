import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Additive Large Sieve Inequality (Lot B1 Foundation)

Formalizes the four core analytic pillars of the additive large sieve without `sorry` or custom axioms:
1. `duality_principle`: finite complex matrix operator-norm duality (`‖A‖ ≤ √C → ‖A*‖ ≤ √C`).
2. `gallagher_sobolev`: Gallagher's pointwise Sobolev inequality on `[a, b]` for `C^1` functions `ℝ → ℂ`.
3. `parseval_trigPoly`: Parseval's identity on `[0, 1]` for finite trigonometric polynomials.
4. `additive_large_sieve` & `additive_large_sieve_dual`: Montgomery-Vaughan / Gallagher additive
   large sieve inequality with sharp constant `1 / δ + π * N` for `δ`-separated points modulo `1`.

@domain AnalyticFoundations
@role additive-large-sieve
@status proved
@requires none
@provides duality_principle, gallagher_sobolev, trigPoly, parseval_trigPoly, additive_large_sieve, additive_large_sieve_dual
@combines-with VaughanIdentity, LargeSieveMultiplicative, BombieriVinogradov
-/

namespace TwinPrimes.AnalyticFoundations.LargeSieveAdditive

open scoped BigOperators
open MeasureTheory Set

/-! ## 1. Finite Complex Matrix Duality Principle -/

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']

/-- **Duality Principle**: if a finite complex matrix `A : ι → κ → ℂ` satisfies the operator-norm
bound `∑ i ∈ I, ‖∑ j ∈ J, A i j * x j‖ ^ 2 ≤ C * ∑ j ∈ J, ‖x j‖ ^ 2` for all `x : κ → ℂ`
(with `0 ≤ C`), then its conjugate transpose satisfies the same bound. -/
theorem duality_principle {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (A : ι → κ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ x : κ → ℂ, ∑ i ∈ I, ‖∑ j ∈ J, A i j * x j‖ ^ 2 ≤ C * ∑ j ∈ J, ‖x j‖ ^ 2)
    (y : ι → ℂ) :
    ∑ j ∈ J, ‖∑ i ∈ I, star (A i j) * y i‖ ^ 2 ≤ C * ∑ i ∈ I, ‖y i‖ ^ 2 := by
  let x : κ → ℂ := fun j => ∑ i ∈ I, star (A i j) * y i
  have hS_nonneg : 0 ≤ ∑ j ∈ J, ‖x j‖ ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hy_nonneg : 0 ≤ ∑ i ∈ I, ‖y i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0]
    exact mul_nonneg hC hy_nonneg
  · have h_expand : (∑ j ∈ J, (‖x j‖ ^ 2 : ℂ)) =
        ∑ i ∈ I, y i * star (∑ j ∈ J, A i j * x j) := by
      calc
        (∑ j ∈ J, (‖x j‖ ^ 2 : ℂ))
            = ∑ j ∈ J, x j * star (x j) := by
              refine Finset.sum_congr rfl fun j _ => (mul_star_eq_norm_sq (x j)).symm
        _ = ∑ j ∈ J, (∑ i ∈ I, star (A i j) * y i) * star (x j) := rfl
        _ = ∑ j ∈ J, ∑ i ∈ I, (star (A i j) * y i) * star (x j) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
        _ = ∑ i ∈ I, ∑ j ∈ J, (star (A i j) * y i) * star (x j) := Finset.sum_comm
        _ = ∑ i ∈ I, y i * ∑ j ∈ J, star (A i j) * star (x j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i ∈ I, y i * star (∑ j ∈ J, A i j * x j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              rw [star_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [star_mul, mul_comm]
    have h_re : ∑ j ∈ J, ‖x j‖ ^ 2 =
        ∑ i ∈ I, (y i * star (∑ j ∈ J, A i j * x j)).re := by
      have hre := congrArg Complex.re h_expand
      rw [Complex.re_sum, Complex.re_sum] at hre
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    have h_bound : ∑ j ∈ J, ‖x j‖ ^ 2 ≤
        ∑ i ∈ I, ‖y i‖ * ‖∑ j ∈ J, A i j * x j‖ := by
      rw [h_re]
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        (y i * star (∑ j ∈ J, A i j * x j)).re
            ≤ ‖y i * star (∑ j ∈ J, A i j * x j)‖ := Complex.re_le_norm _
        _ = ‖y i‖ * ‖∑ j ∈ J, A i j * x j‖ := by rw [norm_mul, norm_star]
    have h_cs : (∑ i ∈ I, ‖y i‖ * ‖∑ j ∈ J, A i j * x j‖) ^ 2 ≤
        (∑ i ∈ I, ‖y i‖ ^ 2) * (∑ i ∈ I, ‖∑ j ∈ J, A i j * x j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖y i‖) (fun i => ‖∑ j ∈ J, A i j * x j‖)
    have h_sq : (∑ j ∈ J, ‖x j‖ ^ 2) ^ 2 ≤
        (∑ i ∈ I, ‖y i‖ ^ 2) * (C * ∑ j ∈ J, ‖x j‖ ^ 2) := by
      calc
        (∑ j ∈ J, ‖x j‖ ^ 2) ^ 2
            ≤ (∑ i ∈ I, ‖y i‖ * ‖∑ j ∈ J, A i j * x j‖) ^ 2 :=
              pow_le_pow_left₀ hS_nonneg h_bound 2
        _ ≤ (∑ i ∈ I, ‖y i‖ ^ 2) * (∑ i ∈ I, ‖∑ j ∈ J, A i j * x j‖ ^ 2) := h_cs
        _ ≤ (∑ i ∈ I, ‖y i‖ ^ 2) * (C * ∑ j ∈ J, ‖x j‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hA x) hy_nonneg
    have h_sq' : (∑ j ∈ J, ‖x j‖ ^ 2) * (∑ j ∈ J, ‖x j‖ ^ 2) ≤
        (C * ∑ i ∈ I, ‖y i‖ ^ 2) * (∑ j ∈ J, ‖x j‖ ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_right h_sq' hSpos

/-! ## 2. Gallagher's Sobolev Inequality -/

private lemma hasDerivAt_complex_norm_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (f t * star f').re) t := by
  let u : ℝ → ℝ := fun s => (f s).re
  let v : ℝ → ℝ := fun s => (f s).im
  have hu : HasDerivAt u f'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hv : HasDerivAt v f'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsum : HasDerivAt (fun s => u s * u s + v s * v s)
      ((f'.re * u t + u t * f'.re) + (f'.im * v t + v t * f'.im)) t :=
    (hu.mul hu).add (hv.mul hv)
  have hfun : (fun s => u s * u s + v s * v s) = (fun s => ‖f s‖ ^ 2) := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hval : (f'.re * u t + u t * f'.re) + (f'.im * v t + v t * f'.im) =
      2 * (f t * star f').re := by
    dsimp [u, v]
    simp [Complex.mul_re]
    ring
  rw [hfun, hval] at hsum
  exact hsum

/-- **Gallagher's Sobolev Lemma**: for `f : ℝ → ℂ` of class `C^1` on `[a, b]` with `a < b`,
the midpoint squared norm is bounded by `(1 / (b - a)) * ∫_a^b ‖f t‖^2 dt + ∫_a^b ‖f t‖ * ‖deriv f t‖ dt`. -/
theorem gallagher_sobolev {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hf' : ContinuousOn (deriv f) (Set.Icc a b)) :
    ‖f ((a + b) / 2)‖ ^ 2 ≤
      (1 / (b - a)) * (∫ t in a..b, ‖f t‖ ^ 2) +
        ∫ t in a..b, ‖f t‖ * ‖deriv f t‖ := by
  let x₀ : ℝ := (a + b) / 2
  have hax₀ : a < x₀ := by dsimp [x₀]; linarith
  have hx₀b : x₀ < b := by dsimp [x₀]; linarith
  let g : ℝ → ℝ := fun t => ‖f t‖ ^ 2
  let g' : ℝ → ℝ := fun t => 2 * (f t * star (deriv f t)).re
  have hg_cont : ContinuousOn g (Set.Icc a b) := hf.norm.pow 2
  have hg'_cont : ContinuousOn g' (Set.Icc a b) := by
    have h1 : ContinuousOn (fun t => f t * star (deriv f t)) (Set.Icc a b) :=
      hf.mul (Complex.conjCLE.continuous.comp_continuousOn hf')
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1)
  have hnd_cont : ContinuousOn (fun t => ‖f t‖ * ‖deriv f t‖) (Set.Icc a b) :=
    hf.norm.mul hf'.norm
  have h_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g (g' t) t := by
    intro t ht
    have hft : HasDerivAt f (deriv f t) t :=
      (hf_diff t ht |>.differentiableAt (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
    exact hasDerivAt_complex_norm_sq hft
  have h_sub_left : Set.Icc a x₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx₀b.le
  have h_sub_right : Set.Icc x₀ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hax₀.le
  have hg_int_left : IntervalIntegrable g volume a x₀ :=
    (hg_cont.mono h_sub_left).intervalIntegrable_of_Icc hax₀.le
  have hg_int_right : IntervalIntegrable g volume x₀ b :=
    (hg_cont.mono h_sub_right).intervalIntegrable_of_Icc hx₀b.le
  have hg'_int_left : IntervalIntegrable g' volume a x₀ :=
    (hg'_cont.mono h_sub_left).intervalIntegrable_of_Icc hax₀.le
  have hg'_int_right : IntervalIntegrable g' volume x₀ b :=
    (hg'_cont.mono h_sub_right).intervalIntegrable_of_Icc hx₀b.le
  have h_ibp_left :
      ∫ t in a..x₀, (1 : ℝ) * g t + (t - a) * g' t = (x₀ - a) * g x₀ - (a - a) * g a := by
    refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt ?_ ?_ ?_ ?_ ?_ ?_
    · exact (continuous_id.sub continuous_const).continuousOn
    · rw [Set.uIcc_of_le hax₀.le]; exact hg_cont.mono h_sub_left
    · intro t _; exact (hasDerivAt_id t).sub_const a
    · intro t ht
      rw [min_eq_left hax₀.le, max_eq_right hax₀.le] at ht
      exact h_deriv t ⟨ht.1, ht.2.trans hx₀b⟩
    · exact intervalIntegrable_const
    · exact hg'_int_left
  have h_ibp_right :
      ∫ t in x₀..b, (-1 : ℝ) * g t + (b - t) * g' t = (b - b) * g b - (b - x₀) * g x₀ := by
    refine intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt ?_ ?_ ?_ ?_ ?_ ?_
    · exact (continuous_const.sub continuous_id).continuousOn
    · rw [Set.uIcc_of_le hx₀b.le]; exact hg_cont.mono h_sub_right
    · intro t _
      simpa using (hasDerivAt_id t).const_sub b
    · intro t ht
      rw [min_eq_left hx₀b.le, max_eq_right hx₀b.le] at ht
      exact h_deriv t ⟨hax₀.trans ht.1, ht.2⟩
    · exact intervalIntegrable_const
    · exact hg'_int_right
  have h_lin_left : IntervalIntegrable (fun t => (t - a) * g' t) volume a x₀ :=
    ((continuous_id.sub continuous_const).continuousOn.mul (hg'_cont.mono h_sub_left)).intervalIntegrable_of_Icc hax₀.le
  have h_lin_right : IntervalIntegrable (fun t => (b - t) * g' t) volume x₀ b :=
    ((continuous_const.sub continuous_id).continuousOn.mul (hg'_cont.mono h_sub_right)).intervalIntegrable_of_Icc hx₀b.le
  have h_eq_left : (x₀ - a) * g x₀ = (∫ t in a..x₀, g t) + ∫ t in a..x₀, (t - a) * g' t := by
    have h := h_ibp_left
    rw [intervalIntegral.integral_add (by simpa using hg_int_left) h_lin_left] at h
    simp only [one_mul, sub_self, zero_mul, sub_zero] at h
    linarith
  have h_eq_right : (b - x₀) * g x₀ = (∫ t in x₀..b, g t) - ∫ t in x₀..b, (b - t) * g' t := by
    have h := h_ibp_right
    have hneg : IntervalIntegrable (fun t => (-1 : ℝ) * g t) volume x₀ b :=
      (continuousOn_const.mul (hg_cont.mono h_sub_right)).intervalIntegrable_of_Icc hx₀b.le
    rw [intervalIntegral.integral_add hneg h_lin_right] at h
    simp only [neg_one_mul, intervalIntegral.integral_neg, sub_self, zero_mul, zero_sub] at h
    linarith
  have h_sum_eq : (b - a) * g x₀ =
      (∫ t in a..b, g t) + (∫ t in a..x₀, (t - a) * g' t) - ∫ t in x₀..b, (b - t) * g' t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hg_int_left hg_int_right
    have hlen : (x₀ - a) + (b - x₀) = b - a := by ring
    linarith
  have hg'_bound : ∀ t, |g' t| ≤ 2 * (‖f t‖ * ‖deriv f t‖) := by
    intro t
    dsimp [g']
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      |(f t * star (deriv f t)).re|
          ≤ ‖f t * star (deriv f t)‖ := Complex.abs_re_le_norm _
      _ = ‖f t‖ * ‖deriv f t‖ := by rw [norm_mul, norm_star]
  have h_err_left :
      ∫ t in a..x₀, (t - a) * g' t ≤ (b - a) * ∫ t in a..x₀, ‖f t‖ * ‖deriv f t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax₀.le h_lin_left
      ((continuousOn_const.mul (hnd_cont.mono h_sub_left)).intervalIntegrable_of_Icc hax₀.le) ?_
    intro t ht
    have hta0 : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have hta1 : t - a ≤ (b - a) / 2 := by dsimp [x₀] at ht; linarith [ht.2]
    have hg't : g' t ≤ 2 * (‖f t‖ * ‖deriv f t‖) := (le_abs_self _).trans (hg'_bound t)
    calc
      (t - a) * g' t ≤ (t - a) * (2 * (‖f t‖ * ‖deriv f t‖)) :=
        mul_le_mul_of_nonneg_left hg't hta0
      _ ≤ ((b - a) / 2) * (2 * (‖f t‖ * ‖deriv f t‖)) :=
        mul_le_mul_of_nonneg_right hta1 (by positivity)
      _ = (b - a) * (‖f t‖ * ‖deriv f t‖) := by ring
  have h_err_right :
      -(∫ t in x₀..b, (b - t) * g' t) ≤ (b - a) * ∫ t in x₀..b, ‖f t‖ * ‖deriv f t‖ := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx₀b.le h_lin_right.neg
      ((continuousOn_const.mul (hnd_cont.mono h_sub_right)).intervalIntegrable_of_Icc hx₀b.le) ?_
    intro t ht
    have hbt0 : 0 ≤ b - t := sub_nonneg.mpr ht.2
    have hbt1 : b - t ≤ (b - a) / 2 := by dsimp [x₀] at ht; linarith [ht.1]
    have hg't : -g' t ≤ 2 * (‖f t‖ * ‖deriv f t‖) := (neg_le_abs _).trans (hg'_bound t)
    calc
      -((b - t) * g' t) = (b - t) * (-g' t) := by ring
      _ ≤ (b - t) * (2 * (‖f t‖ * ‖deriv f t‖)) :=
        mul_le_mul_of_nonneg_left hg't hbt0
      _ ≤ ((b - a) / 2) * (2 * (‖f t‖ * ‖deriv f t‖)) :=
        mul_le_mul_of_nonneg_right hbt1 (by positivity)
      _ = (b - a) * (‖f t‖ * ‖deriv f t‖) := by ring
  have h_nd_left : IntervalIntegrable (fun t => ‖f t‖ * ‖deriv f t‖) volume a x₀ :=
    (hnd_cont.mono h_sub_left).intervalIntegrable_of_Icc hax₀.le
  have h_nd_right : IntervalIntegrable (fun t => ‖f t‖ * ‖deriv f t‖) volume x₀ b :=
    (hnd_cont.mono h_sub_right).intervalIntegrable_of_Icc hx₀b.le
  have h_nd_split := intervalIntegral.integral_add_adjacent_intervals h_nd_left h_nd_right
  have h_total : (b - a) * g x₀ ≤
      (∫ t in a..b, g t) + (b - a) * ∫ t in a..b, ‖f t‖ * ‖deriv f t‖ := by
    rw [← h_nd_split, mul_add]
    linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_div := mul_le_mul_of_nonneg_left h_total (inv_nonneg.mpr hba.le)
  have h_inv : (b - a)⁻¹ * ((b - a) * g x₀) = g x₀ := by
    rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
  rw [h_inv, mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul, ← one_div] at h_div
  exact h_div

/-! ## 3. Parseval Identity for Finite Trigonometric Polynomials -/

/-- Finite trigonometric polynomial `S(t) = ∑ n ∈ I, a n * exp (2 π i n t)`. -/
noncomputable def trigPoly (a : ℤ → ℂ) (I : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ n ∈ I, a n * Complex.exp (2 * Real.pi * Complex.I * n * t)

private lemma integral_exp_two_pi_I_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have h_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
      have hexp := hlin.cexp
      have hdiv := hexp.div_const c
      have hsimp : Complex.exp (c * (t : ℂ)) * c / c = Complex.exp (c * (t : ℂ)) :=
        mul_div_cancel_right₀ _ hc
      rwa [hsimp] at hdiv
    have h_int : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
    have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; simp [mul_comm, mul_left_comm]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]

/-- **Parseval's Identity on `[0, 1]`**: for any finite set `I : Finset ℤ` and coefficients
`a : ℤ → ℂ`, `∫ t in (0 : ℝ)..1, ‖trigPoly a I t‖ ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2`. -/
theorem parseval_trigPoly (a : ℤ → ℂ) (I : Finset ℤ) :
    ∫ t in (0 : ℝ)..1, ‖trigPoly a I t‖ ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2 := by
  have h_pt : ∀ t : ℝ, (‖trigPoly a I t‖ ^ 2 : ℂ) =
      ∑ n ∈ I, ∑ m ∈ I,
        (a n * star (a m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ)) := by
    intro t
    rw [← mul_star_eq_norm_sq (trigPoly a I t)]
    dsimp only [trigPoly]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [star_mul, Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
        -(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) := by
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
    trans (a n * (starRingEnd ℂ) (a m) *
      (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
       Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))))
    · ring
    · rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  have h_int_term : ∀ n ∈ I, ∀ m ∈ I,
      IntervalIntegrable
        (fun t : ℝ => (a n * star (a m)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ))) volume 0 1 := by
    intro n _ m _
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_complex_int :
      ∫ t in (0 : ℝ)..1, (‖trigPoly a I t‖ ^ 2 : ℂ) =
        ∑ n ∈ I, (‖a n‖ ^ 2 : ℂ) := by
    simp_rw [h_pt]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum (fun m hm => h_int_term n hn m hm)]
      have h_inner : ∑ m ∈ I, ∫ t in (0 : ℝ)..1,
          (a n * star (a m)) *
            Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ)) =
          (‖a n‖ ^ 2 : ℂ) := by
        have h_eval : ∀ m ∈ I,
            ∫ t in (0 : ℝ)..1,
              (a n * star (a m)) *
                Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (t : ℂ)) =
              if m = n then (‖a n‖ ^ 2 : ℂ) else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int (n - m)]
          split_ifs with h1 h2 h2
          · subst h2
            rw [mul_one, mul_star_eq_norm_sq]
          · exfalso; exact h2 (sub_eq_zero.mp h1).symm
          · exfalso; exact h1 (by subst h2; simp)
          · simp
        rw [Finset.sum_congr rfl h_eval, Finset.sum_ite_eq']
        simp [hn]
      exact h_inner
    · intro n _
      refine Continuous.intervalIntegrable (continuous_finsetSum I fun m _ => ?_) 0 1
      exact continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_re := congrArg Complex.re h_complex_int
  have h_cont_tp : Continuous (trigPoly a I) :=
    continuous_finsetSum I fun n _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_int_sq : IntervalIntegrable (fun t : ℝ => (‖trigPoly a I t‖ ^ 2 : ℂ)) volume 0 1 :=
    ((Complex.continuous_ofReal.comp h_cont_tp.norm).pow 2).intervalIntegrable 0 1
  have h_lhs : (∫ t in (0 : ℝ)..1, (‖trigPoly a I t‖ ^ 2 : ℂ)).re =
      ∫ t in (0 : ℝ)..1, ‖trigPoly a I t‖ ^ 2 := by
    have hc := (Complex.reCLM.intervalIntegral_comp_comm h_int_sq).symm
    simpa only [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using hc
  rw [h_lhs, Complex.re_sum] at h_re
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h_re
  exact h_re

/-! ## 4. Additive Large Sieve Inequality -/

private lemma periodic_integral_sum_le {ι : Type*} (R : Finset ι) (α : ι → ℝ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hsep : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ k : ℤ, δ ≤ |α r₁ - α r₂ - k|)
    {h : ℝ → ℝ} (h_cont : Continuous h) (h_nonneg : ∀ t, 0 ≤ h t)
    (h_per : Function.Periodic h 1) :
    ∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), h t ≤ ∫ t in (0 : ℝ)..1, h t := by
  let S : ι → Set ℝ := fun r =>
    Set.Ioo 0 1 ∩ {u | ∃ m : ℤ, u + (m : ℝ) ∈ Set.Ioo (α r - δ / 2) (α r + δ / 2)}
  have hS_sub : ∀ r, S r ⊆ Set.Ioo 0 1 := fun r _ hu => hu.1
  have hS_eq : ∀ r, (∫ t in (α r - δ / 2)..(α r + δ / 2), h t = ∫ u in S r, h u) ∧
      MeasurableSet (S r) := by
    intro r
    let a := α r - δ / 2
    let b := α r + δ / 2
    let k : ℤ := ⌊a⌋
    let a' := a - k
    let b' := b - k
    have ha'_nonneg : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le a)
    have ha'_lt_one : a' < 1 := Int.fract_lt_one a
    have hba' : b' - a' = δ := by dsimp [a', b', a, b]; ring
    have ha'_lt_b' : a' < b' := by linarith
    have hb'_le : b' ≤ a' + 1 := by linarith
    have h_shift : ∫ t in a..b, h t = ∫ t in a'..b', h t := by
      have h_comp := intervalIntegral.integral_comp_add_right (fun t => h t) (k : ℝ) (a := a') (b := b')
      have h_per_k : (fun t => h (t + (k : ℝ))) = h := by
        ext t
        exact h_per.int_mul k t |> fun e => by simpa using e
      rw [h_per_k] at h_comp
      simpa [a', b', sub_add_cancel] using h_comp.symm
    rcases le_or_gt b' 1 with hb'1 | hb'1
    · have hS_id : S r = Set.Ioo a' b' := by
        ext u
        simp only [S, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hu0, hu1⟩, m, hm1, hm2⟩
          have hm_eq : m = k := by
            have h1 : (a : ℝ) < u + (m : ℝ) := hm1
            have h2 : u + (m : ℝ) < b := hm2
            have h3 : (m - k : ℤ) < 1 := by
              have : ((m - k : ℤ) : ℝ) < 1 := by
                push_cast
                linarith
              exact_mod_cast this
            have h4 : (-1 : ℤ) < m - k := by
              have : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by
                push_cast
                linarith
              exact_mod_cast this
            omega
          subst hm_eq
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hua, hub⟩
          exact ⟨⟨ha'_nonneg.trans_lt hua, hub.trans_le hb'1⟩, k, by dsimp [a'] at hua; linarith, by dsimp [b'] at hub; linarith⟩
      rw [hS_id]
      refine ⟨?_, measurableSet_Ioo⟩
      rw [h_shift, intervalIntegral.integral_of_le ha'_lt_b'.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    · have hS_id : S r = Set.Ioo a' 1 ∪ Set.Ioo 0 (b' - 1) := by
        ext u
        simp only [S, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨⟨hu0, hu1⟩, m, hm1, hm2⟩
          have hm_cases : m = k ∨ m = k + 1 := by
            have h3 : (m - k : ℤ) < 2 := by
              have : ((m - k : ℤ) : ℝ) < 2 := by push_cast; linarith
              exact_mod_cast this
            have h4 : (-1 : ℤ) < m - k := by
              have : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            omega
          rcases hm_cases with rfl | rfl
          · left; exact ⟨by linarith [show a' = a - k from rfl], hu1⟩
          · right; exact ⟨hu0, by push_cast at hm2; linarith [show b' = b - k from rfl]⟩
        · rintro (⟨hua, hu1⟩ | ⟨hu0, hub⟩)
          · exact ⟨⟨ha'_nonneg.trans_lt hua, hu1⟩, k, by linarith [show a' = a - k from rfl], by linarith [show b' = b - k from rfl]⟩
          · refine ⟨⟨hu0, by linarith⟩, k + 1, ?_, ?_⟩
            · push_cast; linarith [show a' = a - k from rfl]
            · push_cast; linarith [show b' = b - k from rfl]
      rw [hS_id]
      refine ⟨?_, measurableSet_Ioo.union measurableSet_Ioo⟩
      have h_disj : Disjoint (Set.Ioo a' 1) (Set.Ioo 0 (b' - 1)) := by
        rw [Set.disjoint_left]
        intro u hu1 hu2
        linarith [hu1.1, hu2.2]
      have h_int_a1 : IntegrableOn h (Set.Ioo a' 1) :=
        (h_cont.continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have h_int_0b : IntegrableOn h (Set.Ioo 0 (b' - 1)) :=
        (h_cont.continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [MeasureTheory.setIntegral_union h_disj measurableSet_Ioo h_int_a1 h_int_0b]
      rw [h_shift, ← intervalIntegral.integral_add_adjacent_intervals
        (h_cont.intervalIntegrable a' 1) (h_cont.intervalIntegrable 1 b')]
      have h_tail : ∫ t in (1 : ℝ)..b', h t = ∫ t in (0 : ℝ)..(b' - 1), h t := by
        have h_comp := intervalIntegral.integral_comp_add_right h (1 : ℝ) (a := 0) (b := b' - 1)
        have h_per_1 : (fun t => h (t + 1)) = h := funext h_per
        rw [h_per_1] at h_comp
        simpa using h_comp.symm
      rw [h_tail]
      rw [intervalIntegral.integral_of_le ha'_lt_one.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ b' - 1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hS_meas : ∀ r, MeasurableSet (S r) := fun r => (hS_eq r).2
  have hS_int : ∀ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), h t = ∫ u in S r, h u :=
    fun r _ => (hS_eq r).1
  have h_disj : Set.Pairwise (R : Set ι) (fun r₁ r₂ => Disjoint (S r₁) (S r₂)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨_, m₁, hm₁a, hm₁b⟩ := hu₁
    obtain ⟨_, m₂, hm₂a, hm₂b⟩ := hu₂
    have h_abs1 : |α r₁ - (u + (m₁ : ℝ))| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h_abs2 : |(u + (m₂ : ℝ)) - α r₂| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h_diff : |α r₁ - α r₂ - ((m₁ - m₂ : ℤ) : ℝ)| < δ := by
      have heq : α r₁ - α r₂ - ((m₁ - m₂ : ℤ) : ℝ) =
          (α r₁ - (u + (m₁ : ℝ))) + ((u + (m₂ : ℝ)) - α r₂) := by push_cast; ring
      rw [heq]
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact absurd (hsep r₁ hr₁ r₂ hr₂ hne (m₁ - m₂)) (not_le_of_gt h_diff)
  have h_integrable : IntegrableOn h (Set.Ioo 0 1) :=
    (h_cont.continuousOn).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_sum_eq : ∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), h t =
      ∫ u in ⋃ r ∈ R, S r, h u := by
    rw [Finset.sum_congr rfl hS_int]
    exact (MeasureTheory.integral_biUnion_finset R (fun r _ => hS_meas r) h_disj
      (fun r _ => h_integrable.mono_set (hS_sub r))).symm
  rw [h_sum_eq]
  have h_sub_union : (⋃ r ∈ R, S r) ⊆ Set.Ioo 0 1 := Set.iUnion₂_subset fun r _ => hS_sub r
  calc
    ∫ u in ⋃ r ∈ R, S r, h u
        ≤ ∫ u in Set.Ioo 0 1, h u :=
          MeasureTheory.setIntegral_mono_set h_integrable
            (ae_of_all _ fun u => h_nonneg u) h_sub_union.eventuallyLE
    _ = ∫ t in (0 : ℝ)..1, h t := by
          rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_mul_sq_cs {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    (∫ t in a..b, u t * v t) ^ 2 ≤
      (∫ t in a..b, u t ^ 2) * (∫ t in a..b, v t ^ 2) := by
  let A := ∫ t in a..b, u t ^ 2
  let B := ∫ t in a..b, u t * v t
  let C := ∫ t in a..b, v t ^ 2
  have hC_nonneg : 0 ≤ C :=
    intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg (v t)
  have h_quad : ∀ r : ℝ, 0 ≤ A + 2 * r * B + r ^ 2 * C := by
    intro r
    have h1 : 0 ≤ ∫ t in a..b, (u t + r * v t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ => sq_nonneg _
    have h_eq : (fun t => (u t + r * v t) ^ 2) =
        fun t => u t ^ 2 + (2 * r * (u t * v t) + r ^ 2 * v t ^ 2) := by
      ext t; ring
    have hi1 : IntervalIntegrable (fun t => u t ^ 2) volume a b := (hu.pow 2).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun t => 2 * r * (u t * v t)) volume a b :=
      (continuous_const.mul (hu.mul hv)).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun t => r ^ 2 * v t ^ 2) volume a b :=
      (continuous_const.mul (hv.pow 2)).intervalIntegrable a b
    rw [h_eq, intervalIntegral.integral_add hi1 (hi2.add hi3),
      intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    linarith
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB
      have hq := h_quad (-(A + 1) / (2 * B))
      have h_simp : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * C = -1 := by
        rw [← hC0]
        field_simp
        ring
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, ← hC0]
    norm_num
  · have hq := h_quad (-B / C)
    have h_mul := mul_le_mul_of_nonneg_left hq hCpos.le
    have h_simp : C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp
      ring
    linarith

/-- **Additive Large Sieve Inequality**: for any finite set `R` of points `α r` that are
`δ`-separated modulo `1` (`0 < δ ≤ 1`), any integer interval `Finset.Ico M (M + N)`, and any
complex coefficients `a : ℤ → ℂ`,
`∑ r ∈ R, ‖trigPoly a (Finset.Ico M (M + N)) (α r)‖ ^ 2 ≤ (1 / δ + π * N) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2`. -/
theorem additive_large_sieve {ι : Type*} (R : Finset ι) (α : ι → ℝ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hsep : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ k : ℤ, δ ≤ |α r₁ - α r₂ - k|)
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ r ∈ R, ‖trigPoly a (Finset.Ico M (M + N)) (α r)‖ ^ 2 ≤
      (1 / δ + Real.pi * N) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  let I : Finset ℤ := Finset.Ico M (M + N)
  let c : ℝ := (M : ℝ) + (N : ℝ) / 2
  let g : ℝ → ℂ := fun t =>
    Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)) * trigPoly a I t
  let b : ℤ → ℂ := fun n => (2 * Real.pi * Complex.I * ((n : ℝ) - c : ℝ)) * a n
  let g' : ℝ → ℂ := fun t =>
    Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ)) * trigPoly b I t
  have hg_norm : ∀ t : ℝ, ‖g t‖ = ‖trigPoly a I t‖ := by
    intro t
    dsimp [g]
    rw [norm_mul]
    have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ) =
          ((-2 * Real.pi * c * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have hg'_norm : ∀ t : ℝ, ‖g' t‖ = ‖trigPoly b I t‖ := by
    intro t
    dsimp [g']
    rw [norm_mul]
    have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ) =
          ((-2 * Real.pi * c * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h_sum : g = fun s : ℝ =>
        ∑ n ∈ I, a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (s : ℂ)) := by
      ext s
      dsimp [g, trigPoly]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h_sum]
    have h_each : ∀ n ∈ I, HasDerivAt
        (fun s : ℝ => a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (s : ℂ)))
        (b n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (t : ℂ))) t := by
      intro n _
      have hlin : HasDerivAt
          (fun s : ℝ => 2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (s : ℂ))
          (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul _
      have hexp := hlin.cexp
      have hmul := hexp.const_mul (a n)
      have hval : a n * (Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (t : ℂ)) *
          (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ))) =
          b n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (t : ℂ)) := by
        dsimp [b]; ring
      rw [hval] at hmul
      exact hmul
    have h_tot := HasDerivAt.sum fun n hn => h_each n hn
    have h_fun_eq : (∑ i ∈ I, fun s : ℝ => a i * Complex.exp (2 * Real.pi * Complex.I * (((i : ℝ) - c : ℝ) : ℂ) * (s : ℂ))) =
        (fun s : ℝ => ∑ n ∈ I, a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (s : ℂ))) := by
      ext s
      simp
    have h_g'_eq : ∑ n ∈ I, b n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - c : ℝ) : ℂ) * (t : ℂ)) = g' t := by
      dsimp [g', trigPoly]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h_fun_eq, h_g'_eq] at h_tot
    exact h_tot
  have hg_cont : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    · exact continuous_finsetSum I fun n _ =>
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg'_cont : Continuous g' := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    · exact continuous_finsetSum I fun n _ =>
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have h_deriv_eq : deriv g = g' := funext fun t => (hg_deriv t).deriv
  have h_gallagher : ∀ r ∈ R, ‖trigPoly a I (α r)‖ ^ 2 ≤
      (1 / δ) * (∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ ^ 2) +
        ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ * ‖g' t‖ := by
    intro r _
    have h_ab : α r - δ / 2 < α r + δ / 2 := by linarith
    have h_mid : (α r - δ / 2 + (α r + δ / 2)) / 2 = α r := by ring
    have h_len : α r + δ / 2 - (α r - δ / 2) = δ := by ring
    have hgs := gallagher_sobolev h_ab hg_cont.continuousOn
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
      (by rw [h_deriv_eq]; exact hg'_cont.continuousOn)
    rw [h_mid, h_len, hg_norm, h_deriv_eq] at hgs
    exact hgs
  have h_sum_gal : ∑ r ∈ R, ‖trigPoly a I (α r)‖ ^ 2 ≤
      (1 / δ) * (∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ ^ 2) +
        ∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ * ‖g' t‖ := by
    calc
      ∑ r ∈ R, ‖trigPoly a I (α r)‖ ^ 2
          ≤ ∑ r ∈ R, ((1 / δ) * (∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ ^ 2) +
              ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ * ‖g' t‖) :=
            Finset.sum_le_sum h_gallagher
      _ = (1 / δ) * (∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ ^ 2) +
            ∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ * ‖g' t‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h_per_trig : ∀ (d : ℤ → ℂ) (t : ℝ), ‖trigPoly d I (t + 1)‖ = ‖trigPoly d I t‖ := by
    intro d t
    have heq : trigPoly d I (t + 1) = trigPoly d I t := by
      dsimp [trigPoly]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      have harg : 2 * Real.pi * Complex.I * (n : ℂ) * ((t + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [heq]
  have hg_per : Function.Periodic (fun t => ‖g t‖ ^ 2) 1 := by
    intro t
    dsimp only
    rw [hg_norm, hg_norm, h_per_trig]
  have hgg'_per : Function.Periodic (fun t => ‖g t‖ * ‖g' t‖) 1 := by
    intro t
    dsimp only
    rw [hg_norm, hg_norm, hg'_norm, hg'_norm, h_per_trig, h_per_trig]
  have h_int1 := periodic_integral_sum_le R α hδ_pos hδ_le hsep
    (hg_cont.norm.pow 2) (fun t => sq_nonneg _) hg_per
  have h_int2 := periodic_integral_sum_le R α hδ_pos hδ_le hsep
    (hg_cont.norm.mul hg'_cont.norm) (fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hgg'_per
  have h_parseval1 : ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 = ∑ n ∈ I, ‖a n‖ ^ 2 := by
    simp_rw [hg_norm]
    exact parseval_trigPoly a I
  have h_parseval2 : ∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2 = ∑ n ∈ I, ‖b n‖ ^ 2 := by
    simp_rw [hg'_norm]
    exact parseval_trigPoly b I
  have h_b_bound : ∑ n ∈ I, ‖b n‖ ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_mem := Finset.mem_Ico.mp hn
    have hn_lo : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_mem.1
    have hn_hi : (n : ℝ) < (M : ℝ) + (N : ℝ) := by exact_mod_cast hn_mem.2
    have hnc : |(n : ℝ) - c| ≤ (N : ℝ) / 2 := by
      dsimp [c]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbn : ‖b n‖ ≤ Real.pi * (N : ℝ) * ‖a n‖ := by
      dsimp [b]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have h_coeff : 2 * Real.pi * |(n : ℝ) - c| ≤ Real.pi * (N : ℝ) := by
        nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right h_coeff (norm_nonneg (a n))
    calc
      ‖b n‖ ^ 2 ≤ (Real.pi * (N : ℝ) * ‖a n‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbn 2
      _ = (Real.pi * (N : ℝ)) ^ 2 * ‖a n‖ ^ 2 := by ring
  have h_cs := intervalIntegral_mul_sq_cs zero_le_one hg_cont.norm hg'_cont.norm
  have h_cs_bound : ∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖ ≤
      Real.pi * (N : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
    have h_lhs_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖ :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h_rhs_nonneg : 0 ≤ Real.pi * (N : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
      refine mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun n _ => sq_nonneg _)
    have h_sq_le : (∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖) ^ 2 ≤
        (Real.pi * (N : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2) ^ 2 := by
      calc
        (∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖) ^ 2
            ≤ (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) * (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2) := h_cs
        _ = (∑ n ∈ I, ‖a n‖ ^ 2) * (∑ n ∈ I, ‖b n‖ ^ 2) := by rw [h_parseval1, h_parseval2]
        _ ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * ((Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ I, ‖a n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_b_bound (Finset.sum_nonneg fun n _ => sq_nonneg _)
        _ = (Real.pi * (N : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2) ^ 2 := by ring
    exact le_of_sq_le_sq h_sq_le h_rhs_nonneg
  calc
    ∑ r ∈ R, ‖trigPoly a I (α r)‖ ^ 2
        ≤ (1 / δ) * (∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ ^ 2) +
            ∑ r ∈ R, ∫ t in (α r - δ / 2)..(α r + δ / 2), ‖g t‖ * ‖g' t‖ := h_sum_gal
    _ ≤ (1 / δ) * (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) +
          ∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_left h_int1 (by positivity)) h_int2
    _ ≤ (1 / δ) * (∑ n ∈ I, ‖a n‖ ^ 2) + Real.pi * (N : ℝ) * ∑ n ∈ I, ‖a n‖ ^ 2 := by
        rw [h_parseval1]
        exact add_le_add le_rfl h_cs_bound
    _ = (1 / δ + Real.pi * N) * ∑ n ∈ I, ‖a n‖ ^ 2 := by ring

/-- **Dual Additive Large Sieve Inequality** (via `duality_principle` + `additive_large_sieve`):
for `δ`-separated points `α r` modulo `1` (`0 < δ ≤ 1`) and any complex weights `y : ι → ℂ`,
`∑ n ∈ Finset.Ico M (M + N), ‖∑ r ∈ R, y r * exp (-2 π i n α r)‖ ^ 2 ≤ (1 / δ + π * N) * ∑ r ∈ R, ‖y r‖ ^ 2`. -/
theorem additive_large_sieve_dual {ι : Type*} (R : Finset ι) (α : ι → ℝ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hsep : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ k : ℤ, δ ≤ |α r₁ - α r₂ - k|)
    (M : ℤ) (N : ℕ) (y : ι → ℂ) :
    ∑ n ∈ Finset.Ico M (M + N),
        ‖∑ r ∈ R, y r * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (α r : ℂ))‖ ^ 2 ≤
      (1 / δ + Real.pi * N) * ∑ r ∈ R, ‖y r‖ ^ 2 := by
  let A : ι → ℤ → ℂ := fun r n => Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α r : ℂ))
  have hC : 0 ≤ 1 / δ + Real.pi * N := by positivity
  have hA : ∀ a : ℤ → ℂ,
      ∑ r ∈ R, ‖∑ n ∈ Finset.Ico M (M + N), A r n * a n‖ ^ 2 ≤
        (1 / δ + Real.pi * N) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
    intro a
    have h_eq : ∀ r ∈ R, ∑ n ∈ Finset.Ico M (M + N), A r n * a n =
        trigPoly a (Finset.Ico M (M + N)) (α r) := by
      intro r _
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [A]
      ring
    simp_rw [Finset.sum_congr rfl fun r hr => congrArg (fun z : ℂ => ‖z‖ ^ 2) (h_eq r hr)]
    exact additive_large_sieve R α hδ_pos hδ_le hsep M N a
  have h_dual := duality_principle R (Finset.Ico M (M + N)) A (1 / δ + Real.pi * N) hC hA y
  refine (le_of_eq_of_le ?_ h_dual)
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp [A]
  rw [← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (n : ℂ) * (α r : ℂ)) =
      -2 * Real.pi * Complex.I * (n : ℂ) * (α r : ℂ) := by
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, mul_comm]

#print axioms duality_principle
#print axioms gallagher_sobolev
#print axioms parseval_trigPoly
#print axioms additive_large_sieve
#print axioms additive_large_sieve_dual

end TwinPrimes.AnalyticFoundations.LargeSieveAdditive
