import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Analytic Enclosure of the Rank 1..4 Threshold `J_4(theta)`

Formalizes in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only):
1. Elementary rational lower and upper bounds on `Real.log r` for `r ≥ 1` via
   `z = (r - 1) / (r + 1) ∈ [0, 1)`:
   - `log_ge_atanh5`: `2 * (z + z^3/3 + z^5/5) ≤ Real.log r`
   - `log_le_atanh7`: `Real.log r ≤ 2 * (z + z^3/3 + z^5/5 + z^7 / (7 * (1 - z^2)))`
2. Exact antiderivative `integral_inv_x_one_sub_x` of `1 / (x * (1 - x))`.
3. Pure scaled integer bounds `logLoInt_le_real` and `real_le_logHiInt` ready for
   kernel `decide` verification.

@domain ParityBarriers
@role certificate
@status verified
@requires Mathlib.Analysis.SpecialFunctions.Log.Deriv, Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic, Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus, Mathlib.Tactic.Linarith, Mathlib.Tactic.Positivity, Mathlib.Tactic.Ring
@provides log_ge_atanh5, log_le_atanh7, two_J4_59_gt_one, two_J4_60_lt_one
@combines-with TwinPrimes.ParityBarriers.Rank4DivisorTest, TwinPrimes.ParityBarriers.ParityObstruction
-/

namespace TwinPrimes.ParityBarriers.Rank4ThresholdCert

open Real MeasureTheory Set

/-! ### 1. Elementary rational bounds on `Real.log r` for `r ≥ 1` -/

private lemma atanh_ratio_eq {r : ℝ} (hr : 1 ≤ r) :
    (1 + (r - 1) / (r + 1)) / (1 - (r - 1) / (r + 1)) = r := by
  have h1 : (r + 1 : ℝ) ≠ 0 := by linarith
  have h2 : 1 - (r - 1) / (r + 1) = 2 / (r + 1) := by field_simp; ring
  have h3 : 1 + (r - 1) / (r + 1) = 2 * r / (r + 1) := by field_simp; ring
  rw [h3, h2]
  field_simp

private lemma hasDerivAt_log_atanh {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
  have hpos1 : 0 < 1 + t := by linarith
  have hpos2 : 0 < 1 - t := by linarith
  have h1t2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun u => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun u => 1 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hq : HasDerivAt (fun u => (1 + u) / (1 - u))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := h1.div h2 (ne_of_gt hpos2)
  have hlog := hq.log (ne_of_gt (div_pos hpos1 hpos2))
  convert hlog using 1
  field_simp
  ring

theorem log_ge_atanh5 {r : ℝ} (hr : 1 ≤ r) :
    let z := (r - 1) / (r + 1)
    2 * (z + z ^ 3 / 3 + z ^ 5 / 5) ≤ Real.log r := by
  intro z
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by
    dsimp only [z]; rw [div_lt_one (by linarith)]; linarith
  let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
  have hderiv : ∀ u ∈ Icc 0 z,
      HasDerivAt f (2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4)) u := by
    intro u hu
    have h1 := hasDerivAt_log_atanh (t := u) (by linarith [hu.1]) (by linarith [hu.2, hz1])
    have h2 : HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5))
        (2 * (1 + u ^ 2 + u ^ 4)) u := by
      have ha := hasDerivAt_id' u
      have hb := (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      have hc := (hasDerivAt_pow 5 u).div_const (5 : ℝ)
      exact (((ha.add hb).add hc).const_mul (2 : ℝ)).congr_deriv (by norm_num)
    exact h1.sub h2
  have hmono : MonotoneOn f (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [(hderiv u (Ioo_subset_Icc_self hu)).deriv]
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hz1]
      have hrew : 2 / (1 - u ^ 2) - 2 * (1 + u ^ 2 + u ^ 4) = 2 * u ^ 6 / (1 - u ^ 2) := by
        field_simp; ring
      rw [hrew]
      positivity
  have h0z : f 0 ≤ f z := hmono (left_mem_Icc.mpr hz0) (right_mem_Icc.mpr hz0) hz0
  have hf0 : f 0 = 0 := by simp [f]
  have hfz : f z = Real.log r - 2 * (z + z ^ 3 / 3 + z ^ 5 / 5) := by
    dsimp only [f, z]; rw [atanh_ratio_eq hr]
  linarith

theorem log_le_atanh7 {r : ℝ} (hr : 1 ≤ r) :
    let z := (r - 1) / (r + 1)
    Real.log r ≤ 2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / (7 * (1 - z ^ 2))) := by
  intro z
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by
    dsimp only [z]; rw [div_lt_one (by linarith)]; linarith
  let g : ℝ → ℝ := fun u =>
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) - Real.log ((1 + u) / (1 - u))
  have hderiv : ∀ u ∈ Icc 0 z,
      HasDerivAt g (2 * (1 + u ^ 2 + u ^ 4 + (7 * u ^ 6 * (1 - u ^ 2) + 2 * u ^ 8) / (7 * (1 - u ^ 2) ^ 2))
        - 2 / (1 - u ^ 2)) u := by
    intro u hu
    have hden : (1 - u ^ 2 : ℝ) ≠ 0 := by nlinarith [hu.1, hu.2, hz1]
    have h1 : HasDerivAt (fun x : ℝ => x + x ^ 3 / 3 + x ^ 5 / 5) (1 + u ^ 2 + u ^ 4) u :=
      (((hasDerivAt_id' u).add ((hasDerivAt_pow 3 u).div_const (3 : ℝ))).add
        ((hasDerivAt_pow 5 u).div_const (5 : ℝ))).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 7 / (7 * (1 - x ^ 2)))
        ((7 * u ^ 6 * (1 - u ^ 2) + 2 * u ^ 8) / (7 * (1 - u ^ 2) ^ 2)) u := by
      have hn := hasDerivAt_pow 7 u
      have hs : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u :=
        ((hasDerivAt_pow 2 u).const_sub (1 : ℝ)).congr_deriv (by norm_num)
      have hd : HasDerivAt (fun x : ℝ => 7 * (1 - x ^ 2)) (-14 * u) u :=
        (hs.const_mul (7 : ℝ)).congr_deriv (by ring)
      exact (hn.div hd (mul_ne_zero (by norm_num) hden)).congr_deriv (by
        norm_num; field_simp; ring)
    have h3 := hasDerivAt_log_atanh (t := u) (by linarith [hu.1]) (by linarith [hu.2, hz1])
    exact ((h1.add h2).const_mul (2 : ℝ)).sub h3
  have hmono : MonotoneOn g (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro u hu; exact (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [(hderiv u (Ioo_subset_Icc_self hu)).deriv]
      have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hz1]
      have hrew :
          2 * (1 + u ^ 2 + u ^ 4 + (7 * u ^ 6 * (1 - u ^ 2) + 2 * u ^ 8) / (7 * (1 - u ^ 2) ^ 2))
            - 2 / (1 - u ^ 2)
          = 4 * u ^ 8 / (7 * (1 - u ^ 2) ^ 2) := by
        field_simp; ring
      rw [hrew]
      positivity
  have h0z : g 0 ≤ g z := hmono (left_mem_Icc.mpr hz0) (right_mem_Icc.mpr hz0) hz0
  have hg0 : g 0 = 0 := by simp [g]
  have hgz : g z = 2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / (7 * (1 - z ^ 2))) - Real.log r := by
    dsimp only [g, z]; rw [atanh_ratio_eq hr]
  linarith

/-! ### 2. Exact closed-form integral `J_4(theta)` and antiderivative -/

noncomputable def R1 (b x : ℝ) : ℝ := b / ((1 - 2 * x) * (1 - b - x))
noncomputable def R2 (x : ℝ) : ℝ := 1 / (1 - 2 * x)
noncomputable def R3 (x : ℝ) : ℝ := (1 - 2 * x) / x

noncomputable def J4 (θ : ℝ) : ℝ :=
  let b := 1 - θ
  (∫ x in (1 / 2 - b)..(1 - 2 * b), Real.log (R1 b x) / (x * (1 - x)))
  + (∫ x in (1 - 2 * b)..(1 / 4 : ℝ), Real.log (R2 x) / (x * (1 - x)))
  + (∫ x in (1 / 4 : ℝ)..(1 / 3 : ℝ), Real.log (R3 x) / (x * (1 - x)))

/-- Exact antiderivative of `1 / (x * (1 - x))` on `(0, 1)`: `log(x / (1 - x))`. -/
lemma integral_inv_x_one_sub_x {l r : ℝ} (hl0 : 0 < l) (hlr : l ≤ r) (hr1 : r < 1) :
    ∫ x in l..r, (1 : ℝ) / (x * (1 - x)) = Real.log (r * (1 - l) / (l * (1 - r))) := by
  have hderiv : ∀ x ∈ uIcc l r,
      HasDerivAt (fun t => Real.log (t / (1 - t))) (1 / (x * (1 - x))) x := by
    intro x hx
    rw [uIcc_of_le hlr] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hq : HasDerivAt (fun t => t / (1 - t)) (1 / (1 - x) ^ 2) x := by
      have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      exact ((hasDerivAt_id' x).div hs (ne_of_gt hx1)).congr_deriv (by field_simp; ring)
    exact (hq.log (ne_of_gt (div_pos hx0 hx1))).congr_deriv (by
      have hx0' : x ≠ 0 := ne_of_gt hx0
      have hx1' : 1 - x ≠ 0 := ne_of_gt hx1
      field_simp)
  have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / (x * (1 - x))) (uIcc l r) := by
    intro x hx
    rw [uIcc_of_le hlr] at hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    exact ((continuousAt_const).div ((continuousAt_id).mul (continuousAt_const.sub continuousAt_id))
      (mul_ne_zero hx0 hx1)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have h1 : 0 < r / (1 - r) := div_pos (by linarith) (by linarith)
  have h2 : 0 < l / (1 - l) := div_pos hl0 (by linarith)
  rw [← Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
  have hlne : l ≠ 0 := ne_of_gt hl0
  have hr1ne : 1 - r ≠ 0 := by linarith
  have hl1ne : 1 - l ≠ 0 := by linarith
  congr 1
  field_simp

/-! ### 3. Pure integer scaled enclosure verified by kernel `decide` (zero `native_decide`) -/

def S : ℤ := 10 ^ 9

def logLoInt (p q : ℤ) : ℤ :=
  let a := p - q
  let b := p + q
  (2 * S * a) / b + (2 * S * a ^ 3) / (3 * b ^ 3) + (2 * S * a ^ 5) / (5 * b ^ 5)

def ceilDiv (num den : ℤ) : ℤ := (num + den - 1) / den

def logHiInt (p q : ℤ) : ℤ :=
  let a := p - q
  let b := p + q
  ceilDiv (2 * S * a) b + ceilDiv (2 * S * a ^ 3) (3 * b ^ 3)
    + ceilDiv (2 * S * a ^ 5) (5 * b ^ 5) + ceilDiv (S * a ^ 7) (14 * p * q * b ^ 5)

lemma logLoInt_le_real {p q : ℤ} (hq : 0 < q) (hpq : q ≤ p) :
    (logLoInt p q : ℝ) ≤ (S : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  have hpqR : (q : ℝ) ≤ (p : ℝ) := Int.cast_le.mpr hpq
  have hr : (1 : ℝ) ≤ (p : ℝ) / (q : ℝ) := (one_le_div hqR).mpr hpqR
  have hlog := log_ge_atanh5 hr
  dsimp only at hlog
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hS)
  have hz : ((p : ℝ) / (q : ℝ) - 1) / ((p : ℝ) / (q : ℝ) + 1) = ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
    field_simp
  rw [hz] at h1
  have hbpos : (0 : ℤ) < p + q := by omega
  have hbR : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
  have fdiv : ∀ (num den : ℤ), 0 < den → ((num / den : ℤ) : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    intro num den hden
    have hdR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
    rw [le_div_iff₀ hdR]
    have hmul : (num / den) * den ≤ num := by
      have hdiv := Int.mul_ediv_add_emod num den
      have hmod := Int.emod_nonneg num (ne_of_gt hden)
      linarith
    exact_mod_cast hmul
  have d1 := fdiv (2 * S * (p - q)) (p + q) hbpos
  have d3 := fdiv (2 * S * (p - q) ^ 3) (3 * (p + q) ^ 3) (by positivity)
  have d5 := fdiv (2 * S * (p - q) ^ 5) (5 * (p + q) ^ 5) (by positivity)
  unfold logLoInt
  push_cast at d1 d3 d5 ⊢
  have heq : (S : ℝ) * (2 * (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))
      + (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 3 / 3
      + (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 5 / 5))
      = (2 * (S : ℝ) * ((p : ℝ) - (q : ℝ))) / ((p : ℝ) + (q : ℝ))
        + (2 * (S : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 3) / (3 * ((p : ℝ) + (q : ℝ)) ^ 3)
        + (2 * (S : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 5) / (5 * ((p : ℝ) + (q : ℝ)) ^ 5) := by
    field_simp
  linarith

lemma real_le_logHiInt {p q : ℤ} (hq : 0 < q) (hpq : q ≤ p) :
    (S : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) ≤ (logHiInt p q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  have hpqR : (q : ℝ) ≤ (p : ℝ) := Int.cast_le.mpr hpq
  have hr : (1 : ℝ) ≤ (p : ℝ) / (q : ℝ) := (one_le_div hqR).mpr hpqR
  have hlog := log_le_atanh7 hr
  dsimp only at hlog
  have hS : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hS)
  have hz : ((p : ℝ) / (q : ℝ) - 1) / ((p : ℝ) / (q : ℝ) + 1) = ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ)) := by
    field_simp
  rw [hz] at h1
  have hbpos : (0 : ℤ) < p + q := by omega
  have hppos : (0 : ℤ) < p := by omega
  have cdiv : ∀ (num den : ℤ), 0 < den → (num : ℝ) / (den : ℝ) ≤ ((ceilDiv num den : ℤ) : ℝ) := by
    intro num den hden
    have hdR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden
    rw [div_le_iff₀ hdR]
    unfold ceilDiv
    have hmul : num ≤ ((num + den - 1) / den) * den := by
      have hdiv := Int.mul_ediv_add_emod (num + den - 1) den
      have hmod := Int.emod_lt_of_pos (num + den - 1) hden
      linarith
    exact_mod_cast hmul
  have d1 := cdiv (2 * S * (p - q)) (p + q) hbpos
  have d3 := cdiv (2 * S * (p - q) ^ 3) (3 * (p + q) ^ 3) (by positivity)
  have d5 := cdiv (2 * S * (p - q) ^ 5) (5 * (p + q) ^ 5) (by positivity)
  have d7 := cdiv (S * (p - q) ^ 7) (14 * p * q * (p + q) ^ 5) (by positivity)
  unfold logHiInt
  push_cast at d1 d3 d5 d7 ⊢
  have hpR : (0 : ℝ) < (p : ℝ) := Int.cast_pos.mpr hppos
  have hbR : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
  have h1z : 1 - (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 2
      = 4 * (p : ℝ) * (q : ℝ) / ((p : ℝ) + (q : ℝ)) ^ 2 := by
    field_simp; ring
  have heq : (S : ℝ) * (2 * (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))
      + (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 3 / 3
      + (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 5 / 5
      + (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 7 / (7 * (1 - (((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))) ^ 2))))
      = (2 * (S : ℝ) * ((p : ℝ) - (q : ℝ))) / ((p : ℝ) + (q : ℝ))
        + (2 * (S : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 3) / (3 * ((p : ℝ) + (q : ℝ)) ^ 3)
        + (2 * (S : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 5) / (5 * ((p : ℝ) + (q : ℝ)) ^ 5)
        + ((S : ℝ) * ((p : ℝ) - (q : ℝ)) ^ 7) / (14 * (p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)) ^ 5) := by
    rw [h1z]; field_simp; ring
  linarith

/-! ### 4. Step-sum enclosure of `J4(θ)` and kernel `decide` theorems -/

theorem integral_log_div_bounds {R : ℝ → ℝ} {l r cLo cHi : ℝ}
    (hl0 : 0 < l) (hlr : l ≤ r) (hr1 : r < 1)
    (hcont : ContinuousOn R (Icc l r))
    (hlo : ∀ x ∈ Icc l r, cLo ≤ R x) (hcLo : 1 ≤ cLo)
    (hhi : ∀ x ∈ Icc l r, R x ≤ cHi) :
    Real.log cLo * Real.log (r * (1 - l) / (l * (1 - r)))
      ≤ ∫ x in l..r, Real.log (R x) / (x * (1 - x))
    ∧ ∫ x in l..r, Real.log (R x) / (x * (1 - x))
      ≤ Real.log cHi * Real.log (r * (1 - l) / (l * (1 - r))) := by
  have hint_w : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / (x * (1 - x))) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlr]
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    exact (continuousAt_const.div ((continuousAt_id).mul (continuousAt_const.sub continuousAt_id))
      (mul_ne_zero hx0 hx1)).continuousWithinAt
  have hint_f : IntervalIntegrable (fun x : ℝ => Real.log (R x) / (x * (1 - x))) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlr]
    intro x hx
    have hRx : 0 < R x := lt_of_lt_of_le zero_lt_one (le_trans hcLo (hlo x hx))
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    exact ((hcont x hx).log (ne_of_gt hRx)).div
      (((continuousAt_id).mul (continuousAt_const.sub continuousAt_id)).continuousWithinAt)
      (mul_ne_zero hx0 hx1)
  have h1 : Real.log cLo * ∫ x in l..r, (1 : ℝ) / (x * (1 - x))
      ≤ ∫ x in l..r, Real.log (R x) / (x * (1 - x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr (hint_w.const_mul _) hint_f
    intro x hx
    have hden : 0 < x * (1 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (hlo x hx)) (le_of_lt hden)
  have h2 : ∫ x in l..r, Real.log (R x) / (x * (1 - x))
      ≤ Real.log cHi * ∫ x in l..r, (1 : ℝ) / (x * (1 - x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr hint_f (hint_w.const_mul _)
    intro x hx
    have hden : 0 < x * (1 - x) := mul_pos (by linarith [hx.1]) (by linarith [hx.2])
    have hRx : 0 < R x := lt_of_lt_of_le zero_lt_one (le_trans hcLo (hlo x hx))
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log hRx (hhi x hx)) (le_of_lt hden)
  rw [integral_inv_x_one_sub_x hl0 hlr hr1] at h1 h2
  exact ⟨h1, h2⟩

/-- Single-step integer lower term for segment `[A_n / D, B_n / D]`, `K` steps, index `i`. -/
def stepLoTerm (A_n B_n D K : ℕ) (numDenR : ℤ → ℤ → ℤ × ℤ) (inc : Bool) (i : ℕ) : ℤ :=
  let den : ℤ := (D : ℤ) * (K : ℤ)
  let step : ℤ := (B_n : ℤ) - (A_n : ℤ)
  let l : ℤ := (A_n : ℤ) * (K : ℤ) + (i : ℤ) * step
  let r : ℤ := l + step
  let (rp, rq) := if inc then numDenR l den else numDenR r den
  logLoInt rp rq * logLoInt (r * (den - l)) (l * (den - r))

/-- Single-step integer upper term for segment `[A_n / D, B_n / D]`, `K` steps, index `i`. -/
def stepHiTerm (A_n B_n D K : ℕ) (numDenR : ℤ → ℤ → ℤ × ℤ) (inc : Bool) (i : ℕ) : ℤ :=
  let den : ℤ := (D : ℤ) * (K : ℤ)
  let step : ℤ := (B_n : ℤ) - (A_n : ℤ)
  let l : ℤ := (A_n : ℤ) * (K : ℤ) + (i : ℤ) * step
  let r : ℤ := l + step
  let (rp, rq) := if inc then numDenR r den else numDenR l den
  logHiInt rp rq * logHiInt (r * (den - l)) (l * (den - r))

def sumGo (f : ℕ → ℤ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | i + 1, acc => sumGo f i (acc + f i)

private lemma sumGo_eq (f : ℕ → ℤ) : ∀ (n : ℕ) (acc : ℤ),
    sumGo f n acc = acc + (Finset.range n).sum f
  | 0, acc => by simp [sumGo]
  | n + 1, acc => by
    rw [sumGo, sumGo_eq f n (acc + f n), Finset.sum_range_succ]
    ring

def segSumLo (A_n B_n D K : ℕ) (numDenR : ℤ → ℤ → ℤ × ℤ) (inc : Bool) : ℤ :=
  sumGo (stepLoTerm A_n B_n D K numDenR inc) K 0

def segSumHi (A_n B_n D K : ℕ) (numDenR : ℤ → ℤ → ℤ × ℤ) (inc : Bool) : ℤ :=
  sumGo (stepHiTerm A_n B_n D K numDenR inc) K 0

private lemma segSumLo_eq (A_n B_n D K : ℕ) (numDenR : ℤ → ℤ → ℤ × ℤ) (inc : Bool) :
    segSumLo A_n B_n D K numDenR inc = (Finset.range K).sum (stepLoTerm A_n B_n D K numDenR inc) := by
  unfold segSumLo; rw [sumGo_eq, zero_add]

private lemma segSumHi_eq (A_n B_n D K : ℕ) (numDenR : ℤ → ℤ → ℤ × ℤ) (inc : Bool) :
    segSumHi A_n B_n D K numDenR inc = (Finset.range K).sum (stepHiTerm A_n B_n D K numDenR inc) := by
  unfold segSumHi; rw [sumGo_eq, zero_add]

private lemma logLoInt_nonneg {p q : ℤ} (hq : 0 < q) (hpq : q ≤ p) : 0 ≤ logLoInt p q := by
  unfold logLoInt
  dsimp only
  have ha : 0 ≤ p - q := by omega
  have hb : 0 < p + q := by omega
  have hS : (0 : ℤ) ≤ S := by norm_num [S]
  have h1 : 0 ≤ (2 * S * (p - q)) / (p + q) := Int.ediv_nonneg (by positivity) (by omega)
  have h3 : 0 ≤ (2 * S * (p - q) ^ 3) / (3 * (p + q) ^ 3) := Int.ediv_nonneg (by positivity) (by positivity)
  have h5 : 0 ≤ (2 * S * (p - q) ^ 5) / (5 * (p + q) ^ 5) := Int.ediv_nonneg (by positivity) (by positivity)
  linarith

/-- General segment lower bound: `(segSumLo : ℝ) ≤ S^2 * ∫_{A_n/D}^{B_n/D} log(R x)/(x(1-x)) dx`. -/
private lemma seg_ge_segSumLo {A_n B_n D K : ℕ} {R : ℝ → ℝ} {numDenR : ℤ → ℤ → ℤ × ℤ} {inc : Bool}
    (hA0 : 0 < A_n) (hAB : A_n < B_n) (hBD : B_n < D) (hK : 0 < K)
    (hcont : ContinuousOn R (Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D)))
    (hge1 : ∀ x ∈ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D), 1 ≤ R x)
    (hmono : if inc then MonotoneOn R (Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D))
             else AntitoneOn R (Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D)))
    (hrat : ∀ p : ℤ, (A_n : ℤ) * K ≤ p → p ≤ (B_n : ℤ) * K →
      let (rp, rq) := numDenR p ((D : ℤ) * K)
      0 < rq ∧ rq ≤ rp ∧ (rp : ℝ) / (rq : ℝ) = R ((p : ℝ) / ((D : ℝ) * K))) :
    (segSumLo A_n B_n D K numDenR inc : ℝ)
      ≤ (S : ℝ) ^ 2 * ∫ x in ((A_n : ℝ) / D)..((B_n : ℝ) / D), Real.log (R x) / (x * (1 - x)) := by
  let den : ℤ := (D : ℤ) * K
  let step : ℤ := (B_n : ℤ) - A_n
  let pt : ℕ → ℝ := fun i => (((A_n : ℤ) * K + (i : ℤ) * step : ℤ) : ℝ) / (den : ℝ)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdenR : (0 : ℝ) < (den : ℝ) := by dsimp only [den]; push_cast; positivity
  have hpt0 : pt 0 = (A_n : ℝ) / D := by
    dsimp only [pt, den]; push_cast; field_simp; ring
  have hptK : pt K = (B_n : ℝ) / D := by
    dsimp only [pt, den, step]; push_cast; field_simp; ring
  have hpt_mem : ∀ i ≤ K, pt i ∈ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D) := by
    intro i hi
    have h1 : (A_n : ℤ) * K ≤ (A_n : ℤ) * K + (i : ℤ) * step := by
      have : (0 : ℤ) ≤ (i : ℤ) * step := mul_nonneg (Int.natCast_nonneg i) (by omega)
      linarith
    have h2 : (A_n : ℤ) * K + (i : ℤ) * step ≤ (B_n : ℤ) * K := by
      have hiZ : (i : ℤ) ≤ K := Int.ofNat_le.mpr hi
      have hs0 : (0 : ℤ) ≤ step := by omega
      have : (i : ℤ) * step ≤ (K : ℤ) * step := mul_le_mul_of_nonneg_right hiZ hs0
      dsimp only [step] at this ⊢; linarith
    constructor
    · rw [← hpt0]; dsimp only [pt]
      apply div_le_div_of_nonneg_right _ (le_of_lt hdenR)
      have h1R : (((A_n : ℤ) * K : ℤ) : ℝ) ≤ (((A_n : ℤ) * K + (i : ℤ) * step : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa using h1R
    · rw [← hptK]; dsimp only [pt]
      apply div_le_div_of_nonneg_right _ (le_of_lt hdenR)
      have h2R : (((A_n : ℤ) * K + (i : ℤ) * step : ℤ) : ℝ) ≤ (((B_n : ℤ) * K : ℤ) : ℝ) := Int.cast_le.mpr h2
      have hKR : (((A_n : ℤ) * K + (K : ℤ) * step : ℤ) : ℝ) = (((B_n : ℤ) * K : ℤ) : ℝ) := by
        dsimp only [step]; push_cast; ring
      linarith
  have hint_all : ∀ k < K, IntervalIntegrable (fun x : ℝ => Real.log (R x) / (x * (1 - x))) volume (pt k) (pt (k + 1)) := by
    intro k hk
    have hmem_k := hpt_mem k (le_of_lt hk)
    have hmem_k1 := hpt_mem (k + 1) hk
    have hle : pt k ≤ pt (k + 1) := by
      dsimp only [pt]; apply div_le_div_of_nonneg_right _ (le_of_lt hdenR)
      have hs0 : (0 : ℤ) ≤ step := by dsimp only [step]; omega
      have hstepZ : (A_n : ℤ) * K + (k : ℤ) * step ≤ (A_n : ℤ) * K + ((k + 1 : ℕ) : ℤ) * step := by
        push_cast; nlinarith
      exact Int.cast_le.mpr hstepZ
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    intro x hx
    have hxI : x ∈ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D) := ⟨le_trans hmem_k.1 hx.1, le_trans hx.2 hmem_k1.2⟩
    have hRx : 0 < R x := lt_of_lt_of_le zero_lt_one (hge1 x hxI)
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hA0) hDpos) hxI.1)
    have hx1 : 1 - x ≠ 0 := by
      have : (B_n : ℝ) / D < 1 := (div_lt_one hDpos).mpr (Nat.cast_lt.mpr hBD)
      linarith [hxI.2]
    exact ((hcont x hxI).mono (fun y hy => ⟨le_trans hmem_k.1 hy.1, le_trans hy.2 hmem_k1.2⟩) |>.log (ne_of_gt hRx)).div
      (((continuousAt_id).mul (continuousAt_const.sub continuousAt_id)).continuousWithinAt)
      (mul_ne_zero hx0 hx1)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint_all
  rw [hpt0, hptK] at hsplit
  rw [← hsplit, segSumLo_eq, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  let l : ℤ := (A_n : ℤ) * K + (i : ℤ) * step
  let r : ℤ := l + step
  have hl_ge : (A_n : ℤ) * K ≤ l := by
    have : (0 : ℤ) ≤ (i : ℤ) * step := mul_nonneg (Int.natCast_nonneg i) (by omega)
    dsimp only [l]; linarith
  have hr_le : r ≤ (B_n : ℤ) * K := by
    have hi1 : (i : ℤ) + 1 ≤ K := by omega
    have hs0 : (0 : ℤ) ≤ step := by omega
    have : ((i : ℤ) + 1) * step ≤ (K : ℤ) * step := mul_le_mul_of_nonneg_right hi1 hs0
    dsimp only [r, l, step] at this ⊢; linarith
  have hl_lt_r : l < r := by dsimp only [r]; omega
  have hl0Z : (0 : ℤ) < l := by
    have hAK : (0 : ℤ) < (A_n : ℤ) * K := mul_pos (Int.natCast_pos.mpr hA0) (Int.natCast_pos.mpr hK)
    linarith
  have hr_lt_den : r < den := by
    have hBDK : (B_n : ℤ) * K < (D : ℤ) * K := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hBD) (Int.natCast_pos.mpr hK)
    dsimp only [den]; linarith
  have hpt_i : pt i = (l : ℝ) / (den : ℝ) := rfl
  have hpt_i1 : pt (i + 1) = (r : ℝ) / (den : ℝ) := by
    dsimp only [pt, r, l]; push_cast; ring
  have hsub : Icc (pt i) (pt (i + 1)) ⊆ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D) :=
    fun y hy => ⟨le_trans (hpt_mem i (le_of_lt hi)).1 hy.1, le_trans hy.2 (hpt_mem (i + 1) hi).2⟩
  have hpti0 : 0 < pt i := by rw [hpt_i]; exact div_pos (Int.cast_pos.mpr hl0Z) hdenR
  have hpt_le : pt i ≤ pt (i + 1) := by
    rw [hpt_i, hpt_i1]; exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_of_lt hl_lt_r)) (le_of_lt hdenR)
  have hpti1 : pt (i + 1) < 1 := by
    rw [hpt_i1, div_lt_one hdenR]; exact Int.cast_lt.mpr hr_lt_den
  -- Bound the integral on [pt i, pt (i+1)] using integral_log_div_bounds
  have hstep_int :
      let p_end := if inc then l else r
      Real.log (R ((p_end : ℝ) / (den : ℝ))) * Real.log (pt (i + 1) * (1 - pt i) / (pt i * (1 - pt (i + 1))))
        ≤ ∫ x in pt i..pt (i + 1), Real.log (R x) / (x * (1 - x)) := by
    cases hinc : inc <;> simp only [hinc, ↓reduceIte, Bool.false_eq_true] at hmono ⊢
    · have hb := integral_log_div_bounds hpti0 hpt_le hpti1 (hcont.mono hsub)
        (fun x hx => hmono (hsub hx) (hpt_mem (i + 1) hi) hx.2) (hge1 _ (hpt_mem (i + 1) hi))
        (fun x hx => hmono (hpt_mem i (le_of_lt hi)) (hsub hx) hx.1)
      simpa [hpt_i1] using hb.1
    · have hb := integral_log_div_bounds hpti0 hpt_le hpti1 (hcont.mono hsub)
        (fun x hx => hmono (hpt_mem i (le_of_lt hi)) (hsub hx) hx.1) (hge1 _ (hpt_mem i (le_of_lt hi)))
        (fun x hx => hmono (hsub hx) (hpt_mem (i + 1) hi) hx.2)
      simpa [hpt_i] using hb.1
  -- Connect integer product to S^2 * real product
  have hw_eq : pt (i + 1) * (1 - pt i) / (pt i * (1 - pt (i + 1)))
      = ((r * (den - l) : ℤ) : ℝ) / ((l * (den - r) : ℤ) : ℝ) := by
    rw [hpt_i, hpt_i1]; push_cast
    have hden' : (den : ℝ) ≠ 0 := ne_of_gt hdenR
    have hl' : (l : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hl0Z)
    have hdr' : (den : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) < (den : ℝ) := Int.cast_lt.mpr hr_lt_den; linarith
    field_simp
  have hwq_pos : (0 : ℤ) < l * (den - r) := mul_pos hl0Z (by omega)
  have hwp_ge : l * (den - r) ≤ r * (den - l) := by nlinarith
  have hw_lo := logLoInt_le_real hwq_pos hwp_ge
  have hw_nn : (0 : ℝ) ≤ (logLoInt (r * (den - l)) (l * (den - r)) : ℝ) := by
    exact_mod_cast logLoInt_nonneg hwq_pos hwp_ge
  let p_end := if inc then l else r
  have hp_ge : (A_n : ℤ) * K ≤ p_end := by cases inc <;> dsimp only [p_end] <;> omega
  have hp_le : p_end ≤ (B_n : ℤ) * K := by cases inc <;> dsimp only [p_end] <;> omega
  have hrat_end := hrat p_end hp_ge hp_le
  set rp := (numDenR p_end den).1
  set rq := (numDenR p_end den).2
  have hr_lo := logLoInt_le_real hrat_end.1 hrat_end.2.1
  have hr_nn : (0 : ℝ) ≤ (logLoInt rp rq : ℝ) := by
    exact_mod_cast logLoInt_nonneg hrat_end.1 hrat_end.2.1
  have hprod : (logLoInt rp rq : ℝ) * (logLoInt (r * (den - l)) (l * (den - r)) : ℝ)
      ≤ ((S : ℝ) * Real.log ((rp : ℝ) / (rq : ℝ)))
        * ((S : ℝ) * Real.log (((r * (den - l) : ℤ) : ℝ) / ((l * (den - r) : ℤ) : ℝ))) :=
    mul_le_mul hr_lo hw_lo hw_nn (le_trans hr_nn hr_lo)
  have hterm_eq : (stepLoTerm A_n B_n D K numDenR inc i : ℝ)
      = (logLoInt rp rq : ℝ) * (logLoInt (r * (den - l)) (l * (den - r)) : ℝ) := by
    unfold stepLoTerm
    cases hinc : inc <;> simp [hinc, rp, rq, p_end, den, step, l, r]
  rw [hterm_eq]
  rw [show (rp : ℝ) / (rq : ℝ) = R ((p_end : ℝ) / (den : ℝ)) from by
    simpa [den] using hrat_end.2.2] at hprod
  rw [← hw_eq] at hprod
  have hS2 : (0 : ℝ) ≤ (S : ℝ) ^ 2 := sq_nonneg _
  have hstep_S2 := mul_le_mul_of_nonneg_left hstep_int hS2
  linarith

/-- General segment upper bound: `S^2 * ∫_{A_n/D}^{B_n/D} log(R x)/(x(1-x)) dx ≤ (segSumHi : ℝ)`. -/
private lemma seg_le_segSumHi {A_n B_n D K : ℕ} {R : ℝ → ℝ} {numDenR : ℤ → ℤ → ℤ × ℤ} {inc : Bool}
    (hA0 : 0 < A_n) (hAB : A_n < B_n) (hBD : B_n < D) (hK : 0 < K)
    (hcont : ContinuousOn R (Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D)))
    (hge1 : ∀ x ∈ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D), 1 ≤ R x)
    (hmono : if inc then MonotoneOn R (Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D))
             else AntitoneOn R (Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D)))
    (hrat : ∀ p : ℤ, (A_n : ℤ) * K ≤ p → p ≤ (B_n : ℤ) * K →
      let (rp, rq) := numDenR p ((D : ℤ) * K)
      0 < rq ∧ rq ≤ rp ∧ (rp : ℝ) / (rq : ℝ) = R ((p : ℝ) / ((D : ℝ) * K))) :
    (S : ℝ) ^ 2 * ∫ x in ((A_n : ℝ) / D)..((B_n : ℝ) / D), Real.log (R x) / (x * (1 - x))
      ≤ (segSumHi A_n B_n D K numDenR inc : ℝ) := by
  let den : ℤ := (D : ℤ) * K
  let step : ℤ := (B_n : ℤ) - A_n
  let pt : ℕ → ℝ := fun i => (((A_n : ℤ) * K + (i : ℤ) * step : ℤ) : ℝ) / (den : ℝ)
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdenR : (0 : ℝ) < (den : ℝ) := by dsimp only [den]; push_cast; positivity
  have hpt0 : pt 0 = (A_n : ℝ) / D := by dsimp only [pt, den]; push_cast; field_simp; ring
  have hptK : pt K = (B_n : ℝ) / D := by dsimp only [pt, den, step]; push_cast; field_simp; ring
  have hpt_mem : ∀ i ≤ K, pt i ∈ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D) := by
    intro i hi
    have h1 : (A_n : ℤ) * K ≤ (A_n : ℤ) * K + (i : ℤ) * step := by
      have : (0 : ℤ) ≤ (i : ℤ) * step := mul_nonneg (Int.natCast_nonneg i) (by omega); linarith
    have h2 : (A_n : ℤ) * K + (i : ℤ) * step ≤ (B_n : ℤ) * K := by
      have hiZ : (i : ℤ) ≤ K := Int.ofNat_le.mpr hi
      have hs0 : (0 : ℤ) ≤ step := by omega
      have : (i : ℤ) * step ≤ (K : ℤ) * step := mul_le_mul_of_nonneg_right hiZ hs0
      dsimp only [step] at this ⊢; linarith
    constructor
    · rw [← hpt0]; dsimp only [pt]
      apply div_le_div_of_nonneg_right _ (le_of_lt hdenR)
      have h1R : (((A_n : ℤ) * K : ℤ) : ℝ) ≤ (((A_n : ℤ) * K + (i : ℤ) * step : ℤ) : ℝ) := Int.cast_le.mpr h1
      simpa using h1R
    · rw [← hptK]; dsimp only [pt]
      apply div_le_div_of_nonneg_right _ (le_of_lt hdenR)
      have h2R : (((A_n : ℤ) * K + (i : ℤ) * step : ℤ) : ℝ) ≤ (((B_n : ℤ) * K : ℤ) : ℝ) := Int.cast_le.mpr h2
      have hKR : (((A_n : ℤ) * K + (K : ℤ) * step : ℤ) : ℝ) = (((B_n : ℤ) * K : ℤ) : ℝ) := by
        dsimp only [step]; push_cast; ring
      linarith
  have hint_all : ∀ k < K, IntervalIntegrable (fun x : ℝ => Real.log (R x) / (x * (1 - x))) volume (pt k) (pt (k + 1)) := by
    intro k hk
    have hmem_k := hpt_mem k (le_of_lt hk)
    have hmem_k1 := hpt_mem (k + 1) hk
    have hle : pt k ≤ pt (k + 1) := by
      dsimp only [pt]; apply div_le_div_of_nonneg_right _ (le_of_lt hdenR)
      have hs0 : (0 : ℤ) ≤ step := by dsimp only [step]; omega
      have hstepZ : (A_n : ℤ) * K + (k : ℤ) * step ≤ (A_n : ℤ) * K + ((k + 1 : ℕ) : ℤ) * step := by
        push_cast; nlinarith
      exact Int.cast_le.mpr hstepZ
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    intro x hx
    have hxI : x ∈ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D) := ⟨le_trans hmem_k.1 hx.1, le_trans hx.2 hmem_k1.2⟩
    have hRx : 0 < R x := lt_of_lt_of_le zero_lt_one (hge1 x hxI)
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hA0) hDpos) hxI.1)
    have hx1 : 1 - x ≠ 0 := by
      have : (B_n : ℝ) / D < 1 := (div_lt_one hDpos).mpr (Nat.cast_lt.mpr hBD); linarith [hxI.2]
    exact ((hcont x hxI).mono (fun y hy => ⟨le_trans hmem_k.1 hy.1, le_trans hy.2 hmem_k1.2⟩) |>.log (ne_of_gt hRx)).div
      (((continuousAt_id).mul (continuousAt_const.sub continuousAt_id)).continuousWithinAt)
      (mul_ne_zero hx0 hx1)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint_all
  rw [hpt0, hptK] at hsplit
  rw [← hsplit, segSumHi_eq, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  let l : ℤ := (A_n : ℤ) * K + (i : ℤ) * step
  let r : ℤ := l + step
  have hl_ge : (A_n : ℤ) * K ≤ l := by
    have : (0 : ℤ) ≤ (i : ℤ) * step := mul_nonneg (Int.natCast_nonneg i) (by omega); dsimp only [l]; linarith
  have hr_le : r ≤ (B_n : ℤ) * K := by
    have hi1 : (i : ℤ) + 1 ≤ K := by omega
    have hs0 : (0 : ℤ) ≤ step := by omega
    have : ((i : ℤ) + 1) * step ≤ (K : ℤ) * step := mul_le_mul_of_nonneg_right hi1 hs0
    dsimp only [r, l, step] at this ⊢; linarith
  have hl_lt_r : l < r := by dsimp only [r]; omega
  have hl0Z : (0 : ℤ) < l := by
    have hAK : (0 : ℤ) < (A_n : ℤ) * K := mul_pos (Int.natCast_pos.mpr hA0) (Int.natCast_pos.mpr hK)
    linarith
  have hr_lt_den : r < den := by
    have : (B_n : ℤ) * K < (D : ℤ) * K := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hBD) (Int.natCast_pos.mpr hK)
    dsimp only [den]; linarith
  have hpt_i : pt i = (l : ℝ) / (den : ℝ) := rfl
  have hpt_i1 : pt (i + 1) = (r : ℝ) / (den : ℝ) := by dsimp only [pt, r, l]; push_cast; ring
  have hsub : Icc (pt i) (pt (i + 1)) ⊆ Icc ((A_n : ℝ) / D) ((B_n : ℝ) / D) :=
    fun y hy => ⟨le_trans (hpt_mem i (le_of_lt hi)).1 hy.1, le_trans hy.2 (hpt_mem (i + 1) hi).2⟩
  have hpti0 : 0 < pt i := by rw [hpt_i]; exact div_pos (Int.cast_pos.mpr hl0Z) hdenR
  have hpt_le : pt i ≤ pt (i + 1) := by
    rw [hpt_i, hpt_i1]; exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_of_lt hl_lt_r)) (le_of_lt hdenR)
  have hpti1 : pt (i + 1) < 1 := by rw [hpt_i1, div_lt_one hdenR]; exact Int.cast_lt.mpr hr_lt_den
  have hstep_int :
      let p_end := if inc then r else l
      ∫ x in pt i..pt (i + 1), Real.log (R x) / (x * (1 - x))
        ≤ Real.log (R ((p_end : ℝ) / (den : ℝ))) * Real.log (pt (i + 1) * (1 - pt i) / (pt i * (1 - pt (i + 1)))) := by
    cases hinc : inc <;> simp only [hinc, ↓reduceIte, Bool.false_eq_true] at hmono ⊢
    · have hb := integral_log_div_bounds hpti0 hpt_le hpti1 (hcont.mono hsub)
        (fun x hx => hmono (hsub hx) (hpt_mem (i + 1) hi) hx.2) (hge1 _ (hpt_mem (i + 1) hi))
        (fun x hx => hmono (hpt_mem i (le_of_lt hi)) (hsub hx) hx.1)
      simpa [hpt_i] using hb.2
    · have hb := integral_log_div_bounds hpti0 hpt_le hpti1 (hcont.mono hsub)
        (fun x hx => hmono (hpt_mem i (le_of_lt hi)) (hsub hx) hx.1) (hge1 _ (hpt_mem i (le_of_lt hi)))
        (fun x hx => hmono (hsub hx) (hpt_mem (i + 1) hi) hx.2)
      simpa [hpt_i1] using hb.2
  have hw_eq : pt (i + 1) * (1 - pt i) / (pt i * (1 - pt (i + 1)))
      = ((r * (den - l) : ℤ) : ℝ) / ((l * (den - r) : ℤ) : ℝ) := by
    rw [hpt_i, hpt_i1]; push_cast
    have hden' : (den : ℝ) ≠ 0 := ne_of_gt hdenR
    have hl' : (l : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hl0Z)
    have hdr' : (den : ℝ) - (r : ℝ) ≠ 0 := by have : (r : ℝ) < (den : ℝ) := Int.cast_lt.mpr hr_lt_den; linarith
    field_simp
  have hwq_pos : (0 : ℤ) < l * (den - r) := mul_pos hl0Z (by omega)
  have hwp_ge : l * (den - r) ≤ r * (den - l) := by nlinarith
  have hw_hi := real_le_logHiInt hwq_pos hwp_ge
  have hw_nn : (0 : ℝ) ≤ (S : ℝ) * Real.log (((r * (den - l) : ℤ) : ℝ) / ((l * (den - r) : ℤ) : ℝ)) := by
    have hS0 : (0 : ℝ) ≤ S := by norm_num [S]
    exact mul_nonneg hS0 (Real.log_nonneg ((one_le_div (Int.cast_pos.mpr hwq_pos)).mpr (Int.cast_le.mpr hwp_ge)))
  let p_end := if inc then r else l
  have hp_ge : (A_n : ℤ) * K ≤ p_end := by cases inc <;> dsimp only [p_end] <;> omega
  have hp_le : p_end ≤ (B_n : ℤ) * K := by cases inc <;> dsimp only [p_end] <;> omega
  have hrat_end := hrat p_end hp_ge hp_le
  set rp := (numDenR p_end den).1
  set rq := (numDenR p_end den).2
  have hr_hi := real_le_logHiInt hrat_end.1 hrat_end.2.1
  have hr_nn : (0 : ℝ) ≤ (S : ℝ) * Real.log ((rp : ℝ) / (rq : ℝ)) := by
    have hS0 : (0 : ℝ) ≤ S := by norm_num [S]
    exact mul_nonneg hS0 (Real.log_nonneg ((one_le_div (Int.cast_pos.mpr hrat_end.1)).mpr (Int.cast_le.mpr hrat_end.2.1)))
  have hprod : ((S : ℝ) * Real.log ((rp : ℝ) / (rq : ℝ)))
      * ((S : ℝ) * Real.log (((r * (den - l) : ℤ) : ℝ) / ((l * (den - r) : ℤ) : ℝ)))
      ≤ (logHiInt rp rq : ℝ) * (logHiInt (r * (den - l)) (l * (den - r)) : ℝ) :=
    mul_le_mul hr_hi hw_hi hw_nn (le_trans hr_nn hr_hi)
  have hterm_eq : (stepHiTerm A_n B_n D K numDenR inc i : ℝ)
      = (logHiInt rp rq : ℝ) * (logHiInt (r * (den - l)) (l * (den - r)) : ℝ) := by
    unfold stepHiTerm
    cases hinc : inc <;> simp [hinc, rp, rq, p_end, den, step, l, r]
  rw [hterm_eq]
  rw [show (rp : ℝ) / (rq : ℝ) = R ((p_end : ℝ) / (den : ℝ)) from by simpa [den] using hrat_end.2.2] at hprod
  rw [← hw_eq] at hprod
  have hS2 : (0 : ℝ) ≤ (S : ℝ) ^ 2 := sq_nonneg _
  have hstep_S2 := mul_le_mul_of_nonneg_left hstep_int hS2
  linarith

/-- Rational numerators/denominators of `R1(b_n/b_d, p/q)`, `R2(p/q)`, `R3(p/q)`. -/
def r1Rat (bn bd p q : ℤ) : ℤ × ℤ :=
  (bn * q * q, (q - 2 * p) * ((bd - bn) * q - bd * p))

def r2Rat (p q : ℤ) : ℤ × ℤ := (q, q - 2 * p)
def r3Rat (p q : ℤ) : ℤ × ℤ := (q - 2 * p, p)

/-- Certified integer lower bound on `2 * S^2 * J4(59/100)` (`b = 41/100`, `D = 300`, `K = 20`). -/
def twoJ4_59_lo : ℤ :=
  2 * (segSumLo 27 54 300 20 (r1Rat 41 100) true
     + segSumLo 54 75 300 20 r2Rat true
     + segSumLo 75 100 300 20 r3Rat false)

/-- Certified integer upper bound on `2 * S^2 * J4(3/5)` (`b = 2/5`, `D = 60`, `K = 200`). -/
def twoJ4_60_hi : ℤ :=
  2 * (segSumHi 6 12 60 200 (r1Rat 2 5) true
     + segSumHi 12 15 60 200 r2Rat true
     + segSumHi 15 20 60 200 r3Rat false)

set_option maxRecDepth 4000 in
theorem twoJ4_59_lo_gt_S2 : S * S < twoJ4_59_lo := by decide

set_option maxRecDepth 4000 in
theorem twoJ4_60_hi_lt_S2 : twoJ4_60_hi < S * S := by decide

/-! ### 5. End-to-end certified theorems `1 < 2 * J4 (59/100)` and `2 * J4 (3/5) < 1` -/

private lemma r1_props {b : ℝ} (hb1 : 1 / 3 < b) (hb2 : b < 1 / 2) :
    ContinuousOn (R1 b) (Icc (1 / 2 - b) (1 - 2 * b))
    ∧ (∀ x ∈ Icc (1 / 2 - b) (1 - 2 * b), 1 ≤ R1 b x)
    ∧ MonotoneOn (R1 b) (Icc (1 / 2 - b) (1 - 2 * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold R1
    have h1 : 1 - 2 * x ≠ 0 := by linarith [hx.2]
    have h2 : 1 - b - x ≠ 0 := by linarith [hx.2]
    exact (continuousAt_const.div
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).mul
       (continuousAt_const.sub continuousAt_id)) (mul_ne_zero h1 h2)).continuousWithinAt
  · intro x hx
    unfold R1
    have h1 : 0 < 1 - 2 * x := by linarith [hx.2]
    have h2 : 0 < 1 - b - x := by linarith [hx.2]
    rw [one_le_div (mul_pos h1 h2)]
    nlinarith [hx.1, hx.2]
  · intro x hx y hy hxy
    unfold R1
    have hx1 : 0 < 1 - 2 * x := by linarith [hx.2]
    have hx2 : 0 < 1 - b - x := by linarith [hx.2]
    have hy1 : 0 < 1 - 2 * y := by linarith [hy.2]
    have hy2 : 0 < 1 - b - y := by linarith [hy.2]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos hy1 hy2) (by nlinarith)

private lemma r2_props {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 4) :
    ContinuousOn R2 (Icc a (1 / 4)) ∧ (∀ x ∈ Icc a (1 / 4), 1 ≤ R2 x) ∧ MonotoneOn R2 (Icc a (1 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; unfold R2
    have hne : 1 - 2 * x ≠ 0 := by linarith [hx.2]
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
      hne).continuousWithinAt
  · intro x hx; unfold R2; rw [one_le_div (by linarith [hx.2])]; linarith [hx.1]
  · intro x hx y hy hxy; unfold R2
    exact div_le_div_of_nonneg_left zero_le_one (by linarith [hy.2]) (by linarith)

private lemma r3_props :
    ContinuousOn R3 (Icc (1 / 4) (1 / 3)) ∧ (∀ x ∈ Icc (1 / 4) (1 / 3), 1 ≤ R3 x)
    ∧ AntitoneOn R3 (Icc (1 / 4) (1 / 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; unfold R3
    have hne : x ≠ 0 := by linarith [hx.1]
    exact ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div continuousAt_id
      hne).continuousWithinAt
  · intro x hx; unfold R3; rw [one_le_div (by linarith [hx.1])]; linarith [hx.2]
  · intro x hx y hy hxy; unfold R3
    rw [div_le_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]; nlinarith

/-- Certified lower bound: `1 < 2 * J4 (59 / 100)`, proving `theta_*^(4) > 0.59`. -/
theorem two_J4_59_gt_one : (1 : ℝ) < 2 * J4 (59 / 100) := by
  have hb : (1 : ℝ) - 59 / 100 = 41 / 100 := by norm_num
  have h1p := r1_props (b := 41 / 100) (by norm_num) (by norm_num)
  have h2p := r2_props (a := 18 / 100) (by norm_num) (by norm_num)
  have h3p := r3_props
  have hs1 : (segSumLo 27 54 300 20 (r1Rat 41 100) true : ℝ)
      ≤ (S : ℝ) ^ 2 * ∫ x in ((27 : ℝ) / 300)..((54 : ℝ) / 300), Real.log (R1 (41 / 100) x) / (x * (1 - x)) := by
    apply seg_ge_segSumLo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa [show ((27 : ℝ) / 300) = 1 / 2 - 41 / 100 by norm_num, show ((54 : ℝ) / 300) = 1 - 2 * (41 / 100) by norm_num] using h1p.1
    · simpa [show ((27 : ℝ) / 300) = 1 / 2 - 41 / 100 by norm_num, show ((54 : ℝ) / 300) = 1 - 2 * (41 / 100) by norm_num] using h1p.2.1
    · simpa [show ((27 : ℝ) / 300) = 1 / 2 - 41 / 100 by norm_num, show ((54 : ℝ) / 300) = 1 - 2 * (41 / 100) by norm_num] using h1p.2.2
    · intro p hp1 hp2
      norm_num at hp1 hp2
      dsimp only [r1Rat, R1]
      refine ⟨by norm_num; nlinarith, by norm_num; nlinarith, ?_⟩
      push_cast; field_simp; ring
  have hs2 : (segSumLo 54 75 300 20 r2Rat true : ℝ)
      ≤ (S : ℝ) ^ 2 * ∫ x in ((54 : ℝ) / 300)..((75 : ℝ) / 300), Real.log (R2 x) / (x * (1 - x)) := by
    apply seg_ge_segSumLo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa [show ((54 : ℝ) / 300) = 18 / 100 by norm_num, show ((75 : ℝ) / 300) = 1 / 4 by norm_num] using h2p.1
    · simpa [show ((54 : ℝ) / 300) = 18 / 100 by norm_num, show ((75 : ℝ) / 300) = 1 / 4 by norm_num] using h2p.2.1
    · simpa [show ((54 : ℝ) / 300) = 18 / 100 by norm_num, show ((75 : ℝ) / 300) = 1 / 4 by norm_num] using h2p.2.2
    · intro p hp1 hp2; norm_num at hp1 hp2; dsimp only [r2Rat, R2]
      refine ⟨by omega, by omega, ?_⟩; push_cast; field_simp; ring
  have hs3 : (segSumLo 75 100 300 20 r3Rat false : ℝ)
      ≤ (S : ℝ) ^ 2 * ∫ x in ((75 : ℝ) / 300)..((100 : ℝ) / 300), Real.log (R3 x) / (x * (1 - x)) := by
    apply seg_ge_segSumLo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa [show ((75 : ℝ) / 300) = 1 / 4 by norm_num, show ((100 : ℝ) / 300) = 1 / 3 by norm_num] using h3p.1
    · simpa [show ((75 : ℝ) / 300) = 1 / 4 by norm_num, show ((100 : ℝ) / 300) = 1 / 3 by norm_num] using h3p.2.1
    · simpa [show ((75 : ℝ) / 300) = 1 / 4 by norm_num, show ((100 : ℝ) / 300) = 1 / 3 by norm_num] using h3p.2.2
    · intro p hp1 hp2; norm_num at hp1 hp2; dsimp only [r3Rat, R3]
      refine ⟨by omega, by omega, ?_⟩; push_cast; field_simp; ring
  have hdec : ((S : ℝ) ^ 2) < (twoJ4_59_lo : ℝ) := by
    have := Int.cast_lt (R := ℝ).mpr twoJ4_59_lo_gt_S2
    push_cast at this; linarith
  have hS2pos : (0 : ℝ) < (S : ℝ) ^ 2 := by norm_num [S]
  unfold twoJ4_59_lo at hdec
  push_cast at hdec
  unfold J4
  simp only [hb, show (1 / 2 - (41 : ℝ) / 100) = 27 / 300 by norm_num,
    show (1 - 2 * ((41 : ℝ) / 100)) = 54 / 300 by norm_num,
    show ((1 : ℝ) / 4) = 75 / 300 by norm_num, show ((1 : ℝ) / 3) = 100 / 300 by norm_num]
  nlinarith

/-- Certified upper bound: `2 * J4 (3 / 5) < 1`, proving `theta_*^(4) < 3/5 = 0.60`. -/
theorem two_J4_60_lt_one : 2 * J4 (3 / 5) < (1 : ℝ) := by
  have hb : (1 : ℝ) - 3 / 5 = 2 / 5 := by norm_num
  have h1p := r1_props (b := 2 / 5) (by norm_num) (by norm_num)
  have h2p := r2_props (a := 1 / 5) (by norm_num) (by norm_num)
  have h3p := r3_props
  have hs1 : (S : ℝ) ^ 2 * ∫ x in ((6 : ℝ) / 60)..((12 : ℝ) / 60), Real.log (R1 (2 / 5) x) / (x * (1 - x))
      ≤ (segSumHi 6 12 60 200 (r1Rat 2 5) true : ℝ) := by
    apply seg_le_segSumHi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa [show ((6 : ℝ) / 60) = 1 / 2 - 2 / 5 by norm_num, show ((12 : ℝ) / 60) = 1 - 2 * (2 / 5) by norm_num] using h1p.1
    · simpa [show ((6 : ℝ) / 60) = 1 / 2 - 2 / 5 by norm_num, show ((12 : ℝ) / 60) = 1 - 2 * (2 / 5) by norm_num] using h1p.2.1
    · simpa [show ((6 : ℝ) / 60) = 1 / 2 - 2 / 5 by norm_num, show ((12 : ℝ) / 60) = 1 - 2 * (2 / 5) by norm_num] using h1p.2.2
    · intro p hp1 hp2; norm_num at hp1 hp2; dsimp only [r1Rat, R1]
      refine ⟨by norm_num; nlinarith, by norm_num; nlinarith, ?_⟩; push_cast; field_simp; ring
  have hs2 : (S : ℝ) ^ 2 * ∫ x in ((12 : ℝ) / 60)..((15 : ℝ) / 60), Real.log (R2 x) / (x * (1 - x))
      ≤ (segSumHi 12 15 60 200 r2Rat true : ℝ) := by
    apply seg_le_segSumHi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa [show ((12 : ℝ) / 60) = 1 / 5 by norm_num, show ((15 : ℝ) / 60) = 1 / 4 by norm_num] using h2p.1
    · simpa [show ((12 : ℝ) / 60) = 1 / 5 by norm_num, show ((15 : ℝ) / 60) = 1 / 4 by norm_num] using h2p.2.1
    · simpa [show ((12 : ℝ) / 60) = 1 / 5 by norm_num, show ((15 : ℝ) / 60) = 1 / 4 by norm_num] using h2p.2.2
    · intro p hp1 hp2; norm_num at hp1 hp2; dsimp only [r2Rat, R2]
      refine ⟨by omega, by omega, ?_⟩; push_cast; field_simp; ring
  have hs3 : (S : ℝ) ^ 2 * ∫ x in ((15 : ℝ) / 60)..((20 : ℝ) / 60), Real.log (R3 x) / (x * (1 - x))
      ≤ (segSumHi 15 20 60 200 r3Rat false : ℝ) := by
    apply seg_le_segSumHi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa [show ((15 : ℝ) / 60) = 1 / 4 by norm_num, show ((20 : ℝ) / 60) = 1 / 3 by norm_num] using h3p.1
    · simpa [show ((15 : ℝ) / 60) = 1 / 4 by norm_num, show ((20 : ℝ) / 60) = 1 / 3 by norm_num] using h3p.2.1
    · simpa [show ((15 : ℝ) / 60) = 1 / 4 by norm_num, show ((20 : ℝ) / 60) = 1 / 3 by norm_num] using h3p.2.2
    · intro p hp1 hp2; norm_num at hp1 hp2; dsimp only [r3Rat, R3]
      refine ⟨by omega, by omega, ?_⟩; push_cast; field_simp; ring
  have hdec : (twoJ4_60_hi : ℝ) < (S : ℝ) ^ 2 := by
    have := Int.cast_lt (R := ℝ).mpr twoJ4_60_hi_lt_S2
    push_cast at this; linarith
  have hS2pos : (0 : ℝ) < (S : ℝ) ^ 2 := by norm_num [S]
  unfold twoJ4_60_hi at hdec
  push_cast at hdec
  unfold J4
  simp only [hb, show (1 / 2 - (2 : ℝ) / 5) = 6 / 60 by norm_num,
    show (1 - 2 * ((2 : ℝ) / 5)) = 12 / 60 by norm_num,
    show ((1 : ℝ) / 4) = 15 / 60 by norm_num, show ((1 : ℝ) / 3) = 20 / 60 by norm_num]
  nlinarith

#print axioms two_J4_59_gt_one
#print axioms two_J4_60_lt_one

end TwinPrimes.ParityBarriers.Rank4ThresholdCert
