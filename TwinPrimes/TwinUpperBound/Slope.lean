import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Analysis.Calculus.Deriv.MeanValue, Mathlib.Analysis.SpecialFunctions.Pow.Deriv, Mathlib.Analysis.Convex.Integral, Mathlib.Analysis.Convex.SpecificFunctions.Basic
@provides: normed, slope, logFloor, factor, dropLog, riseLog, gridSlope, single, chain, pointwise, cauchy, floorBound, taylor, jensen, weighted190, weighted, meanDrop, meanRise, combine, gridRatio, joint
@combines-with: ThirdCell, EnhancedBetaBound, ThirdMarkRecovery

Restricted third integral, reviews/asym.md §4.
The grid construction, support and identification of the derivative are external.
All endpoints are included. No division by the density. -/

namespace RestrictedThird
open Set

variable {f : ℝ → ℝ} {a b c x y : ℝ}

/-- The cross-multiplied grid check works even at a zero prefix. -/
theorem gridSlope {N j T G U v d w : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hG : 0 ≤ G) (hc : 0 ≤ c)
    (hv : j ≤ N * v) (hw : T ^ 2 * w ≤ U)
    (hgrid : c * N * U ≤ (N + j) * T * G)
    (hd : x * d = (1 + v) * (G / T)) :
    c * w ≤ x * d := by
  rw [hd]
  apply le_of_mul_le_mul_left _ (show 0 < N * T ^ 2 by positivity)
  calc
    _ = c * N * (T ^ 2 * w) := by ring
    _ ≤ c * N * U := mul_le_mul_of_nonneg_left hw (mul_nonneg hc hN.le)
    _ ≤ (N + j) * T * G := hgrid
    _ ≤ (N + N * v) * T * G := by gcongr
    _ = _ := by field_simp

noncomputable def normed (f : ℝ → ℝ) (c x : ℝ) := f x / x ^ c

theorem single (ha : 0 < a) (hf : ContinuousOn f (Icc a b))
    (hs : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ c * f t ≤ t * deriv f t) :
    MonotoneOn (normed f c) (Icc a b) := by
  have hc : ContinuousOn (normed f c) (Icc a b) := by
    refine hf.div (continuousOn_id.rpow_const (fun t ht => Or.inl (ha.trans_le ht.1).ne')) ?_
    exact fun t ht => (Real.rpow_pos_of_pos (ha.trans_le ht.1) c).ne'
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
    (f' := fun t => (deriv f t * t ^ c - f t * (c * t ^ (c - 1))) / (t ^ c) ^ 2)
  · rw [interior_Icc]
    intro t ht
    have hp := ha.trans ht.1
    exact (((hs t ht).1.hasDerivAt.fun_div
      (Real.hasDerivAt_rpow_const (p := c) (Or.inl hp.ne'))
      (Real.rpow_pos_of_pos hp c).ne')).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    have hp := ha.trans ht.1
    apply div_nonneg _ (sq_nonneg _)
    rw [Real.rpow_sub_one hp.ne']
    have h := mul_nonneg (sub_nonneg.mpr (hs t ht).2)
      (div_nonneg (Real.rpow_pos_of_pos hp c).le hp.le)
    convert h using 1
    field_simp

/-- Finite gluing, with no derivative required at grid knots. -/
theorem chain (K : Finset ℝ) (ha : 0 < a) (hf : ContinuousOn f (Icc a b))
    (hs : ∀ t ∈ Ioo a b, t ∉ K → DifferentiableAt ℝ f t ∧ c * f t ≤ t * deriv f t)
    (hab : a ≤ b) : normed f c a ≤ normed f c b := by
  induction K using Finset.induction_on generalizing a b with
  | empty =>
    exact single ha hf (fun t ht => hs t ht (by simp))
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | @insert k K _ ih =>
    by_cases hk : k ∈ Ioo a b
    · have h₁ := ih ha (hf.mono (Icc_subset_Icc_right hk.2.le))
        (fun t ht h => hs t ⟨ht.1, ht.2.trans hk.2⟩
          (by simp [ht.2.ne, h])) hk.1.le
      have h₂ := ih (ha.trans hk.1) (hf.mono (Icc_subset_Icc_left hk.1.le))
        (fun t ht h => hs t ⟨hk.1.trans ht.1, ht.2⟩
          (by simp [ht.1.ne', h])) hk.2.le
      exact h₁.trans h₂
    · apply ih ha hf _ hab
      intro t ht h
      have hne : t ≠ k := fun he => hk (he ▸ ht)
      exact hs t ht (by simp [hne, h])

theorem pointwise (K : Finset ℝ) {B R z Z old : ℝ}
    (hB : 0 < B) (hBR : B ≤ R) (hz : 0 < z) (hzZ : z ≤ Z) (hZ : Z / B ≤ 1 / 2)
    (hf : ContinuousOn f (Ioc 0 (1 / 2)))
    (hs : ∀ t ∈ Ioo 0 (1 / 2), t ∉ K → DifferentiableAt ℝ f t ∧ c * f t ≤ t * deriv f t)
    (hold : old ≤ f (z / R)) :
    old / R * (R / B) ^ (1 + c) * (Z / z) ^ c ≤ f (Z / B) / B := by
  have hR := hB.trans_le hBR
  have hZ' := hz.trans_le hzZ
  have hx := div_pos hz hR
  have hy := div_pos hZ' hB
  have hxy : z / R ≤ Z / B := by gcongr
  have h := chain K hx (hf.mono (fun _ ht => ⟨hx.trans_le ht.1, ht.2.trans hZ⟩))
    (fun t ht => hs t ⟨hx.trans ht.1, ht.2.trans_le hZ⟩) hxy
  unfold normed at h
  have h' := (div_le_div_of_nonneg_right hold (Real.rpow_pos_of_pos hx c).le).trans h
  have h'' := (le_div_iff₀ (Real.rpow_pos_of_pos hy c)).mp h'
  apply le_trans _ (div_le_div_of_nonneg_right h'' hB.le)
  rw [add_comm (1 : ℝ) c, Real.rpow_add_one (div_pos hR hB).ne',
    Real.div_rpow hR.le hB.le, Real.div_rpow hZ'.le hz.le,
    Real.div_rpow hz.le hR.le, Real.div_rpow hZ'.le hB.le]
  apply le_of_eq
  field_simp


/-- Two-denominator Cauchy with a rational lower bound on the square root. -/
theorem cauchy {A D r W V : ℝ} (hA : 0 < A) (hW : 0 < W) (hV : 0 < V)
    (hr : r ^ 2 ≤ A * D) :
    (A + D + 2 * r) / (W + V) ≤ A / W + D / V := by
  apply le_of_mul_le_mul_left _ (show 0 < A * W * V * (W + V) by positivity)
  have he : A * W * V * (W + V) * (A / W + D / V) -
      A * W * V * (W + V) * ((A + D + 2 * r) / (W + V)) =
      (A * V - r * W) ^ 2 + (A * D - r ^ 2) * W ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _)))

noncomputable def slope : ℝ := 189080673470097 / 100000000000000
noncomputable def logFloor : ℝ := 765091006397191 / 62550000000000000
noncomputable def factor : ℝ := 101230678358996 / 100000000000000

theorem floorBound {W V L : ℝ} (hW : 0 < W) (hV : 0 < V)
    (hs : W + V = 1251 / 2000)
    (hL : (9 / 2 + 3 * slope / 2) / W + ((1 + slope) * (3 / 2)) / V ≤ 3000 * L) :
    logFloor ≤ L := by
  have hc := cauchy (A := 9 / 2 + 3 * slope / 2) (D := (1 + slope) * (3 / 2))
    (r := 564015499390641 / 100000000000000) (by norm_num [slope]) hW hV (by norm_num [slope])
  rw [hs] at hc
  have h := hc.trans hL
  unfold slope at h
  unfold logFloor
  linarith only [h]

set_option maxHeartbeats 600000 in
theorem taylor : factor ≤ Real.exp logFloor := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (show 0 ≤ logFloor by norm_num [logFloor]) 7)
  norm_num [factor, logFloor, Finset.sum_range_succ, Nat.factorial]

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Joint probability law. Independence of the factors is not required. -/
theorem jensen {W V : ℝ} {L : Ω → ℝ} (hW : 0 < W) (hV : 0 < V)
    (hs : W + V = 1251 / 2000)
    (hL : (9 / 2 + 3 * slope / 2) / W + ((1 + slope) * (3 / 2)) / V ≤
      3000 * ∫ t, L t ∂μ)
    (hi : Integrable L μ) (he : Integrable (fun t => Real.exp (L t)) μ) :
    factor ≤ ∫ t, Real.exp (L t) ∂μ := by
  apply (taylor.trans (Real.exp_le_exp.mpr (floorBound hW hV hs hL))).trans
  exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (by simp) hi he

theorem weighted190 {J J' : ℝ}
    (hJ : factor * (366224437212 / 100000000000000) ≤ J)
    (hJ' : factor * (370939003725 / 100000000000000) ≤ J') :
    558483516990 / 100000000000000 ≤ J + J' / 2 := by
  unfold factor at *
  linarith only [hJ, hJ']

theorem weighted {J J' : ℝ}
    (hJ : factor * (366224437212 / 100000000000000) ≤ J)
    (hJ' : factor * (422249437251 / 100000000000000) ≤ J') :
    584454466954 / 100000000000000 ≤ J + J' / 2 := by
  unfold factor at *
  linarith only [hJ, hJ']


/-- Scaled logarithm for a decrement and for the increasing cutoff. -/
noncomputable def dropLog (t x : ℝ) := Real.log (t / (t - x / 3000))
noncomputable def riseLog (t x : ℝ) := Real.log ((t + x / 3000) / t)

theorem dropTangent {t m u : ℝ} (hu : 0 ≤ u) (ht : 0 < t - u / 3000)
    (hm : 0 < t - m / 6000) :
    t / (t - m / 6000) ^ 2 * u - m ^ 2 / (6000 * (t - m / 6000) ^ 2)
      ≤ 3000 * dropLog t u := by
  have ht' : 0 < t := by linarith
  have hd1 : 0 < t * 6000 - m := by linarith
  have hd2 : 0 < t * 6000 - u := by linarith
  have hd3 : 0 < t * 3000 - u := by linarith
  have hd : 0 < t - u / 6000 := by linarith
  apply le_trans (b := u / (t - u / 6000))
  · apply sub_nonneg.mp
    have e : u / (t - u / 6000) -
        (t / (t - m / 6000) ^ 2 * u - m ^ 2 / (6000 * (t - m / 6000) ^ 2)) =
        t * (u - m) ^ 2 / (6000 * (t - u / 6000) * (t - m / 6000) ^ 2) := by
      field_simp
      ring
    rw [e]
    positivity
  · let r := u / 3000 / (t - u / 3000)
    have hr : 0 ≤ r := by unfold r; positivity
    have e : t / (t - u / 3000) = 1 + r := by unfold r; field_simp; ring
    unfold dropLog
    rw [e]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hr)
      (by norm_num : (0 : ℝ) ≤ 3000))
    apply le_of_eq
    rw [mul_div_assoc', div_eq_div_iff hd.ne' (by positivity : r + 2 ≠ 0)]
    have hru : (t - u / 3000) * r = u / 3000 := mul_div_cancel₀ _ ht.ne'
    linarith only [hru]

theorem riseBound {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 / (t + 1 / 6000) * u ≤ 3000 * riseLog t u := by
  let r := u / 3000 / t
  have hr : 0 ≤ r := by unfold r; positivity
  have e : (t + u / 3000) / t = 1 + r := by unfold r; field_simp
  unfold riseLog
  rw [e]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hr)
    (by norm_num : (0 : ℝ) ≤ 3000))
  calc
    _ = u / (t + 1 / 6000) := by ring
    _ ≤ u / (t + u / 6000) := by gcongr
    _ = _ := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity : r + 2 ≠ 0)]
      unfold r
      field_simp
      ring

/-- Apply with m = 1/2 for each harmonic term, m = 3/2 for the residual. -/
theorem meanDrop {t m : ℝ} {X : Ω → ℝ} (hm : 0 < t - m / 6000)
    (hx : ∀ᵐ w ∂μ, 0 ≤ X w ∧ 0 < t - X w / 3000)
    (hi : Integrable X μ) (hl : Integrable (fun w => dropLog t (X w)) μ)
    (he : ∫ w, X w ∂μ = m) :
    m / (t - m / 6000) ≤ 3000 * ∫ w, dropLog t (X w) ∂μ := by
  have h := integral_mono_ae
    ((hi.const_mul (t / (t - m / 6000) ^ 2)).sub
      (integrable_const (m ^ 2 / (6000 * (t - m / 6000) ^ 2))))
    (hl.const_mul 3000) (hx.mono (fun _ hw => dropTangent hw.1 hw.2 hm))
  simp only [Pi.sub_apply] at h
  have hd1 : 0 < t * 6000 - m := by linarith
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, integral_const_mul, he] at h
  simp only [probReal_univ, one_smul] at h
  apply le_trans _ h
  apply le_of_eq
  field_simp

omit [IsProbabilityMeasure μ] in
theorem meanRise {t : ℝ} {X : Ω → ℝ} (ht : 0 < t)
    (hx : ∀ᵐ w ∂μ, 0 ≤ X w ∧ X w ≤ 1)
    (hi : Integrable X μ) (hl : Integrable (fun w => riseLog t (X w)) μ)
    (he : ∫ w, X w ∂μ = 1 / 2) :
    1 / (2 * (t + 1 / 6000)) ≤ 3000 * ∫ w, riseLog t (X w) ∂μ := by
  have h := integral_mono_ae (hi.const_mul (1 / (t + 1 / 6000)))
    (hl.const_mul 3000) (hx.mono (fun _ hw => riseBound ht hw.1 hw.2))
  rw [integral_const_mul, integral_const_mul, he] at h
  apply le_trans _ h
  apply le_of_eq
  rw [mul_comm (2 : ℝ), ← div_div, div_eq_mul_one_div _ (2 : ℝ)]


/-- X,Y,Z are t_i + 3/(4n), Q is z + 1/(2n), V is R - 3/(4n).
A,B,C,D,E are the five unscaled mean logarithms. -/
theorem combine {X Y Z Q V A B C D E : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hZ : 0 < Z) (hQ : 0 < Q) (hcut : 3 * Q ≤ X + Y + Z)
    (hA : (1 / 2) / X ≤ 3000 * A) (hB : (1 / 2) / Y ≤ 3000 * B)
    (hC : (1 / 2) / Z ≤ 3000 * C) (hD : (3 / 2) / V ≤ 3000 * D)
    (hE : 1 / (2 * Q) ≤ 3000 * E) :
    (9 / 2 + 3 * slope / 2) / (X + Y + Z) + ((1 + slope) * (3 / 2)) / V ≤
      3000 * (A + B + C + (1 + slope) * D + slope * E) := by
  have h₁ := cauchy (A := 1/2) (D := 1/2) (r := 1/2) (by norm_num) hX hY (by norm_num)
  rw [show (1:ℝ)/2 + 1/2 + 2*(1/2) = 2 by norm_num] at h₁
  have h₂ := cauchy (A := 2) (D := 1/2) (r := 1) (by norm_num)
    (add_pos hX hY) hZ (by norm_num)
  rw [show (2:ℝ) + 1/2 + 2*1 = 9/2 by norm_num] at h₂
  have h₃ : (3/2)/(X+Y+Z) ≤ 1/(2*Q) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hcut]
  have h₄ : (9/2)/(X+Y+Z) ≤ 3000 * (A + B + C) := by
    linarith only [h₁, h₂, hA, hB, hC]
  have h₅ := mul_le_mul_of_nonneg_left (h₃.trans hE) (show 0 ≤ slope by norm_num [slope])
  have h₆ := mul_le_mul_of_nonneg_left hD (show 0 ≤ 1 + slope by norm_num [slope])
  rw [add_div, show 3 * slope / 2 = slope * (3/2) by ring, mul_div_assoc, mul_div_assoc]
  linarith only [h₄, h₅, h₆]


/-- The certified minimum in checks/asym.py suffices for the chosen slope. -/
theorem gridRatio {N j T G U : ℝ} (hN : 0 < N) (hU : 0 < U)
    (h : 1569311831023027475000000000 / 829969452838451494701712203 ≤
      (N + j) * T * G / (N * U)) :
    slope * N * U ≤ (N + j) * T * G := by
  rw [mul_assoc]
  apply (le_div_iff₀ (mul_pos hN hU)).mp
  exact le_trans (by norm_num [slope]) h

/-- Combination on one probability space, including the exponential step.
The five moment bounds are supplied by meanDrop (four times) and meanRise. -/
theorem joint {X Y Z Q V : ℝ} {A B C D E : Ω → ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hQ : 0 < Q) (hV : 0 < V)
    (hcut : 3 * Q ≤ X + Y + Z) (hs : X + Y + Z + V = 1251 / 2000)
    (iA : Integrable A μ) (iB : Integrable B μ) (iC : Integrable C μ)
    (iD : Integrable D μ) (iE : Integrable E μ)
    (hA : (1 / 2) / X ≤ 3000 * ∫ t, A t ∂μ) (hB : (1 / 2) / Y ≤ 3000 * ∫ t, B t ∂μ)
    (hC : (1 / 2) / Z ≤ 3000 * ∫ t, C t ∂μ) (hD : (3 / 2) / V ≤ 3000 * ∫ t, D t ∂μ)
    (hE : 1 / (2 * Q) ≤ 3000 * ∫ t, E t ∂μ)
    (he : Integrable (fun t => Real.exp
      (A t + B t + C t + (1 + slope) * D t + slope * E t)) μ) :
    factor ≤ ∫ t, Real.exp (A t + B t + C t + (1 + slope) * D t + slope * E t) ∂μ := by
  have iAB : Integrable (fun t => A t + B t) μ := iA.add iB
  have iABC : Integrable (fun t => A t + B t + C t) μ := iAB.add iC
  have iABCD : Integrable (fun t => A t + B t + C t + (1 + slope) * D t) μ := iABC.add (iD.const_mul (1 + slope))
  apply jensen (L := fun t => A t + B t + C t + (1 + slope) * D t + slope * E t)
    (by positivity : 0 < X + Y + Z) hV hs _ (iABCD.add (iE.const_mul slope)) he
  rw [integral_add iABCD (iE.const_mul slope), integral_add iABC (iD.const_mul (1 + slope)),
    integral_add iAB iC, integral_add iA iB, integral_const_mul, integral_const_mul]
  exact combine hX hY hZ hQ hcut hA hB hC hD hE

#print axioms gridRatio
#print axioms joint
#print axioms combine
#print axioms meanDrop
#print axioms meanRise
#print axioms gridSlope
#print axioms single
#print axioms chain
#print axioms pointwise
#print axioms cauchy
#print axioms floorBound
#print axioms taylor
#print axioms jensen
#print axioms weighted
#print axioms weighted190
end RestrictedThird
