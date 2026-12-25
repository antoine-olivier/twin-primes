import TwinPrimes.TwinUpperBound.ThirdMarkRecovery

/-!
@domain: TwinUpperBound
@role: theorem
@status: conditional-on:Hyp
@requires: TwinPrimes.TwinUpperBound.ThirdMarkRecovery
@provides: dense, lastChoice, zoomChoice, dense_bound, final_bound, final_standard, gain_formula, strong_fourth, slice_gain_mono, five_tangent, zoom_bound, zoom_standard
@combines-with: ThirdMarkRecovery, UpperSieveContract, UpperTarget

Explicit final coefficients. The hypotheses contain three asymptotic
estimates on actual counts. No distribution result is asserted here. -/
open Filter
noncomputable section
namespace TwinPrimes.TwinUpperBound.TwinUpper316
open DyadicWindowing FixedCutoffBridge FifthEdgeBound ThirdMarkRecovery
open SingularSeriesEndpoints (singularSeries standardCount)
open LocalWindowTransfer (T)

def dense : Choice :=
  { routed 569369275909 (1847160631332 + 1787632988800) with credit := 4272771491949 }

def lastChoice : Choice := { dense with fifth := 887838757969 }

theorem dense_bound :
    0 ≤ c dense ∧ c dense ≤ 189776414133416392070654111504 / (6*T^2) ∧
    189776414133416392070654111504 / (6*T^2) < 3.162941 := by
  norm_num [c, u, v, w, dense, routed, revised, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem final_bound :
    3.162912 < c lastChoice ∧ c lastChoice ≤ 189774776424598792070654111504 / (6*T^2) ∧
    189774776424598792070654111504 / (6*T^2) < 3.162913 := by
  norm_num [c, u, v, w, lastChoice, dense, routed, revised, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem final_standard (h : Hyp lastChoice) :
    (limsup (fun x => standardCount x / mainTerm singularSeries x) atTop
      ≤ 189774776424598792070654111504 / (6*T^2)) ∧
    (limsup (fun x => count x / mainTerm singularSeries x) atTop
      ≤ 189774776424598792070654111504 / (6*T^2)) ∧
    (∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.162913) := by
  have hc : 0 ≤ c lastChoice := le_trans (by norm_num) final_bound.1.le
  obtain ⟨hl, hm, he⟩ := transfer h hc (final_bound.2.1.trans_lt final_bound.2.2)
  exact ⟨hl.trans final_bound.2.1, hm.trans final_bound.2.1, he⟩

/-- Normalized difference of ordinary upper densities on a fourth interval. -/
theorem gain_formula {a u : ℝ} (ha : a < 1) (hu : 0 ≤ u) :
    2/(1-a) - 2/(1-a+u) = 2*u/((1-a)*(1-a+u)) := by
  have hp : 0 < 1-a := sub_pos.mpr ha
  have hq : 0 < 1-a+u := by linarith
  field_simp
  ring

/-- The selected fourth allowance meets the stronger upper recursion condition. -/
theorem strong_fourth {w y e : ℝ} (hw : 1/4 ≤ w) (he : e+w ≤ 5/8)
    (hy : y < e) : 2 + y/(e-y) ≤ (1-w-y)/(e-y) := by
  have h := sub_pos.mpr hy
  field_simp
  linarith

/-- Lower evaluation at the left endpoint of each fourth-mark slice.
The same nonnegative monotone table must apply throughout the slice. -/
theorem slice_gain_mono {a b u : ℝ} {G : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (hu : 0 ≤ u)
    (hG : Monotone G) (hg : 0 ≤ G (a/(1-a+u))) :
    2*u/((1-a)*(1-a+u)) + G (a/(1-a+u))/(1-a+u) ≤
    2*u/((1-b)*(1-b+u)) + G (b/(1-b+u))/(1-b+u) := by
  have hp : 0 < 1-b := by linarith
  have hq : 0 < 1-b+u := by linarith
  have hr : 1-b ≤ 1-a := by linarith
  have hs : 1-b+u ≤ 1-a+u := by linarith
  have harg : a/(1-a+u) ≤ b/(1-b+u) :=
    (div_le_div_of_nonneg_left ha hq hs).trans (div_le_div_of_nonneg_right hab hq.le)
  exact add_le_add
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hu) (mul_pos hp hq)
      (mul_le_mul hr hs hq.le (hp.le.trans hr)))
    ((div_le_div_of_nonneg_left hg hq hs).trans
      (div_le_div_of_nonneg_right (hG harg) hq.le))

/-- The five normalized prime factors on each slice have mean one
coordinatewise. This affine lower bound integrates to one there. -/
theorem five_tangent {a b c d e : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) :
    6-a-b-c-d-e ≤ 1/(a*b*c*d*e) := by
  have hab := mul_pos ha hb
  have habc := mul_pos hab hc
  have habcd := mul_pos habc hd
  have hp := mul_pos habcd he
  have h := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hp)
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, Real.log_mul habcd.ne' he.ne',
    Real.log_mul habc.ne' hd.ne', Real.log_mul hab.ne' hc.ne', Real.log_mul ha.ne' hb.ne'] at h
  linarith only [h, Real.log_le_sub_one_of_pos ha, Real.log_le_sub_one_of_pos hb,
    Real.log_le_sub_one_of_pos hc, Real.log_le_sub_one_of_pos hd, Real.log_le_sub_one_of_pos he]

#print axioms slice_gain_mono
#print axioms five_tangent
#print axioms dense_bound
#print axioms final_bound
#print axioms final_standard
#print axioms gain_formula
#print axioms strong_fourth
def zoomChoice : Choice := { lastChoice with credit := 4304753954352 }

theorem zoom_bound :
    3.162909 < c zoomChoice ∧ c zoomChoice ≤ 189774584529824374070654111504 / (6*T^2) ∧
    189774584529824374070654111504 / (6*T^2) < 3.162910 := by
  norm_num [c, u, v, w, zoomChoice, lastChoice, dense, routed, revised, edges, fifth, fine, EnhancedBetaBound.referencePrice, T]

theorem zoom_standard (h : Hyp zoomChoice) :
    (limsup (fun x => standardCount x / mainTerm singularSeries x) atTop ≤
       189774584529824374070654111504 / (6*T^2)) ∧
    (limsup (fun x => count x / mainTerm singularSeries x) atTop ≤
       189774584529824374070654111504 / (6*T^2)) ∧
    (∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.162910) := by
  have hc : 0 ≤ c zoomChoice := le_trans (by norm_num) zoom_bound.1.le
  obtain ⟨hl, hm, he⟩ := transfer h hc (zoom_bound.2.1.trans_lt zoom_bound.2.2)
  exact ⟨hl.trans zoom_bound.2.1, hm.trans zoom_bound.2.1, he⟩

#print axioms zoom_bound
#print axioms zoom_standard
end TwinPrimes.TwinUpperBound.TwinUpper316
