import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.MeasureTheory.Integral.Bochner.Basic, Mathlib.Algebra.Order.Field.Basic
@provides: invMean, denom, weight, line, CellMean, denom_pos, weight_bounds, clipped_range, affine_mean, line_le_mean, cell_weight, of_moments, coord_mean
@combines-with: ChordKernel1, ChordKernel2, ChordKernel3

Weight of the right endpoint in the chord rule of checks/kernel.py
and checks/refine.py. Use the doubled argument in kernel.py.
The reciprocal moment and independence of the other coordinates are
explicit inputs. The mean is abstract, so no measurability is implicit
in any assertion about the actual continuous box.
-/
namespace TwinPrimes.TwinUpperBound.ChordQuadrature

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {Ω : Type*}

/-- Only the affine combinations used below need to be integrable.
A mean here is a functional, with laws given as local hypotheses. -/
def invMean (v : K) := (2*v+1)/(2*v*(v+1))

def denom (v a B : K) := 4*((v+1)*a-v*B)

def weight (v a b B c : K) := max 0 (denom v a B/2-c-2*v*(B-b))

def line (v a B t : K) := B/(v+1) + (a/v-B/(v+1))*t

variable {v a b B c δ t : K}

theorem denom_pos (hv : 0 < v) (ha : t*v < a) (hab : b < a)
    (ht : 0 ≤ t) (hB : B = max b (t*(v+1))) : 0 < denom v a B := by
  have ha0 : 0 < a := lt_of_le_of_lt (mul_nonneg ht hv.le) ha
  have hv1 : 0 < v+1 := by linarith
  unfold denom
  rcases le_total b (t*(v+1)) with h | h
  · rw [hB, max_eq_right h]
    nlinarith only [mul_lt_mul_of_pos_right ha hv1]
  · rw [hB, max_eq_left h]
    nlinarith only [ha0, mul_lt_mul_of_pos_left hab hv]

theorem weight_bounds (hv : 0 < v) (hD : 0 < denom v a B)
    (hc : 0 ≤ c) (hb : b ≤ B) :
    0 ≤ weight v a b B c / denom v a B ∧ weight v a b B c / denom v a B ≤ 1 := by
  constructor
  · exact div_nonneg (le_max_left _ _) hD.le
  · rw [div_le_iff₀ hD, one_mul]
    exact max_le hD.le (by linarith [mul_nonneg hv.le (sub_nonneg.mpr hb)])

theorem clipped_range {u R : K} (hv : 0 < v) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : t*v < a) (ht : 0 ≤ t) (hr : b ≤ R) (hr' : R ≤ a)
    (hB : B = max b (t*(v+1))) :
    B/(v+1) ≤ max t (R/(v+u)) ∧ max t (R/(v+u)) ≤ a/v := by
  have hvu : 0 < v+u := by linarith
  have hv1 : 0 < v+1 := by linarith
  have ha0 : 0 < a := lt_of_le_of_lt (mul_nonneg ht hv.le) ha
  constructor
  · rw [div_le_iff₀ hv1, hB]
    have hn := ht.trans (le_max_left t (R/(v+u)))
    have hh := (div_le_iff₀ hvu).1 (le_max_right t (R/(v+u)))
    exact max_le (hr.trans (hh.trans (mul_le_mul_of_nonneg_left (by linarith) hn)))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hv1.le)
  · refine max_le ((le_div_iff₀ hv).2 ha.le) ?_
    exact (div_le_div_of_nonneg_right hr' hvu.le).trans
      (div_le_div_of_nonneg_left ha0.le hv (by linarith))

/-- The comparison property for functions in the span of 1, 1/(v+u)
and X/(v+u). No global linear extension to nonintegrable functions. -/
def minor (v : K) (u X : Ω → K) (p q r : K) (i : Ω) :=
  p*(1/(v+u i)) - q*(X i/(v+u i)) - r

structure CellMean (v a b δ μ : K) (u X F : Ω → K) : Prop where
  compare : ∀ p q r : K, (∀ i, minor v u X p q r i ≤ F i) →
    p*invMean v - q*(((a-b-δ)/2)*invMean v) - r ≤ μ

/-- The last coordinate contributes slope -δ. X is the total loss
in the remaining coordinates. Its tilted first moment uses independence.
R may lie strictly above the affine chord. -/
theorem affine_mean {μ : K} {u X R : Ω → K}
    (hE : CellMean v a b δ μ u X (fun i => max t (R i/(v+u i))))
    (hv : 0 < v) (hu : ∀ i, 0 ≤ u i)
    (hR : ∀ i, a-δ*u i-X i ≤ R i) :
    (a/v+b/(v+1))/2 - (a-b-δ)/(4*v*(v+1)) ≤ μ := by
  have hv1 : 0 < v+1 := by linarith
  have eq : (a/v+b/(v+1))/2 - (a-b-δ)/(4*v*(v+1)) =
      (a+δ*v)*invMean v - 1*((a-b-δ)/2*invMean v) - δ := by
    unfold invMean
    field_simp
    ring
  rw [eq]
  apply hE.compare
  intro i
  have hp : 0 < v+u i := by linarith [hu i]
  refine le_trans ?_ (le_max_right _ _)
  unfold minor
  field_simp
  linarith [hR i]

/-- Conversion from the mean estimate to the *clipped* interpolation weight.
The second lower bound is essential when the raw weight is negative. -/
theorem line_le_mean {μ : K} (hv : 0 < v) (hD : 0 < denom v a B)
    (hbase : B/(v+1) ≤ μ)
    (hmean : (a/v+b/(v+1))/2 - c/(4*v*(v+1)) ≤ μ) :
    line v a B (weight v a b B c / denom v a B) ≤ μ := by
  have hv1 : 0 < v+1 := by linarith
  unfold line weight
  rcases le_total (denom v a B/2-c-2*v*(B-b)) 0 with h | h
  · rw [max_eq_left h, zero_div, mul_zero, add_zero]
    exact hbase
  · rw [max_eq_right h]
    have eq : (a/v-B/(v+1)) = denom v a B/(4*v*(v+1)) := by
      unfold denom
      field_simp
    rw [eq]
    apply le_trans _ hmean
    apply le_of_eq
    field_simp
    unfold denom
    ring

/-- Common rule. F is the clipped argument itself, not the kernel value. -/
theorem cell_weight {μ : K} {u X R : Ω → K}
    (hE : CellMean v a b δ μ u X (fun i => max t (R i/(v+u i))))
    (hv : 0 < v) (ha : t*v < a) (hab : b < a) (ht : 0 ≤ t)
    (hB : B = max b (t*(v+1))) (hc : 0 ≤ c) (hcost : a-b-δ ≤ c)
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hr : ∀ i, b ≤ R i) (hr' : ∀ i, R i ≤ a)
    (hR : ∀ i, a-δ*u i-X i ≤ R i) :
    0 < denom v a B ∧
    0 ≤ weight v a b B c / denom v a B ∧
    weight v a b B c / denom v a B ≤ 1 ∧
    line v a B (weight v a b B c / denom v a B) ≤ μ := by
  have hD := denom_pos hv ha hab ht hB
  have hb : b ≤ B := hB ▸ le_max_left _ _
  have hw := weight_bounds hv hD hc hb
  refine ⟨hD, hw.1, hw.2, line_le_mean hv hD ?_ ?_⟩
  · have H := hE.compare 0 0 (-(B/(v+1))) (by
      intro i
      simp only [minor, zero_mul, sub_zero, zero_sub, neg_neg]
      exact
        (clipped_range hv (hu i) (hu1 i) ha ht (hr i) (hr' i) hB).1)
    simpa using H
  · have hd : 0 ≤ 4*v*(v+1) :=
      mul_nonneg (by linarith) (by linarith)
    exact (sub_le_sub_left (div_le_div_of_nonneg_right hcost hd) _).trans
      (affine_mean hE hv hu hR)

/-- kernel.py safely drops the nonnegative last-coordinate slope. -/
theorem kernel_cost (hab : b < a) (hδ : 0 ≤ δ) : 0 ≤ a-b ∧ a-b-δ ≤ a-b := by
  constructor <;> linarith

/-- refine.py uses b = a - 2δ - 4. -/
theorem refine_cost (hb : b = a-2*δ-4) (hδ : 0 ≤ δ) :
    0 ≤ (a-b+4)/2 ∧ a-b-δ = (a-b+4)/2 := by
  constructor <;> linarith

/-- The kink n-x = 2n-5x does not affect the parity at even n. -/
theorem refine_exact (n x y : ℤ) (hn : n % 2 = 0) :
    let a := min (n-x) (2*n-5*x) - 2*y
    let b := min (n-(x+2)) (2*n-5*(x+2)) - 2*(y+2)
    2*((a-b+4)/2) = a-b+4 := by
  dsimp
  omega

open MeasureTheory

section Probability

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The two moments suffice for the comparison rule under an arbitrary
probability law. In particular no extension of the mean is postulated. -/
theorem of_moments {v a b δ : ℝ} {u X F : Ω → ℝ}
    (hi : Integrable (fun i => 1/(v+u i)) P)
    (hx : Integrable (fun i => X i/(v+u i)) P)
    (hf : Integrable F P)
    (hm : (∫ i, 1/(v+u i) ∂P) = invMean v)
    (hxm : (∫ i, X i/(v+u i) ∂P) = (a-b-δ)/2*invMean v) :
    CellMean v a b δ (∫ i, F i ∂P) u X F := by
  constructor
  intro p q r h
  have H := integral_mono (((hi.const_mul p).sub (hx.const_mul q)).sub
    (integrable_const r)) hf h
  simp only [Pi.sub_apply] at H
  have hpq : Integrable (fun i => p*(1/(v+u i)) - q*(X i/(v+u i))) P :=
    (hi.const_mul p).sub (hx.const_mul q)
  rw [integral_sub hpq (integrable_const r),
    integral_sub (hi.const_mul p) (hx.const_mul q), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, hm, hxm] at H
  exact H

/-- Coordinate in ChordKernel1, with all three arguments doubled. -/
theorem coord_mean {v a B w : ℝ} {F : Ω → ℝ} (hv : 0 < v)
    (hD : 0 < denom v a B) (hf : Integrable F P)
    (hw : line v a B w ≤ ∫ i, F i ∂P) :
    w ≤ ∫ i, (F i/2 - B/(2*(v+1))) / (a/(2*v)-B/(2*(v+1))) ∂P := by
  have hv1 : 0 < v+1 := by linarith
  have hpos : 0 < a/(2*v)-B/(2*(v+1)) := by
    unfold denom at hD
    rw [sub_pos, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [integral_div, integral_sub (hf.div_const _) (integrable_const _),
      integral_div, integral_const, probReal_univ, one_smul, le_div_iff₀ hpos]
  rw [show a/(2*v) = a/v/2 by ring, show B/(2*(v+1)) = B/(v+1)/2 by field_simp]
  unfold line at hw
  linarith

end Probability

#print axioms of_moments
#print axioms coord_mean

#print axioms cell_weight
#print axioms kernel_cost
#print axioms refine_cost
#print axioms refine_exact
#print axioms denom_pos
#print axioms weight_bounds
#print axioms clipped_range
#print axioms affine_mean
#print axioms line_le_mean
end TwinPrimes.TwinUpperBound.ChordQuadrature

