import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.MeasureTheory.Integral.Bochner.Basic, Mathlib.MeasureTheory.Measure.Lebesgue.Basic, Mathlib.MeasureTheory.Measure.Haar.Unique, Mathlib.MeasureTheory.Function.LocallyIntegrable
@provides: P, Z, clip, endpoint, cube, reflect, recip, affine_chord, reflected_P, supermodular, Z_decreasing, clip_pair_ordered, pair_old, clipped_mean, cube_mean, script_mean
@combines-with: ChordQuadrature, ChordKernel3, Volume

Old endpoint in checks/refine.py. A is the constant part of the old level,
including the constant 6*n/5 and any eligible omitted-first controls.
The last coordinate r is 1/V, uniform in [1/(v+1),1/v].
-/
namespace Corners
open MeasureTheory

def P (n A U C : ℝ) : ℝ := max (max A (n+U)) (2*n-3*(U+C))

def Z (n A U C S : ℝ) : ℝ := P n A U C - 2*(U+C+S)

def clip (z r : ℝ) : ℝ := max 4 (z*r-2)

variable {n A U C S u c s U' C' S' v : ℝ}

private theorem expand_pair (a b c d : ℝ) :
    max a b + max c d = max (max (a+c) (a+d)) (max (b+c) (b+d)) := by
  rw [max_add, add_max, add_max]

/-- The affine branches interpolate exactly and the maximum lies below
their common chord. This also applies with either coordinate fixed. -/
theorem affine_chord {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    P n A ((1-t)*U+t*U') ((1-t)*C+t*C') ≤
      (1-t)*P n A U C+t*P n A U' C' := by
  have mix {a b : ℝ} (ha : a ≤ P n A U C) (hb : b ≤ P n A U' C') :
      (1-t)*a+t*b ≤ (1-t)*P n A U C+t*P n A U' C' :=
    add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hb ht)
  refine max_le (max_le ?_ ?_) ?_
  · have h := mix (le_trans (le_max_left A (n+U)) (le_max_left _ _))
        (le_trans (le_max_left A (n+U')) (le_max_left _ _))
    linarith only [h]
  · have h := mix (le_trans (le_max_right A (n+U)) (le_max_left _ _))
        (le_trans (le_max_right A (n+U')) (le_max_left _ _))
    linarith only [h]
  · have h := mix (le_max_right _ (2*n-3*(U+C))) (le_max_right _ (2*n-3*(U'+C')))
    linarith only [h]

/-- Every pair with complementary coordinates, even off the corners.
Either both branches are of the same type, or the increasing branch goes
to the upper corner and the decreasing branch to the lower. -/
theorem reflected_P {a b : ℝ} (hu : U ≤ a) (hu' : U' ≤ a)
    (hu₀ : u ≤ U) (hu₁ : u ≤ U') (hc : c ≤ C) (hc' : c ≤ C')
    (hsum : U+U' = u+a) (hcsum : C+C' = c+b) :
    P n A U C + P n A U' C' ≤ P n A u c + P n A a b := by
  have low := le_max_left (max A (n+u)) (2*n-3*(u+c))
  have high := le_max_left (max A (n+a)) (2*n-3*(a+b))
  have dlow := le_max_right (max A (n+u)) (2*n-3*(u+c))
  have dhigh := le_max_right (max A (n+a)) (2*n-3*(a+b))
  have inc {x : ℝ} (hx : x ≤ a) : max A (n+x) ≤ P n A a b :=
    le_trans (max_le_max le_rfl (add_le_add_right hx n)) high
  have dec {x y : ℝ} (hx : u ≤ x) (hy : c ≤ y) : 2*n-3*(x+y) ≤ P n A u c :=
    le_trans (by linarith only [hx, hy]) dlow
  unfold P
  rw [expand_pair]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [expand_pair]
    have l := le_trans (le_max_left _ _) low
    have h := le_trans (le_max_left _ _) high
    have l' := le_trans (le_max_right _ _) low
    have h' := le_trans (le_max_right _ _) high
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      linarith only [l, h, l', h', hu, hu', hsum]
  · exact (add_le_add (inc hu) (dec hu₁ hc')).trans_eq (add_comm _ _)
  · exact add_le_add (dec hu₀ hc) (inc hu')
  · linarith only [dlow, dhigh, hsum, hcsum]

theorem supermodular (hu : u ≤ U) (hc : c ≤ C) :
    P n A u C + P n A U c ≤ P n A u c + P n A U C :=
  reflected_P hu le_rfl le_rfl hu hc le_rfl rfl (add_comm _ _)

theorem Z_decreasing (hu : u ≤ U) (hc : c ≤ C) (hs : s ≤ S) :
    Z n A U C S ≤ Z n A u c s := by
  have hl := le_max_left (max A (n+u)) (2*n-3*(u+c))
  have hd := le_max_right (max A (n+u)) (2*n-3*(u+c))
  have ha := (le_max_left A (n+u)).trans hl
  have hb := (le_max_right A (n+u)).trans hl
  unfold Z P
  rw [sub_le_iff_le_add]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith only [hu, hc, hs, ha, hb, hd]

/-- Rearrangement at the complementary reciprocal coordinates. The two
integers used in the code clip the endpoints separately. -/
theorem clip_pair_ordered {x y a b r t R T : ℝ} (h : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hs : x+y ≤ a+b) (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ R)
    (hsum : r+t = R+T) :
    clip x r + clip y t ≤ clip a R + clip b T := by
  have hrt : 0 ≤ r := ht.trans htr
  have hT : T ≤ t := by linarith only [hsum, hr]
  have ha : 4 ≤ clip a R := le_max_left _ _
  have ha' : a*R-2 ≤ clip a R := le_max_right _ _
  have hb : 4 ≤ clip b T := le_max_left _ _
  have hb' : b*T-2 ≤ clip b T := le_max_right _ _
  have single {z q : ℝ} (hz : z ≤ a) (hq : 0 ≤ q) (hq' : q ≤ R) :
      z*q-2 ≤ clip a R := by
    rcases le_total a 0 with h | h
    · linarith only [ha, mul_nonpos_of_nonpos_of_nonneg (hz.trans h) hq]
    · linarith only [ha', mul_le_mul hz hq' hq h]
  unfold clip
  rw [max_add, add_max, add_max]
  refine max_le (max_le (add_le_add ha hb) ?_) (max_le (add_le_add (single hx hrt hr) hb) ?_)
  · exact (add_le_add hb (single hy ht (htr.trans hr))).trans_eq (add_comm _ _)
  · have h₁ := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr htr)
    have h₂ := mul_le_mul_of_nonneg_right hs ht
    have h₃ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hT)
    unfold clip at ha' hb'
    linarith only [h₁, h₂, h₃, congrArg (a * ·) hsum, ha', hb']

theorem pair_old {r t : ℝ} (hu : u ≤ U) (hu' : u ≤ U') (hc : c ≤ C) (hc' : c ≤ C')
    (hs : s ≤ S) (hs' : s ≤ S')
    (hu₂ : U+U' = u+(u+1)) (hc₂ : C+C' = c+(c+1))
    (hs₂ : S+S' = s+(s+1)) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hr' : r ≤ 1/v) (ht' : t ≤ 1/v) (hr₂ : r+t = 1/v+1/(v+1)) :
    clip (Z n A U C S) r + clip (Z n A U' C' S') t ≤
      clip (Z n A u c s) (1/v) + clip (Z n A (u+1) (c+1) (s+1)) (1/(v+1)) := by
  have hx := Z_decreasing (n := n) (A := A) hu hc hs
  have hy := Z_decreasing (n := n) (A := A) hu' hc' hs'
  have hz : Z n A (u+1) (c+1) (s+1) ≤ Z n A u c s :=
    Z_decreasing (by linarith) (by linarith) (by linarith)
  have hsum : Z n A U C S + Z n A U' C' S' ≤
      Z n A u c s + Z n A (u+1) (c+1) (s+1) := by
    have H := reflected_P (n := n) (A := A) (by linarith : U ≤ u+1)
      (by linarith : U' ≤ u+1) hu hu' hc hc' hu₂ hc₂
    unfold Z
    linarith only [H, hu₂, hc₂, hs₂]
  rcases le_total t r with h | h
  · exact clip_pair_ordered hz hx hy hsum ht h hr' hr₂
  · rw [add_comm]
    exact clip_pair_ordered hz hy hx (by rwa [add_comm]) hr h ht' (by rwa [add_comm])

/-- The unclipped numerator subtracts 2V. -/
def endpoint (n A u c s v : ℝ) : ℝ :=
  max (4*v) (P n A u c - 2*(u+v+c+s))

theorem endpoint_eq (hv : 0 < v) :
    clip (Z n A u c s) (1/v) = endpoint n A u c s v / v := by
  unfold endpoint clip Z
  rw [← max_div_div_right hv.le, mul_div_cancel_right₀ _ hv.ne']
  congr 1
  field_simp
  ring


section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {τ : Ω → Ω} {X Y W R : Ω → ℝ}

/-- The proof needs only central symmetry of (U,C,S,1/V), not independence.
The reflection is a measure-preserving self-map, including for atomic laws. -/
theorem clipped_mean (hv : 0 < v) (hτ : MeasurePreserving τ μ μ)
    (hbox : ∀ᵐ i ∂μ, u ≤ X i ∧ c ≤ Y i ∧ s ≤ W i ∧ 0 ≤ R i ∧ R i ≤ 1/v)
    (hsym : ∀ᵐ i ∂μ, X i + X (τ i) = u+(u+1) ∧ Y i + Y (τ i) = c+(c+1) ∧
      W i + W (τ i) = s+(s+1) ∧ R i + R (τ i) = 1/v+1/(v+1))
    (hf : Integrable (fun i => clip (Z n A (X i) (Y i) (W i)) (R i)) μ) :
    (∫ i, clip (Z n A (X i) (Y i) (W i)) (R i) ∂μ) ≤
      (endpoint n A u c s v / v + endpoint n A (u+1) (c+1) (s+1) (v+1) / (v+1))/2 := by
  let F := fun i => clip (Z n A (X i) (Y i) (W i)) (R i)
  let D := clip (Z n A u c s) (1/v) + clip (Z n A (u+1) (c+1) (s+1)) (1/(v+1))
  have hF : Integrable F μ := hf
  have hFt : Integrable (F ∘ τ) μ := (hτ.integrable_comp hF.aestronglyMeasurable).mpr hF
  have eq : (∫ i, (F ∘ τ) i ∂μ) = ∫ i, F i ∂μ := by
    have H := integral_map hτ.measurable.aemeasurable
      (show AEStronglyMeasurable F (Measure.map τ μ) by rw [hτ.map_eq]; exact hF.aestronglyMeasurable)
    rw [hτ.map_eq] at H
    exact H.symm
  have h : (∫ i, F i + (F ∘ τ) i ∂μ) ≤ ∫ _ : Ω, D ∂μ := by
    apply integral_mono_ae (hF.add hFt) (integrable_const D)
    have hmap : ∀ᵐ i ∂Measure.map τ μ, u ≤ X i ∧ c ≤ Y i ∧ s ≤ W i ∧ 0 ≤ R i ∧ R i ≤ 1/v := by
      rw [hτ.map_eq]
      exact hbox
    filter_upwards [hbox, ae_of_ae_map hτ.aemeasurable hmap, hsym] with i hi hi' hσ
    rcases hi with ⟨hu, hc, hs, hr, hr'⟩
    rcases hi' with ⟨hu₁, hc₁, hs₁, ht, ht'⟩
    rcases hσ with ⟨hu₂, hc₂, hs₂, hr₂⟩
    exact pair_old hu hu₁ hc hc₁ hs hs₁ hu₂ hc₂ hs₂ hr ht hr' ht' hr₂
  rw [integral_add hF hFt, eq, integral_const, probReal_univ, one_smul] at h
  unfold D at h
  rw [endpoint_eq hv, endpoint_eq (by linarith : 0 < v+1)] at h
  change (∫ i, F i ∂μ) ≤ _
  linarith only [h]
end

/-- Conversion to old/den in checks/refine.py, evaluating C at half of
the mean upper argument of g. -/
theorem old_over_den {d f m : ℝ} (hv : 0 < v) (h : m ≤ (d/v+f/(v+1))/2) :
    m/2 ≤ ((v+1)*d+v*f)/(4*v*(v+1)) := by
  apply le_trans (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
  have hv1 : 0 < v+1 := by linarith
  apply le_of_eq
  field_simp
  ring

#print axioms affine_chord
#print axioms reflected_P
#print axioms supermodular
#print axioms Z_decreasing
#print axioms clip_pair_ordered
#print axioms pair_old
#print axioms endpoint_eq
#print axioms clipped_mean
#print axioms old_over_den


abbrev Point := Fin 4 → ℝ
def cube : Set Point := Set.Icc 0 1
def reflect (x : Point) : Point := 1 - x

theorem reflect_cube : MeasurePreserving reflect (volume.restrict cube) (volume.restrict cube) := by
  have hp : MeasurePreserving reflect volume volume := volume.measurePreserving_sub_left (1 : Point)
  have hpre : reflect ⁻¹' cube = cube := by
    ext x
    change 0 ≤ (1 : Point) - x ∧ (1 : Point) - x ≤ 1 ↔ 0 ≤ x ∧ x ≤ 1
    rw [sub_nonneg, sub_le_self_iff]
    exact and_comm
  refine ⟨hp.measurable, ?_⟩
  have h := Measure.restrict_map (μ := volume) hp.measurable (show MeasurableSet cube from measurableSet_Icc)
  rw [hpre, hp.map_eq] at h
  exact h.symm

noncomputable def recip (v z : ℝ) : ℝ := (1-z)*(1/v) + z*(1/(v+1))

/-- The box in reciprocal coordinates has unit mass in these parameters.
The last parameter runs from 1/v to 1/(v+1) by affine interpolation. -/
theorem cube_mean (hv : 0 < v) :
    (∫ x in cube, clip (Z n A (u+x 0) (c+x 1) (s+x 2)) (recip v (x 3))) ≤
      (endpoint n A u c s v / v + endpoint n A (u+1) (c+1) (s+1) (v+1) / (v+1))/2 := by
  let _ : IsProbabilityMeasure (volume.restrict cube) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        simp [cube, Real.volume_Icc_pi]⟩
  apply clipped_mean (u := u) (c := c) (s := s) (X := fun x : Point => u+x 0) (Y := fun x : Point => c+x 1)
    (W := fun x : Point => s+x 2) (R := fun x : Point => recip v (x 3)) hv reflect_cube
  · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet cube from measurableSet_Icc)]
      with x hx
    have low (i : Fin 4) : 0 ≤ x i := hx.1 i
    have high : x 3 ≤ 1 := hx.2 3
    refine ⟨le_add_of_nonneg_right (low 0), le_add_of_nonneg_right (low 1),
      le_add_of_nonneg_right (low 2), ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr high) (one_div_pos.mpr hv).le)
        (mul_nonneg (low 3) (one_div_pos.mpr (by linarith : 0 < v+1)).le)
    · have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hv
          (by linarith : v ≤ v+1)) (low 3)
      unfold recip
      linarith only [h]
  · apply Filter.Eventually.of_forall
    intro x
    simp only [reflect, Pi.sub_apply, Pi.one_apply, recip]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · have hc : Continuous (fun x : Point =>
        clip (Z n A (u+x 0) (c+x 1) (s+x 2)) (recip v (x 3))) := by
      unfold clip Z P recip
      fun_prop
    exact hc.continuousOn.integrableOn_compact (show IsCompact cube from isCompact_Icc)

#print axioms reflect_cube
#print axioms cube_mean

/-- The order of the maxima matches the two branches of refine.py.
Below n/5 the frozen control A already includes h and the extra controls.
Above the cut A can simply be 6*n/5. -/
theorem script_mean (hv : 0 < v) (hA : 6*n/5 ≤ A) :
    let p := max A (n+u)
    let h := max (6*n/5) (n+u+1)
    let w := 2*(u+v+c+s)
    let d := max (4*v) (max p (2*n-3*(u+c))-w)
    let f := max (4*(v+1)) (max (max h p) (2*n-3*(u+c+2))-w-8)
    (∫ x in cube, clip (Z n A (u+x 0) (c+x 1) (s+x 2)) (recip v (x 3))) / 2 ≤
      ((v+1)*d+v*f)/(4*v*(v+1)) := by
  dsimp only
  apply old_over_den hv
  have he : max A (n+(u+1)) = max (max (6*n/5) (n+u+1)) (max A (n+u)) := by
    refine le_antisymm (max_le ?_ ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [← add_assoc]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · exact hA.trans (le_max_left _ _)
    · rw [← add_assoc]
      exact le_max_right _ _
    · exact le_max_left _ _
    · exact le_trans (by linarith : n+u ≤ n+(u+1)) (le_max_right _ _)
  have hc := cube_mean (n := n) (A := A) (u := u) (c := c) (s := s) hv
  unfold endpoint P at hc
  rw [he, show u+1+(c+1) = u+c+2 by ring,
      show 2*(u+1+(v+1)+(c+1)+(s+1)) = 2*(u+v+c+s)+8 by ring,
      ← sub_sub] at hc
  exact hc

#print axioms script_mean


end Corners
