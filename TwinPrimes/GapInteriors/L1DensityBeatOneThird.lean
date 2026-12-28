import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Unconditional Upper Density Bound `170 / 261` for Measurable `K₄`-Free Sets in `(0, ∞)`

Formal Lean 4 verification (`0 sorry`, `0 native_decide`, standard axioms only) of:
1. `k4free_limsup_density_le`: every Lebesgue-measurable `K₄`-free subset `S ⊆ (0, ∞)` satisfies
   `limsup_{T → ∞} (volume (S ∩ (0, T])).toReal / T ≤ 170 / 261`.
2. `l1_liminf_density_ge_91_261`: under Merikoski's (2020) theorem that `(0, ∞) \ L₁` is `K₄`-free,
   `liminf_{T → ∞} (volume (L₁ ∩ (0, T])).toReal / T ≥ 91 / 261 > 1 / 3`.

@domain GapInteriors
@role theorem
@status verified
@requires Mathlib.MeasureTheory.Group.Integral, Mathlib.MeasureTheory.Integral.Bochner.Set, Mathlib.MeasureTheory.Integral.Prod, Mathlib.MeasureTheory.Measure.Lebesgue.Basic, Mathlib.Tactic
@provides IsK4Free, k4free_limsup_density_le, l1_liminf_density_ge_91_261
-/

namespace TwinPrimes.GapInteriors.L1DensityBeatOneThird

open MeasureTheory Set Filter
open scoped Topology

/-! ## Definitions and Basic Indicator Lemmas -/

/-- A subset `S ⊆ ℝ` is `K₄`-free if no four reals `0 < β₁ < β₂ < β₃ < β₄` have all six
pairwise differences `βⱼ - βᵢ` in `S`. -/
def IsK4Free (S : Set ℝ) : Prop :=
  ∀ β₁ β₂ β₃ β₄ : ℝ, 0 < β₁ → β₁ < β₂ → β₂ < β₃ → β₃ < β₄ →
    ¬ (β₂ - β₁ ∈ S ∧ β₃ - β₂ ∈ S ∧ β₄ - β₃ ∈ S ∧
       β₃ - β₁ ∈ S ∧ β₄ - β₂ ∈ S ∧ β₄ - β₁ ∈ S)

/-- Indicator function `f_S = 1_S : ℝ → ℝ`. -/
noncomputable def ind (S : Set ℝ) : ℝ → ℝ :=
  S.indicator (1 : ℝ → ℝ)

/-- Defect function `Δ_a(x) = 2 - f(x) - f(x + a) - f(x + 2a)`. -/
noncomputable def defect (S : Set ℝ) (a x : ℝ) : ℝ :=
  2 - ind S x - ind S (x + a) - ind S (x + 2 * a)

private lemma ind_nonneg (S : Set ℝ) (x : ℝ) : 0 ≤ ind S x := by
  by_cases hx : x ∈ S <;> simp [ind, hx]

private lemma ind_le_one (S : Set ℝ) (x : ℝ) : ind S x ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [ind, hx]

private lemma measurable_ind {S : Set ℝ} (hSm : MeasurableSet S) : Measurable (ind S) :=
  measurable_const.indicator hSm

private lemma integrableOn_ind_Ioc {S : Set ℝ} (hSm : MeasurableSet S) (u v : ℝ) :
    IntegrableOn (ind S) (Ioc u v) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    (measurable_ind hSm).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (ind_nonneg S x)]
  exact ind_le_one S x

private lemma integrableOn_ind_shift_Ioc {S : Set ℝ} (hSm : MeasurableSet S) (u v c : ℝ) :
    IntegrableOn (fun x => ind S (x + c)) (Ioc u v) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    ((measurable_ind hSm).comp (measurable_id.add_const c)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (ind_nonneg S (x + c))]
  exact ind_le_one S (x + c)

private lemma setIntegral_Ioc_add_right (g : ℝ → ℝ) (u v c : ℝ) :
    ∫ x in Ioc u v, g (x + c) = ∫ x in Ioc (u + c) (v + c), g x := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  have h : (Ioc u v).indicator (fun x => g (x + c)) =
      fun x => (Ioc (u + c) (v + c)).indicator g (x + c) := by
    ext x
    by_cases hx : x ∈ Ioc u v
    · have hx' : x + c ∈ Ioc (u + c) (v + c) := by
        simp only [mem_Ioc] at hx ⊢
        constructor <;> linarith
      simp [hx, hx']
    · have hx' : x + c ∉ Ioc (u + c) (v + c) := by
        simp only [mem_Ioc] at hx ⊢
        intro h'
        apply hx
        constructor <;> linarith
      simp [hx, hx']
  rw [h]
  exact MeasureTheory.integral_add_right_eq_self (fun x => (Ioc (u + c) (v + c)).indicator g x) c

private lemma setIntegral_Ioc_split {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hg : IntegrableOn g (Ioc a c) volume) :
    ∫ x in Ioc a c, g x = (∫ x in Ioc a b, g x) + (∫ x in Ioc b c, g x) := by
  have hunion : Ioc a c = Ioc a b ∪ Ioc b c := (Ioc_union_Ioc_eq_Ioc hab hbc).symm
  rw [hunion]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg.mono_set (Ioc_subset_Ioc_right hbc)) (hg.mono_set (Ioc_subset_Ioc_left hab))

private lemma integral_ind_Ioc_eq_volume {S : Set ℝ} (hSm : MeasurableSet S) (u v : ℝ) :
    ∫ x in Ioc u v, ind S x = (volume (S ∩ Ioc u v)).toReal := by
  unfold ind
  rw [setIntegral_indicator hSm, inter_comm]
  simp [Measure.real]

private lemma integral_ind_Ioc_le {S : Set ℝ} (hSm : MeasurableSet S) {u v : ℝ} (huv : u ≤ v) :
    ∫ x in Ioc u v, ind S x ≤ v - u := by
  have h1 : ∫ x in Ioc u v, ind S x ≤ ∫ _ in Ioc u v, (1 : ℝ) :=
    setIntegral_mono_on (integrableOn_ind_Ioc hSm u v)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun x _ => ind_le_one S x)
  have h2 : ∫ _ in Ioc u v, (1 : ℝ) = v - u := by
    simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  linarith

/-! ## Step 2: Pointwise `K₄`-Free Defect Inequality -/

/-- For every `a ∈ S` and every `x ∈ ℝ`, `Δ_a(x) = 2 - f(x) - f(x + a) - f(x + 2a) ≥ 0`. -/
lemma defect_nonneg {S : Set ℝ} (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S)
    {a : ℝ} (ha : a ∈ S) (x : ℝ) : 0 ≤ defect S a x := by
  have ha_pos : 0 < a := hSpos ha
  unfold defect
  by_cases hx : 0 < x
  · have hnot : ¬ (x ∈ S ∧ x + a ∈ S ∧ x + 2 * a ∈ S) := by
      rintro ⟨hxS, hxaS, hx2aS⟩
      have h4 := hK4 1 (1 + a) (1 + a + x) (1 + 2 * a + x)
        (by linarith) (by linarith) (by linarith) (by linarith)
      apply h4
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · convert ha using 1; ring
      · convert hxS using 1; ring
      · convert ha using 1; ring
      · convert hxaS using 1; ring
      · convert hxaS using 1; ring
      · convert hx2aS using 1; ring
    by_cases h1 : x ∈ S <;> by_cases h2 : x + a ∈ S <;> by_cases h3 : x + 2 * a ∈ S
    · exact absurd ⟨h1, h2, h3⟩ hnot
    all_goals (simp [ind, h1, h2, h3]; try norm_num)
  · have hxS : x ∉ S := fun h => hx (hSpos h)
    have h1 : ind S x = 0 := by simp [ind, hxS]
    have h2 : ind S (x + a) ≤ 1 := ind_le_one S (x + a)
    have h3 : ind S (x + 2 * a) ≤ 1 := ind_le_one S (x + 2 * a)
    linarith

/-! ## Step 3: Universal Local Density Bound on Any Interval -/

/-- For any `a₀ ∈ S`, any `u ∈ ℝ`, and any `L ≥ 0`,
`∫ x in Ioc u (u + L), f(x) ≤ (2 / 3) * L + 2 * a₀`. -/
lemma integral_ind_Ioc_le_two_thirds {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    (u : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ x in Ioc u (u + L), ind S x ≤ (2 / 3 : ℝ) * L + 2 * a₀ := by
  have ha₀_pos : 0 < a₀ := hSpos ha₀
  by_cases hL2 : L ≤ 2 * a₀
  · have hle : ∫ x in Ioc u (u + L), ind S x ≤ (u + L) - u :=
      integral_ind_Ioc_le hSm (by linarith)
    linarith
  · push Not at hL2
    have hi0 : IntegrableOn (ind S) (Ioc u (u + L)) volume :=
      integrableOn_ind_Ioc hSm u (u + L)
    have hi1 : IntegrableOn (fun x => ind S (x + a₀)) (Ioc u (u + L)) volume :=
      integrableOn_ind_shift_Ioc hSm u (u + L) a₀
    have hi2 : IntegrableOn (fun x => ind S (x + 2 * a₀)) (Ioc u (u + L)) volume :=
      integrableOn_ind_shift_Ioc hSm u (u + L) (2 * a₀)
    have hsum : ∫ x in Ioc u (u + L), (ind S x + ind S (x + a₀) + ind S (x + 2 * a₀)) ≤
        ∫ _ in Ioc u (u + L), (2 : ℝ) := by
      refine setIntegral_mono_on ((hi0.add hi1).add hi2)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc (fun x _ => ?_)
      have hd := defect_nonneg hSpos hK4 ha₀ x
      unfold defect at hd
      linarith
    have hrhs : ∫ _ in Ioc u (u + L), (2 : ℝ) = 2 * L := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          show u + L - u = L by ring, ENNReal.toReal_ofReal hL]
      simp only [smul_eq_mul]
      ring
    have hlhs : ∫ x in Ioc u (u + L), (ind S x + ind S (x + a₀) + ind S (x + 2 * a₀)) =
        (∫ x in Ioc u (u + L), ind S x) +
        (∫ x in Ioc (u + a₀) (u + L + a₀), ind S x) +
        (∫ x in Ioc (u + 2 * a₀) (u + L + 2 * a₀), ind S x) := by
      have h12 : Integrable (fun x => ind S x + ind S (x + a₀)) (volume.restrict (Ioc u (u + L))) :=
        Integrable.add hi0 hi1
      rw [integral_add h12 hi2, integral_add hi0 hi1,
          setIntegral_Ioc_add_right (ind S) u (u + L) a₀,
          setIntegral_Ioc_add_right (ind S) u (u + L) (2 * a₀)]
    have hm1 : ∫ x in Ioc (u + 2 * a₀) (u + L), ind S x ≤ ∫ x in Ioc u (u + L), ind S x :=
      setIntegral_mono_set (integrableOn_ind_Ioc hSm u (u + L))
        (Eventually.of_forall (ind_nonneg S))
        (Eventually.of_forall (Ioc_subset_Ioc (by linarith) le_rfl))
    have hm2 : ∫ x in Ioc (u + 2 * a₀) (u + L), ind S x ≤
        ∫ x in Ioc (u + a₀) (u + L + a₀), ind S x :=
      setIntegral_mono_set (integrableOn_ind_Ioc hSm (u + a₀) (u + L + a₀))
        (Eventually.of_forall (ind_nonneg S))
        (Eventually.of_forall (Ioc_subset_Ioc (by linarith) (by linarith)))
    have hm3 : ∫ x in Ioc (u + 2 * a₀) (u + L), ind S x ≤
        ∫ x in Ioc (u + 2 * a₀) (u + L + 2 * a₀), ind S x :=
      setIntegral_mono_set (integrableOn_ind_Ioc hSm (u + 2 * a₀) (u + L + 2 * a₀))
        (Eventually.of_forall (ind_nonneg S))
        (Eventually.of_forall (Ioc_subset_Ioc le_rfl (by linarith)))
    have hsplit : ∫ x in Ioc u (u + L), ind S x =
        (∫ x in Ioc u (u + 2 * a₀), ind S x) + (∫ x in Ioc (u + 2 * a₀) (u + L), ind S x) :=
      setIntegral_Ioc_split (by linarith) (by linarith) (integrableOn_ind_Ioc hSm u (u + L))
    have hhead : ∫ x in Ioc u (u + 2 * a₀), ind S x ≤ (u + 2 * a₀) - u :=
      integral_ind_Ioc_le hSm (by linarith)
    linarith

/-- Convenient endpoint form of Step 3: for `u ≤ v`, `∫ x in Ioc u v, f(x) ≤ (2/3)(v - u) + 2 a₀`. -/
private lemma integral_ind_Ioc_le_two_thirds_uv {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    {u v : ℝ} (huv : u ≤ v) :
    ∫ x in Ioc u v, ind S x ≤ (2 / 3 : ℝ) * (v - u) + 2 * a₀ := by
  have h := integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ u (L := v - u) (sub_nonneg.mpr huv)
  rwa [add_sub_cancel] at h

/-! ## Step 4: Initial Mass in `(0, η * T]` -/

/-- Lower bound on the measure of `S ∩ (0, η * T]` when `∫_0^T f ≥ (2/3 - ε') * T`. -/
lemma initial_mass_ge {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    {T η ε' : ℝ} (hT : 0 < T) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdens : (2 / 3 - ε') * T ≤ ∫ x in Ioc 0 T, ind S x) :
    (2 / 3 * η - ε') * T - 2 * a₀ ≤ (volume (S ∩ Ioc 0 (η * T))).toReal := by
  have hsplit : ∫ x in Ioc 0 T, ind S x =
      (∫ x in Ioc 0 (η * T), ind S x) + (∫ x in Ioc (η * T) T, ind S x) :=
    setIntegral_Ioc_split (by nlinarith) (by nlinarith) (integrableOn_ind_Ioc hSm 0 T)
  have htail := integral_ind_Ioc_le_two_thirds_uv hSm hSpos hK4 ha₀ (u := η * T) (v := T) (by nlinarith)
  rw [← integral_ind_Ioc_eq_volume hSm 0 (η * T)]
  linarith

/-! ## Step 5: Quantitative Steinhaus on `A = S ∩ (0, M]` -/

/-- If `0 < h < 3 * (2 * λ(S ∩ (0, M]) - M)`, then `h = 3 * (a₂ - a₁)` for some
`a₁, a₂ ∈ S ∩ (0, M]`. -/
lemma steinhaus_triple_diff {S : Set ℝ} (hSm : MeasurableSet S)
    {M : ℝ} (hM : 0 < M) {h : ℝ} (hh0 : 0 < h)
    (hh_lt : h < 3 * (2 * (volume (S ∩ Ioc 0 M)).toReal - M)) :
    ∃ a₁ ∈ S ∩ Ioc 0 M, ∃ a₂ ∈ S ∩ Ioc 0 M, h = 3 * (a₂ - a₁) := by
  set A : Set ℝ := S ∩ Ioc 0 M
  set y : ℝ := h / 3
  have hy0 : 0 < y := by positivity
  have hy_lt : M + y < 2 * (volume A).toReal := by
    change M + h / 3 < 2 * (volume (S ∩ Ioc 0 M)).toReal
    linarith
  have hAm : MeasurableSet A := hSm.inter measurableSet_Ioc
  have hAfin : volume A ≠ ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
  set Ay : Set ℝ := (fun x => x - y) ⁻¹' A
  have hAym : MeasurableSet Ay := hAm.preimage (measurable_id.sub_const y)
  have hAy_vol : volume Ay = volume A := by
    change volume ((fun x => x + (-y)) ⁻¹' A) = volume A
    exact measure_preimage_add_right volume (-y) A
  have hsub : A ∪ Ay ⊆ Ioc 0 (M + y) := by
    rintro x (hx | hx)
    · exact ⟨hx.2.1, le_trans hx.2.2 (by linarith)⟩
    · simp only [Ay, mem_preimage, A, mem_inter_iff, mem_Ioc] at hx
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hnot_disj : ¬ Disjoint A Ay := by
    intro hdisj
    have hvol_le : volume (A ∪ Ay) ≤ volume (Ioc 0 (M + y)) := measure_mono hsub
    rw [measure_union hdisj hAym, hAy_vol] at hvol_le
    have hreal : (volume A + volume A).toReal ≤ (volume (Ioc 0 (M + y))).toReal :=
      ENNReal.toReal_mono measure_Ioc_lt_top.ne hvol_le
    rw [ENNReal.toReal_add hAfin hAfin, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ M + y - 0)] at hreal
    linarith
  rw [Set.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨a₂, ha₂A, ha₂Ay⟩
  refine ⟨a₂ - y, ha₂Ay, a₂, ha₂A, ?_⟩
  simp only [y]
  ring

/-! ## Step 6: `L¹` Quasi-Periodicity for Every `a ∈ S ∩ (0, η * T]` -/

/-- Exact integral of the defect `Δ_a` on `(0, T - 2a]` and its upper bound `3 ε' T + 8 a₀`. -/
private lemma integral_defect_le {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    {T η ε' a : ℝ} (hT : 0 < T) (hη6 : η < 1 / 6)
    (hdens : (2 / 3 - ε') * T ≤ ∫ x in Ioc 0 T, ind S x)
    (ha : a ∈ S ∩ Ioc 0 (η * T)) :
    ∫ x in Ioc 0 (T - 2 * a), defect S a x ≤ 3 * ε' * T + 8 * a₀ := by
  have ha0 : 0 < a := ha.2.1
  have ha_le : a ≤ η * T := ha.2.2
  have h2a_le : 2 * a ≤ T := by nlinarith
  have h1 : ∫ x in Ioc 0 (T - 2 * a), defect S a x =
      (∫ _ in Ioc 0 (T - 2 * a), (2 : ℝ)) -
      (∫ x in Ioc 0 (T - 2 * a), ind S x) -
      (∫ x in Ioc a (T - a), ind S x) -
      (∫ x in Ioc (2 * a) T, ind S x) := by
    unfold defect
    have hi0 : Integrable (fun _ : ℝ => (2 : ℝ)) (volume.restrict (Ioc 0 (T - 2 * a))) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hi1 : Integrable (ind S) (volume.restrict (Ioc 0 (T - 2 * a))) :=
      integrableOn_ind_Ioc hSm 0 (T - 2 * a)
    have hi2 : Integrable (fun x => ind S (x + a)) (volume.restrict (Ioc 0 (T - 2 * a))) :=
      integrableOn_ind_shift_Ioc hSm 0 (T - 2 * a) a
    have hi3 : Integrable (fun x => ind S (x + 2 * a)) (volume.restrict (Ioc 0 (T - 2 * a))) :=
      integrableOn_ind_shift_Ioc hSm 0 (T - 2 * a) (2 * a)
    have hs01 : Integrable (fun x => 2 - ind S x) (volume.restrict (Ioc 0 (T - 2 * a))) :=
      Integrable.sub hi0 hi1
    have hs012 : Integrable (fun x => 2 - ind S x - ind S (x + a))
        (volume.restrict (Ioc 0 (T - 2 * a))) := Integrable.sub hs01 hi2
    rw [integral_sub hs012 hi3, integral_sub hs01 hi2, integral_sub hi0 hi1,
        setIntegral_Ioc_add_right (ind S) 0 (T - 2 * a) a,
        setIntegral_Ioc_add_right (ind S) 0 (T - 2 * a) (2 * a)]
    have he1 : 0 + a = a := by ring
    have he2 : T - 2 * a + a = T - a := by ring
    have he3 : 0 + 2 * a = 2 * a := by ring
    have he4 : T - 2 * a + 2 * a = T := by ring
    rw [he1, he2, he3, he4]
  have hconst : ∫ _ in Ioc 0 (T - 2 * a), (2 : ℝ) = 2 * T - 4 * a := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        show T - 2 * a - 0 = T - 2 * a by ring,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ T - 2 * a)]
    simp only [smul_eq_mul]
    ring
  have hs1 : ∫ x in Ioc 0 T, ind S x =
      (∫ x in Ioc 0 (T - 2 * a), ind S x) + (∫ x in Ioc (T - 2 * a) T, ind S x) :=
    setIntegral_Ioc_split (by linarith) (by linarith) (integrableOn_ind_Ioc hSm 0 T)
  have hs2a : ∫ x in Ioc 0 T, ind S x =
      (∫ x in Ioc 0 a, ind S x) + (∫ x in Ioc a T, ind S x) :=
    setIntegral_Ioc_split (by linarith) (by linarith) (integrableOn_ind_Ioc hSm 0 T)
  have hs2b : ∫ x in Ioc a T, ind S x =
      (∫ x in Ioc a (T - a), ind S x) + (∫ x in Ioc (T - a) T, ind S x) :=
    setIntegral_Ioc_split (by linarith) (by linarith) (integrableOn_ind_Ioc hSm a T)
  have hs3 : ∫ x in Ioc 0 T, ind S x =
      (∫ x in Ioc 0 (2 * a), ind S x) + (∫ x in Ioc (2 * a) T, ind S x) :=
    setIntegral_Ioc_split (by linarith) (by linarith) (integrableOn_ind_Ioc hSm 0 T)
  have hb1 := integral_ind_Ioc_le_two_thirds_uv hSm hSpos hK4 ha₀ (u := 0) (v := a) (by linarith)
  have hb2 := integral_ind_Ioc_le_two_thirds_uv hSm hSpos hK4 ha₀ (u := 0) (v := 2 * a) (by linarith)
  have hb3 := integral_ind_Ioc_le_two_thirds_uv hSm hSpos hK4 ha₀ (u := T - a) (v := T) (by linarith)
  have hb4 := integral_ind_Ioc_le_two_thirds_uv hSm hSpos hK4 ha₀ (u := T - 2 * a) (v := T) (by linarith)
  linarith

/-- `L¹` quasi-periodicity for `3a` with `a ∈ S ∩ (0, η * T]`. -/
lemma l1_quasi_periodicity {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    {T η ε' a : ℝ} (hT : 0 < T) (hη6 : η < 1 / 6)
    (hdens : (2 / 3 - ε') * T ≤ ∫ x in Ioc 0 T, ind S x)
    (ha : a ∈ S ∩ Ioc 0 (η * T)) :
    ∫ x in Ioc 0 ((1 - 3 * η) * T), |ind S (x + 3 * a) - ind S x| ≤ 6 * ε' * T + 16 * a₀ := by
  have ha0 : 0 < a := ha.2.1
  have ha_le : a ≤ η * T := ha.2.2
  have hdef_int : ∀ u v : ℝ, IntegrableOn (defect S a) (Ioc u v) volume := fun u v =>
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
      (integrableOn_ind_Ioc hSm u v)).sub
      (integrableOn_ind_shift_Ioc hSm u v a) |>.sub
      (integrableOn_ind_shift_Ioc hSm u v (2 * a))
  have hdef_shift_int : IntegrableOn (fun x => defect S a (x + a))
      (Ioc 0 ((1 - 3 * η) * T)) volume := by
    have h_eq : (fun x => defect S a (x + a)) =
        (fun x => 2 - ind S (x + a) - ind S (x + 2 * a) - ind S (x + 3 * a)) := by
      ext x; unfold defect; ring_nf
    rw [h_eq]
    exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub
      (integrableOn_ind_shift_Ioc hSm 0 ((1 - 3 * η) * T) a)).sub
      (integrableOn_ind_shift_Ioc hSm 0 ((1 - 3 * η) * T) (2 * a)) |>.sub
      (integrableOn_ind_shift_Ioc hSm 0 ((1 - 3 * η) * T) (3 * a))
  have habs_int : IntegrableOn (fun x => |ind S (x + 3 * a) - ind S x|)
      (Ioc 0 ((1 - 3 * η) * T)) volume :=
    ((integrableOn_ind_shift_Ioc hSm 0 ((1 - 3 * η) * T) (3 * a)).sub
      (integrableOn_ind_Ioc hSm 0 ((1 - 3 * η) * T))).abs
  have hpt : ∀ x : ℝ, |ind S (x + 3 * a) - ind S x| ≤ defect S a x + defect S a (x + a) := by
    intro x
    have hd1 : 0 ≤ defect S a x := defect_nonneg hSpos hK4 ha.1 x
    have hd2 : 0 ≤ defect S a (x + a) := defect_nonneg hSpos hK4 ha.1 (x + a)
    have hdiff : ind S (x + 3 * a) - ind S x = defect S a x - defect S a (x + a) := by
      unfold defect
      have h1 : x + a + a = x + 2 * a := by ring
      have h2 : x + a + 2 * a = x + 3 * a := by ring
      rw [h1, h2]
      ring
    rw [hdiff, abs_le]
    constructor <;> linarith
  have hstep1 : ∫ x in Ioc 0 ((1 - 3 * η) * T), |ind S (x + 3 * a) - ind S x| ≤
      (∫ x in Ioc 0 ((1 - 3 * η) * T), defect S a x) +
      (∫ x in Ioc 0 ((1 - 3 * η) * T), defect S a (x + a)) := by
    rw [← integral_add (hdef_int 0 ((1 - 3 * η) * T)) hdef_shift_int]
    exact setIntegral_mono_on habs_int ((hdef_int 0 ((1 - 3 * η) * T)).add hdef_shift_int)
      measurableSet_Ioc (fun x _ => hpt x)
  have hm1 : ∫ x in Ioc 0 ((1 - 3 * η) * T), defect S a x ≤
      ∫ x in Ioc 0 (T - 2 * a), defect S a x :=
    setIntegral_mono_set (hdef_int 0 (T - 2 * a))
      (Eventually.of_forall (defect_nonneg hSpos hK4 ha.1))
      (Eventually.of_forall (Ioc_subset_Ioc le_rfl (by nlinarith)))
  have hm2 : ∫ x in Ioc 0 ((1 - 3 * η) * T), defect S a (x + a) ≤
      ∫ x in Ioc 0 (T - 2 * a), defect S a x := by
    rw [setIntegral_Ioc_add_right (defect S a) 0 ((1 - 3 * η) * T) a]
    exact setIntegral_mono_set (hdef_int 0 (T - 2 * a))
      (Eventually.of_forall (defect_nonneg hSpos hK4 ha.1))
      (Eventually.of_forall (Ioc_subset_Ioc (by linarith) (by nlinarith)))
  have hbound := integral_defect_le hSm hSpos hK4 ha₀ hT hη6 hdens ha
  linarith

/-! ## Step 7: Triangle Inequality on `I = (3 η T, (1 - 3 η) T]` and Fubini -/

/-- `L¹` shift bound on `I = (3 η T, (1 - 3 η) T]` for every `h ∈ (0, δ)`. -/
lemma l1_shift_bound {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    {T η ε' h : ℝ} (hT : 0 < T) (hη0 : 0 < η) (hη6 : η < 1 / 6)
    (hdens : (2 / 3 - ε') * T ≤ ∫ x in Ioc 0 T, ind S x)
    (hh0 : 0 < h)
    (hh_lt : h < 3 * (2 * (volume (S ∩ Ioc 0 (η * T))).toReal - η * T)) :
    ∫ x in Ioc (3 * η * T) ((1 - 3 * η) * T), |ind S (x + h) - ind S x| ≤
      12 * ε' * T + 32 * a₀ := by
  rcases steinhaus_triple_diff hSm (by positivity : 0 < η * T) hh0 hh_lt with
    ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  set I : Set ℝ := Ioc (3 * η * T) ((1 - 3 * η) * T)
  have hi_lhs : IntegrableOn (fun x => |ind S (x + 3 * (a₂ - a₁)) - ind S x|) I volume :=
    ((integrableOn_ind_shift_Ioc hSm _ _ _).sub (integrableOn_ind_Ioc hSm _ _)).abs
  have hi_r1 : IntegrableOn (fun x => |ind S ((x + (-3 * a₁)) + 3 * a₂) - ind S (x + (-3 * a₁))|)
      I volume := by
    have heq : (fun x => |ind S ((x + (-3 * a₁)) + 3 * a₂) - ind S (x + (-3 * a₁))|) =
        (fun x => |ind S (x + (-3 * a₁ + 3 * a₂)) - ind S (x + (-3 * a₁))|) := by
      ext x; ring_nf
    rw [heq]
    exact ((integrableOn_ind_shift_Ioc hSm _ _ (-3 * a₁ + 3 * a₂)).sub
      (integrableOn_ind_shift_Ioc hSm _ _ (-3 * a₁))).abs
  have hi_r2 : IntegrableOn (fun x => |ind S ((x + (-3 * a₁)) + 3 * a₁) - ind S (x + (-3 * a₁))|)
      I volume := by
    have heq : (fun x => |ind S ((x + (-3 * a₁)) + 3 * a₁) - ind S (x + (-3 * a₁))|) =
        (fun x => |ind S x - ind S (x + (-3 * a₁))|) := by
      ext x; ring_nf
    rw [heq]
    exact ((integrableOn_ind_Ioc hSm _ _).sub
      (integrableOn_ind_shift_Ioc hSm _ _ (-3 * a₁))).abs
  have htri : ∫ x in I, |ind S (x + 3 * (a₂ - a₁)) - ind S x| ≤
      (∫ x in I, |ind S ((x + (-3 * a₁)) + 3 * a₂) - ind S (x + (-3 * a₁))|) +
      (∫ x in I, |ind S ((x + (-3 * a₁)) + 3 * a₁) - ind S (x + (-3 * a₁))|) := by
    rw [← integral_add hi_r1 hi_r2]
    refine setIntegral_mono_on hi_lhs (hi_r1.add hi_r2) measurableSet_Ioc (fun x _ => ?_)
    have he1 : x + 3 * (a₂ - a₁) = (x + (-3 * a₁)) + 3 * a₂ := by ring
    have he2 : x = (x + (-3 * a₁)) + 3 * a₁ := by ring
    have hfx : ind S x = ind S ((x + (-3 * a₁)) + 3 * a₁) := congrArg (ind S) he2
    rw [he1]
    calc
      |ind S ((x + -3 * a₁) + 3 * a₂) - ind S x|
          = |(ind S ((x + -3 * a₁) + 3 * a₂) - ind S (x + -3 * a₁)) -
             (ind S x - ind S (x + -3 * a₁))| := by ring_nf
      _ ≤ |ind S ((x + -3 * a₁) + 3 * a₂) - ind S (x + -3 * a₁)| +
          |ind S x - ind S (x + -3 * a₁)| := abs_sub _ _
      _ = |ind S ((x + -3 * a₁) + 3 * a₂) - ind S (x + -3 * a₁)| +
          |ind S ((x + -3 * a₁) + 3 * a₁) - ind S (x + -3 * a₁)| := by rw [hfx]
  have hsh1 : ∫ x in I, |ind S ((x + (-3 * a₁)) + 3 * a₂) - ind S (x + (-3 * a₁))| ≤
      ∫ y in Ioc 0 ((1 - 3 * η) * T), |ind S (y + 3 * a₂) - ind S y| := by
    rw [setIntegral_Ioc_add_right (fun y => |ind S (y + 3 * a₂) - ind S y|)
          (3 * η * T) ((1 - 3 * η) * T) (-3 * a₁)]
    exact setIntegral_mono_set
      (((integrableOn_ind_shift_Ioc hSm 0 ((1 - 3 * η) * T) (3 * a₂)).sub
        (integrableOn_ind_Ioc hSm 0 ((1 - 3 * η) * T))).abs)
      (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall (Ioc_subset_Ioc (by linarith [ha₁.2.2]) (by linarith [ha₁.2.1])))
  have hsh2 : ∫ x in I, |ind S ((x + (-3 * a₁)) + 3 * a₁) - ind S (x + (-3 * a₁))| ≤
      ∫ y in Ioc 0 ((1 - 3 * η) * T), |ind S (y + 3 * a₁) - ind S y| := by
    rw [setIntegral_Ioc_add_right (fun y => |ind S (y + 3 * a₁) - ind S y|)
          (3 * η * T) ((1 - 3 * η) * T) (-3 * a₁)]
    exact setIntegral_mono_set
      (((integrableOn_ind_shift_Ioc hSm 0 ((1 - 3 * η) * T) (3 * a₁)).sub
        (integrableOn_ind_Ioc hSm 0 ((1 - 3 * η) * T))).abs)
      (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall (Ioc_subset_Ioc (by linarith [ha₁.2.2]) (by linarith [ha₁.2.1])))
  have hqp1 := l1_quasi_periodicity hSm hSpos hK4 ha₀ hT hη6 hdens ha₁
  have hqp2 := l1_quasi_periodicity hSm hSpos hK4 ha₀ hT hη6 hdens ha₂
  linarith

/-- Fubini upper bound on `∫_I |F_δ(x) - f(x)| dx`. -/
lemma fubini_average_upper_bound {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    {T η ε' δ : ℝ} (hT : 0 < T) (hη0 : 0 < η) (hη6 : η < 1 / 6)
    (hδ0 : 0 < δ)
    (hδ_le : δ ≤ 3 * (2 * (volume (S ∩ Ioc 0 (η * T))).toReal - η * T))
    (hdens : (2 / 3 - ε') * T ≤ ∫ x in Ioc 0 T, ind S x) :
    ∫ x in Ioc (3 * η * T) ((1 - 3 * η) * T),
      |(δ⁻¹ * ∫ h in Ioc 0 δ, ind S (x + h)) - ind S x| ≤ 12 * ε' * T + 32 * a₀ := by
  set I : Set ℝ := Ioc (3 * η * T) ((1 - 3 * η) * T)
  set J : Set ℝ := Ioc 0 δ
  have hI_fin : volume I < ⊤ := measure_Ioc_lt_top
  have hJ_fin : volume J < ⊤ := measure_Ioc_lt_top
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simp [hI_fin]⟩
  have : IsFiniteMeasure (volume.restrict J) := ⟨by simp [hJ_fin]⟩
  have hprod_int : Integrable (fun p : ℝ × ℝ => |ind S (p.1 + p.2) - ind S p.1|)
      ((volume.restrict I).prod (volume.restrict J)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact (continuous_abs.measurable.comp
        (((measurable_ind hSm).comp measurable_add).sub
          ((measurable_ind hSm).comp measurable_fst))).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      constructor <;> linarith [ind_nonneg S (p.1 + p.2), ind_le_one S (p.1 + p.2),
        ind_nonneg S p.1, ind_le_one S p.1]
  have hpt : ∀ x : ℝ,
      |(δ⁻¹ * ∫ h in J, ind S (x + h)) - ind S x| ≤
        δ⁻¹ * ∫ h in J, |ind S (x + h) - ind S x| := by
    intro x
    have hconst : ∫ _ in J, ind S x = δ * ind S x := by
      simp [J, Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hδ0.le]
    have hshift : IntegrableOn (fun h => ind S (x + h)) J volume := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        ((measurable_ind hSm).comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
      filter_upwards with h
      rw [Real.norm_of_nonneg (ind_nonneg S (x + h))]
      exact ind_le_one S (x + h)
    have heq : (δ⁻¹ * ∫ h in J, ind S (x + h)) - ind S x =
        δ⁻¹ * ∫ h in J, (ind S (x + h) - ind S x) := by
      rw [integral_sub hshift (integrableOn_const (hs := measure_Ioc_lt_top.ne)), hconst]
      field_simp [hδ0.ne']
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hδ0)]
    gcongr
    exact abs_integral_le_integral_abs
  have hF_meas : Measurable (fun x => δ⁻¹ * ∫ h in J, ind S (x + h)) := by
    refine measurable_const.mul ?_
    exact (StronglyMeasurable.integral_prod_right (f := fun x h => ind S (x + h))
      ((measurable_ind hSm).comp measurable_add).stronglyMeasurable).measurable
  have hlhs_int : IntegrableOn (fun x => |(δ⁻¹ * ∫ h in J, ind S (x + h)) - ind S x|) I volume := by
    refine Integrable.mono' (integrableOn_const (hs := hI_fin.ne) (C := (2 : ℝ)))
      (continuous_abs.measurable.comp (hF_meas.sub (measurable_ind hSm))).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
    have hF0 : 0 ≤ δ⁻¹ * ∫ h in J, ind S (x + h) :=
      mul_nonneg (inv_nonneg.mpr hδ0.le) (setIntegral_nonneg measurableSet_Ioc (fun h _ => ind_nonneg S _))
    have hF1 : δ⁻¹ * ∫ h in J, ind S (x + h) ≤ 1 := by
      have hle : ∫ h in J, ind S (x + h) ≤ ∫ _ in J, (1 : ℝ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := hJ_fin.ne))
          measurableSet_Ioc (fun h _ => ind_le_one S _)
        refine Integrable.mono' (integrableOn_const (hs := hJ_fin.ne) (C := (1 : ℝ)))
          ((measurable_ind hSm).comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
        filter_upwards with h
        rw [Real.norm_of_nonneg (ind_nonneg S _)]
        exact ind_le_one S _
      have hJ1 : ∫ _ in J, (1 : ℝ) = δ := by
        simp [J, Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hδ0.le]
      rw [hJ1] at hle
      calc
        δ⁻¹ * ∫ h in J, ind S (x + h) ≤ δ⁻¹ * δ := by gcongr
        _ = 1 := inv_mul_cancel₀ hδ0.ne'
    constructor <;> linarith [ind_nonneg S x, ind_le_one S x]
  have hstep1 : ∫ x in I, |(δ⁻¹ * ∫ h in J, ind S (x + h)) - ind S x| ≤
      δ⁻¹ * ∫ x in I, ∫ h in J, |ind S (x + h) - ind S x| := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hlhs_int (hprod_int.integral_prod_left.const_mul δ⁻¹)
      measurableSet_Ioc (fun x _ => hpt x)
  have hfubini : ∫ x in I, ∫ h in J, |ind S (x + h) - ind S x| =
      ∫ h in J, ∫ x in I, |ind S (x + h) - ind S x| :=
    integral_integral_swap hprod_int
  have hae : ∀ᵐ h ∂(volume.restrict J),
      ∫ x in I, |ind S (x + h) - ind S x| ≤ 12 * ε' * T + 32 * a₀ := by
    have hne : ∀ᵐ h ∂(volume.restrict J), h ≠ δ := by
      rw [ae_iff]
      have hsub : {h : ℝ | ¬ h ≠ δ} ⊆ {δ} := by intro h hh; simpa using hh
      exact measure_mono_null hsub (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with h hh hneδ
    have hh0 : 0 < h := hh.1
    have hh_lt : h < δ := lt_of_le_of_ne hh.2 hneδ
    exact l1_shift_bound hSm hSpos hK4 ha₀ hT hη0 hη6 hdens hh0 (lt_of_lt_of_le hh_lt hδ_le)
  have hstep2 : ∫ h in J, ∫ x in I, |ind S (x + h) - ind S x| ≤
      ∫ _ in J, (12 * ε' * T + 32 * a₀) :=
    integral_mono_ae hprod_int.integral_prod_right (integrable_const _) hae
  have hrhs : ∫ _ in J, (12 * ε' * T + 32 * a₀) = δ * (12 * ε' * T + 32 * a₀) := by
    simp [J, Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hδ0.le]
  calc
    ∫ x in I, |(δ⁻¹ * ∫ h in J, ind S (x + h)) - ind S x|
        ≤ δ⁻¹ * ∫ x in I, ∫ h in J, |ind S (x + h) - ind S x| := hstep1
    _ = δ⁻¹ * ∫ h in J, ∫ x in I, |ind S (x + h) - ind S x| := by rw [hfubini]
    _ ≤ δ⁻¹ * (δ * (12 * ε' * T + 32 * a₀)) := by
          gcongr
          linarith
    _ = 12 * ε' * T + 32 * a₀ := by field_simp [hδ0.ne']

/-! ## Step 8: Contradictory Lower Bound and Main Theorem -/

/-- Lower bound on `∫_I |F_δ(x) - f(x)| dx` via Step 3. -/
lemma average_lower_bound {S : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ : ℝ} (ha₀ : a₀ ∈ S)
    {T η ε' δ : ℝ} (hT : 0 < T) (hη6 : η < 1 / 6)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ 3 * η * T)
    (hdens : (2 / 3 - ε') * T ≤ ∫ x in Ioc 0 T, ind S x) :
    (4 / 9 - 8 / 3 * η - ε') * T - 14 / 3 * a₀ - 4 * a₀ / δ * T ≤
      ∫ x in Ioc (3 * η * T) ((1 - 3 * η) * T),
        |(δ⁻¹ * ∫ h in Ioc 0 δ, ind S (x + h)) - ind S x| := by
  set I : Set ℝ := Ioc (3 * η * T) ((1 - 3 * η) * T)
  set J : Set ℝ := Ioc 0 δ
  set F : ℝ → ℝ := fun x => δ⁻¹ * ∫ h in J, ind S (x + h)
  have hI_fin : volume I < ⊤ := measure_Ioc_lt_top
  have hJ_fin : volume J < ⊤ := measure_Ioc_lt_top
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simp [hI_fin]⟩
  have : IsFiniteMeasure (volume.restrict J) := ⟨by simp [hJ_fin]⟩
  have hprod_int : Integrable (fun p : ℝ × ℝ => ind S (p.1 + p.2))
      ((volume.restrict I).prod (volume.restrict J)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · exact ((measurable_ind hSm).comp measurable_add).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_of_nonneg (ind_nonneg S _)]
      exact ind_le_one S _
  have hF_nonneg : ∀ x : ℝ, 0 ≤ F x := fun x =>
    mul_nonneg (inv_nonneg.mpr hδ0.le)
      (setIntegral_nonneg measurableSet_Ioc (fun h _ => ind_nonneg S _))
  have hF_upper : ∀ x : ℝ, F x ≤ 2 / 3 + 2 * a₀ / δ := by
    intro x
    have hsh : ∫ h in J, ind S (x + h) = ∫ t in Ioc x (x + δ), ind S t := by
      have heq : (fun h => ind S (x + h)) = (fun h => ind S (h + x)) := by
        ext h; ring_nf
      rw [heq, setIntegral_Ioc_add_right (ind S) 0 δ x]
      have h1 : 0 + x = x := by ring
      have h2 : δ + x = x + δ := by ring
      rw [h1, h2]
    have hbound := integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ x hδ0.le
    calc
      F x = δ⁻¹ * ∫ t in Ioc x (x + δ), ind S t := by simp only [F, hsh]
      _ ≤ δ⁻¹ * ((2 / 3 : ℝ) * δ + 2 * a₀) := by gcongr
      _ = 2 / 3 + 2 * a₀ / δ := by field_simp [hδ0.ne']
  have hpt : ∀ x : ℝ, F x - (1 / 3 + 4 * a₀ / δ) * ind S x ≤ |F x - ind S x| := by
    intro x
    by_cases hx : x ∈ S
    · have hind : ind S x = 1 := by simp [ind, hx]
      rw [hind, mul_one]
      have h1 : 1 - F x ≤ |F x - 1| := by
        rw [← neg_sub]
        exact neg_le_abs (F x - 1)
      have h2 : 2 * (2 * a₀ / δ) = 4 * a₀ / δ := by ring
      linarith [hF_upper x, h2]
    · have hind : ind S x = 0 := by simp [ind, hx]
      rw [hind, mul_zero, sub_zero, abs_of_nonneg (hF_nonneg x)]
  have hF_int : IntegrableOn F I volume := hprod_int.integral_prod_left.const_mul δ⁻¹
  have habs_int : IntegrableOn (fun x => |F x - ind S x|) I volume :=
    (hF_int.sub (integrableOn_ind_Ioc hSm _ _)).abs
  have hstep1 : (∫ x in I, F x) - (1 / 3 + 4 * a₀ / δ) * (∫ x in I, ind S x) ≤
      ∫ x in I, |F x - ind S x| := by
    have hrw : (∫ x in I, F x) - (1 / 3 + 4 * a₀ / δ) * (∫ x in I, ind S x) =
        ∫ x in I, (F x - (1 / 3 + 4 * a₀ / δ) * ind S x) := by
      rw [integral_sub hF_int ((integrableOn_ind_Ioc hSm _ _).const_mul (1 / 3 + 4 * a₀ / δ)),
          integral_const_mul (1 / 3 + 4 * a₀ / δ)]
    rw [hrw]
    exact setIntegral_mono_on (hF_int.sub ((integrableOn_ind_Ioc hSm _ _).const_mul _))
      habs_int measurableSet_Ioc (fun x _ => hpt x)
  have hF_int_ge : (2 / 3 - 4 * η - ε') * T - 4 * a₀ ≤ ∫ x in I, F x := by
    have hfub : ∫ x in I, F x = δ⁻¹ * ∫ h in J, ∫ x in I, ind S (x + h) := by
      change ∫ x in I, δ⁻¹ * ∫ h in J, ind S (x + h) = _
      rw [integral_const_mul, integral_integral_swap hprod_int]
    rw [hfub]
    have hinner : ∀ h ∈ J, (2 / 3 - 4 * η - ε') * T - 4 * a₀ ≤ ∫ x in I, ind S (x + h) := by
      intro h hh
      have hh0 : 0 < h := hh.1
      have hh_le : h ≤ 3 * η * T := le_trans hh.2 hδ_le
      rw [setIntegral_Ioc_add_right (ind S) (3 * η * T) ((1 - 3 * η) * T) h]
      have hs1 : ∫ x in Ioc 0 T, ind S x =
          (∫ x in Ioc 0 (3 * η * T + h), ind S x) +
          (∫ x in Ioc (3 * η * T + h) T, ind S x) :=
        setIntegral_Ioc_split (by nlinarith) (by nlinarith) (integrableOn_ind_Ioc hSm 0 T)
      have hs2 : ∫ x in Ioc (3 * η * T + h) T, ind S x =
          (∫ x in Ioc (3 * η * T + h) ((1 - 3 * η) * T + h), ind S x) +
          (∫ x in Ioc ((1 - 3 * η) * T + h) T, ind S x) :=
        setIntegral_Ioc_split (by nlinarith) (by nlinarith)
          (integrableOn_ind_Ioc hSm (3 * η * T + h) T)
      have hb1 := integral_ind_Ioc_le_two_thirds_uv hSm hSpos hK4 ha₀
        (u := 0) (v := 3 * η * T + h) (by nlinarith)
      have hb2 := integral_ind_Ioc_le_two_thirds_uv hSm hSpos hK4 ha₀
        (u := (1 - 3 * η) * T + h) (v := T) (by nlinarith)
      linarith
    have havg : ∫ _ in J, ((2 / 3 - 4 * η - ε') * T - 4 * a₀) ≤
        ∫ h in J, ∫ x in I, ind S (x + h) :=
      setIntegral_mono_on (integrableOn_const (hs := hJ_fin.ne))
        hprod_int.integral_prod_right measurableSet_Ioc hinner
    have hlhs_const : ∫ _ in J, ((2 / 3 - 4 * η - ε') * T - 4 * a₀) =
        δ * ((2 / 3 - 4 * η - ε') * T - 4 * a₀) := by
      simp [J, Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hδ0.le]
    rw [hlhs_const] at havg
    calc
      (2 / 3 - 4 * η - ε') * T - 4 * a₀
          = δ⁻¹ * (δ * ((2 / 3 - 4 * η - ε') * T - 4 * a₀)) := by field_simp [hδ0.ne']
      _ ≤ δ⁻¹ * ∫ h in J, ∫ x in I, ind S (x + h) := by gcongr
  have hf_I_le : ∫ x in I, ind S x ≤ (2 / 3 - 4 * η) * T + 2 * a₀ := by
    have heq : 3 * η * T + (1 - 6 * η) * T = (1 - 3 * η) * T := by ring
    change ∫ x in Ioc (3 * η * T) ((1 - 3 * η) * T), ind S x ≤ _
    rw [← heq]
    have hb := integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ (3 * η * T)
      (L := (1 - 6 * η) * T) (by nlinarith)
    linarith
  have hf_I_le_T : ∫ x in I, ind S x ≤ T := by
    have hle := integral_ind_Ioc_le hSm (by nlinarith : 3 * η * T ≤ (1 - 3 * η) * T)
    linarith
  have ha₀_pos : 0 < a₀ := hSpos ha₀
  have hterm : 4 * a₀ / δ * (∫ x in I, ind S x) ≤ 4 * a₀ / δ * T := by
    have hcoeff : 0 ≤ 4 * a₀ / δ := by positivity
    exact mul_le_mul_of_nonneg_left hf_I_le_T hcoeff
  linarith

/-- **Theorem 1**: Every Lebesgue-measurable `K₄`-free subset `S ⊆ (0, ∞)` has upper asymptotic
density at most `170 / 261`. -/
theorem k4free_limsup_density_le (S : Set ℝ) (hSm : MeasurableSet S)
    (hSpos : S ⊆ Set.Ioi 0) (hK4 : IsK4Free S) :
    Filter.limsup (fun T : ℝ => (volume (S ∩ Set.Ioc 0 T)).toReal / T) Filter.atTop ≤ 170 / 261 := by
  set d : ℝ → ℝ := fun T => (volume (S ∩ Set.Ioc 0 T)).toReal / T
  have hd_nonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ d T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg ENNReal.toReal_nonneg hT.le
  have hd_le_one : ∀ᶠ T : ℝ in atTop, d T ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (volume (S ∩ Ioc 0 T)).toReal / T ≤ 1
    rw [← integral_ind_Ioc_eq_volume hSm 0 T, div_le_one hT]
    have hle := integral_ind_Ioc_le hSm hT.le
    linarith
  have hcobd : IsCoboundedUnder (· ≤ ·) atTop d :=
    isCoboundedUnder_le_of_eventually_le atTop hd_nonneg
  by_contra hgt
  push Not at hgt
  set α : ℝ := limsup d atTop
  have hα_pos : 0 < α := by linarith
  -- Step 1: existence of a₀ ∈ S
  have ha₀_exists : ∃ a₀ : ℝ, a₀ ∈ S := by
    have hfreq : ∃ᶠ T : ℝ in atTop, (0 : ℝ) < d T :=
      frequently_lt_of_lt_limsup hcobd hα_pos
    have hfreq' : ∃ᶠ T : ℝ in atTop, (0 : ℝ) < d T ∧ 0 < T :=
      hfreq.and_eventually (eventually_gt_atTop (0 : ℝ))
    rcases hfreq'.exists with ⟨T, hdT, hT⟩
    have hvol_pos : 0 < (volume (S ∩ Ioc 0 T)).toReal := by
      change 0 < (volume (S ∩ Ioc 0 T)).toReal / T at hdT
      exact (div_pos_iff_of_pos_right hT).mp hdT
    have hne : (S ∩ Ioc 0 T).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hvol_pos
    rcases hne with ⟨a₀, ha₀S, _⟩
    exact ⟨a₀, ha₀S⟩
  rcases ha₀_exists with ⟨a₀, ha₀⟩
  have ha₀_pos : 0 < a₀ := hSpos ha₀
  -- Upper bound α ≤ 2 / 3 from Step 3
  have hα_le : α ≤ 2 / 3 := by
    refine le_of_forall_pos_le_add fun r hr => ?_
    refine limsup_le_of_le hcobd ?_
    filter_upwards [eventually_gt_atTop (2 * a₀ / r)] with T hT
    have hT0 : 0 < T := lt_trans (by positivity) hT
    change (volume (S ∩ Ioc 0 T)).toReal / T ≤ 2 / 3 + r
    rw [← integral_ind_Ioc_eq_volume hSm 0 T]
    have hb : ∫ x in Ioc 0 T, ind S x ≤ (2 / 3 : ℝ) * T + 2 * a₀ := by
      simpa using integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ 0 (L := T) hT0.le
    have h2 : 2 * a₀ < T * r := (div_lt_iff₀ hr).mp hT
    rw [div_le_iff₀ hT0]
    linarith
  -- Set ε = 2 / 3 - α ∈ [0, 4 / 261) and pick concrete η and σ
  set ε : ℝ := 2 / 3 - α with hε
  have hε0 : 0 ≤ ε := by linarith
  have hε_lt : ε < 4 / 261 := by linarith
  set η : ℝ := 1 / 12 + 9 / 16 * ε with hη
  have hη_gt : 6 * ε < η := by linarith
  have hη0 : 0 < η := by linarith
  have hη6 : η < 1 / 6 := by linarith
  have hgap : 0 < 4 / 9 - 8 / 3 * η - 13 * ε := by linarith
  set σ : ℝ := min ((η - 6 * ε) / 12) ((4 / 9 - 8 / 3 * η - 13 * ε) / 26) with hσ
  have hσ_pos : 0 < σ := lt_min (by linarith) (by linarith)
  set ε' : ℝ := ε + σ with hε'
  have hη_gt' : 6 * ε' < η := by
    have hσ1 : σ ≤ (η - 6 * ε) / 12 := min_le_left _ _
    linarith
  have hgap' : 0 < 4 / 9 - 8 / 3 * η - 13 * ε' := by
    have hσ2 : σ ≤ (4 / 9 - 8 / 3 * η - 13 * ε) / 26 := min_le_right _ _
    linarith
  -- Choose a single sufficiently large T via Frequently from limsup
  set c₁ : ℝ := η - 6 * ε' with hc₁_def
  set c₂ : ℝ := 4 / 9 - 8 / 3 * η - 13 * ε' with hc₂_def
  have hc₁ : 0 < c₁ := by linarith
  have hc₂ : 0 < c₂ := hgap'
  set T₀ : ℝ := max (24 * a₀ / c₁) (max (100 * a₀ / c₂) (16 * a₀ / (c₁ * c₂)))
  have hfreq : ∃ᶠ T : ℝ in atTop, 2 / 3 - ε' < d T := by
    apply frequently_lt_of_lt_limsup hcobd
    change 2 / 3 - ε' < α
    linarith
  have hfreq' : ∃ᶠ T : ℝ in atTop, 2 / 3 - ε' < d T ∧ max T₀ 1 < T :=
    hfreq.and_eventually (eventually_gt_atTop (max T₀ 1))
  rcases hfreq'.exists with ⟨T, hdT, hT_big⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right T₀ 1) hT_big.le)
  have hT_ge1 : 24 * a₀ / c₁ < T :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left T₀ 1)) hT_big
  have hT_ge2 : 100 * a₀ / c₂ < T :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left T₀ 1)) hT_big
  have hT_ge3 : 16 * a₀ / (c₁ * c₂) < T :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left T₀ 1)) hT_big
  have hdens : (2 / 3 - ε') * T ≤ ∫ x in Ioc 0 T, ind S x := by
    change 2 / 3 - ε' < (volume (S ∩ Ioc 0 T)).toReal / T at hdT
    rw [← integral_ind_Ioc_eq_volume hSm 0 T, lt_div_iff₀ hT0] at hdT
    exact hdT.le
  -- Set δ = 3 * (2 * λ(S ∩ (0, η T]) - η T)
  set δ : ℝ := 3 * (2 * (volume (S ∩ Ioc 0 (η * T))).toReal - η * T) with hδ_def
  have hmass := initial_mass_ge hSm hSpos hK4 ha₀ hT0 hη0.le (by linarith) hdens
  have hδ_ge : c₁ * T - 12 * a₀ ≤ δ := by
    have : c₁ * T = (η - 6 * ε') * T := by rw [hc₁_def]
    linarith
  have hδ_half : c₁ * T / 2 < δ := by
    have h12 : 24 * a₀ < T * c₁ := (div_lt_iff₀ hc₁).mp hT_ge1
    linarith
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ_half
  have hδ_le_3ηT : δ ≤ 3 * η * T := by
    have hle : (volume (S ∩ Ioc 0 (η * T))).toReal ≤ η * T := by
      rw [← integral_ind_Ioc_eq_volume hSm 0 (η * T)]
      have := integral_ind_Ioc_le hSm (by positivity : (0 : ℝ) ≤ η * T)
      linarith
    linarith
  have hupper := fubini_average_upper_bound hSm hSpos hK4 ha₀ hT0 hη0 hη6 hδ0 le_rfl hdens
  have hlower := average_lower_bound hSm hSpos hK4 ha₀ hT0 hη6 hδ0 hδ_le_3ηT hdens
  -- Derive final contradiction: c₂ * T ≤ (110/3) * a₀ + (4 * a₀ / δ) * T
  have hcomb : c₂ * T ≤ 110 / 3 * a₀ + 4 * a₀ / δ * T := by
    have : c₂ * T = (4 / 9 - 8 / 3 * η - 13 * ε') * T := by rw [hc₂_def]
    linarith
  have hterm1 : 110 / 3 * a₀ < c₂ * T / 2 := by
    have h100 : 100 * a₀ < T * c₂ := (div_lt_iff₀ hc₂).mp hT_ge2
    linarith
  have hterm2 : 4 * a₀ / δ * T < c₂ * T / 2 := by
    have h16 : 16 * a₀ < T * (c₁ * c₂) := (div_lt_iff₀ (mul_pos hc₁ hc₂)).mp hT_ge3
    have h4 : 4 * a₀ / δ < c₂ / 2 := by
      rw [div_lt_iff₀ hδ0]
      have hmul : c₁ * T * c₂ < (2 * δ) * c₂ :=
        mul_lt_mul_of_pos_right (by linarith : c₁ * T < 2 * δ) hc₂
      have heq1 : T * (c₁ * c₂) = c₁ * T * c₂ := by ring
      linarith
    have hmulT := mul_lt_mul_of_pos_right h4 hT0
    linarith
  linarith

/-- **Corollary 2**: If `L ⊆ ℝ` is measurable and `(0, ∞) \ L` is `K₄`-free (as holds for the
limit-point set `L₁` of normalized prime gaps by Merikoski 2020), then
`liminf_{T → ∞} (volume (L ∩ (0, T])).toReal / T ≥ 91 / 261 > 1 / 3`. -/
theorem l1_liminf_density_ge_91_261 (L : Set ℝ) (hLm : MeasurableSet L)
    (hK4 : IsK4Free ((Set.Ioi 0) \ L)) :
    (91 / 261 : ℝ) ≤
      Filter.liminf (fun T : ℝ => (volume (L ∩ Set.Ioc 0 T)).toReal / T) Filter.atTop := by
  set S : Set ℝ := Set.Ioi 0 \ L
  have hSm : MeasurableSet S := measurableSet_Ioi.diff hLm
  have hSpos : S ⊆ Set.Ioi 0 := sdiff_subset
  have hS_bound := k4free_limsup_density_le S hSm hSpos hK4
  set dL : ℝ → ℝ := fun T => (volume (L ∩ Set.Ioc 0 T)).toReal / T
  set dS : ℝ → ℝ := fun T => (volume (S ∩ Set.Ioc 0 T)).toReal / T
  have heq : ∀ᶠ T : ℝ in atTop, dL T = 1 - dS T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (volume (L ∩ Ioc 0 T)).toReal / T = 1 - (volume (S ∩ Ioc 0 T)).toReal / T
    have hunion : (L ∩ Ioc 0 T) ∪ (S ∩ Ioc 0 T) = Ioc 0 T := by
      ext x
      simp only [mem_union, mem_inter_iff, S, Set.mem_sdiff, mem_Ioi, mem_Ioc]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hx : x ∈ L
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨⟨h.1, hx⟩, h⟩
    have hdisj : Disjoint (L ∩ Ioc 0 T) (S ∩ Ioc 0 T) := by
      rw [Set.disjoint_left]
      intro x hxL hxS
      exact hxS.1.2 hxL.1
    have hsum : volume (L ∩ Ioc 0 T) + volume (S ∩ Ioc 0 T) = volume (Ioc 0 T) := by
      rw [← measure_union hdisj (hSm.inter measurableSet_Ioc), hunion]
    have hLfin : volume (L ∩ Ioc 0 T) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
    have hSfin : volume (S ∩ Ioc 0 T) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
    have hreal : (volume (L ∩ Ioc 0 T)).toReal + (volume (S ∩ Ioc 0 T)).toReal = T := by
      rw [← ENNReal.toReal_add hLfin hSfin, hsum, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T - 0)]
      ring
    have hdiv : ((volume (L ∩ Ioc 0 T)).toReal + (volume (S ∩ Ioc 0 T)).toReal) / T = 1 := by
      rw [hreal, div_self hT.ne']
    rw [add_div] at hdiv
    linarith
  have hS_bd : IsBoundedUnder (· ≤ ·) atTop dS := by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (volume (S ∩ Ioc 0 T)).toReal / T ≤ 1
    rw [← integral_ind_Ioc_eq_volume hSm 0 T, div_le_one hT]
    have := integral_ind_Ioc_le hSm hT.le
    linarith
  have hL_cobd : IsCoboundedUnder (· ≥ ·) atTop dL := by
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := (1 : ℝ)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (volume (L ∩ Ioc 0 T)).toReal / T ≤ 1
    rw [← integral_ind_Ioc_eq_volume hLm 0 T, div_le_one hT]
    have := integral_ind_Ioc_le hLm hT.le
    linarith
  by_contra hlt_lim
  push Not at hlt_lim
  set a : ℝ := (liminf dL atTop + 91 / 261) / 2 with ha_def
  have ha_gt : liminf dL atTop < a := by linarith
  have ha_lt : a < 91 / 261 := by linarith
  have hlt : limsup dS atTop < 1 - a := by linarith
  have hevS : ∀ᶠ T : ℝ in atTop, dS T < 1 - a :=
    eventually_lt_of_limsup_lt hlt hS_bd
  have hle_lim : a ≤ liminf dL atTop := by
    refine le_liminf_of_le hL_cobd ?_
    filter_upwards [heq, hevS] with T hTd hTS
    linarith
  linarith

end TwinPrimes.GapInteriors.L1DensityBeatOneThird
