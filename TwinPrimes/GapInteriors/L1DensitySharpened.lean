import TwinPrimes.GapInteriors.L1DensityBeatOneThird
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Sharpened Unconditional Density Bounds: `5 / 8` for `K₄`-Free Sets and `3 / 8` for `L₁`

Formal Lean 4 verification (`0 sorry`, `0 native_decide`, standard axioms only) of:
1. `k4free_limsup_density_le_five_eighths`: every Lebesgue-measurable `K₄`-free subset
   `S ⊆ (0, ∞)` satisfies `limsup_{T → ∞} (volume (S ∩ (0, T])).toReal / T ≤ 5 / 8`.
2. `l1_liminf_density_ge_three_eighths`: under Merikoski's (2020) theorem that `(0, ∞) \ L₁`
   is `K₄`-free, `liminf_{T → ∞} (volume (L₁ ∩ (0, T])).toReal / T ≥ 3 / 8 = 0.375`.

The proof combines:
- The `K₄`-free intersection set `B = S ∩ (S - a₀) ∩ (0, T]` whose positive difference set
  `(B - B)₊` is disjoint from `S`.
- Inner regularity to pass to a compact subset `K ⊆ B` with endpoints `b₁ = min K`, `b₂ = max K`.
- A lower bound on the diameter `L = b₂ - b₁` from the universal local density bound `2 / 3`
  on `[b₁, b₂]` and the `1 / 2` bound outside `[b₁, b₂]`.
- Ruzsa's continuous Freiman `3k - 4` inequality for difference sets
  `λ((K - K)₊) ≥ min((L + λ(K)) / 2, (3 / 2) λ(K))`, proved via Raikov's theorem on `[0, L]`
  (itself derived from `ZMod.cauchy_davenport` on prime grids `ℤ / pℤ`).

@domain GapInteriors
@role theorem
@status verified
@requires TwinPrimes.GapInteriors.L1DensityBeatOneThird, Mathlib.Combinatorics.Additive.CauchyDavenport, Mathlib.Data.Nat.Prime.Infinite, Mathlib.MeasureTheory.Measure.Regular, Mathlib.Topology.MetricSpace.Thickening
@provides raikov_interval, continuous_freiman_diff, k4free_limsup_density_le_five_eighths, l1_liminf_density_ge_three_eighths
-/

namespace TwinPrimes.GapInteriors.L1DensitySharpened

open MeasureTheory Set Filter
open scoped Topology Pointwise
open TwinPrimes.GapInteriors.L1DensityBeatOneThird

/-! ## Helper Lemmas for Indicators and Measures -/

private lemma integral_ind_Ioc_eq_vol {S : Set ℝ} (hSm : MeasurableSet S) (u v : ℝ) :
    ∫ x in Ioc u v, ind S x = (volume (S ∩ Ioc u v)).toReal := by
  unfold ind
  rw [setIntegral_indicator hSm, inter_comm]
  simp [Measure.real]

private lemma ind_nonneg' (S : Set ℝ) (x : ℝ) : 0 ≤ ind S x := by
  by_cases hx : x ∈ S <;> simp [ind, hx]

private lemma ind_le_one' (S : Set ℝ) (x : ℝ) : ind S x ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [ind, hx]

private lemma measurable_ind' {S : Set ℝ} (hSm : MeasurableSet S) : Measurable (ind S) :=
  measurable_const.indicator hSm

private lemma integrableOn_ind_Ioc' {S : Set ℝ} (hSm : MeasurableSet S) (u v : ℝ) :
    IntegrableOn (ind S) (Ioc u v) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    (measurable_ind' hSm).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (ind_nonneg' S x)]
  exact ind_le_one' S x

private lemma integrableOn_ind_shift_Ioc' {S : Set ℝ} (hSm : MeasurableSet S) (u v c : ℝ) :
    IntegrableOn (fun x => ind S (x + c)) (Ioc u v) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    ((measurable_ind' hSm).comp (measurable_id.add_const c)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (ind_nonneg' S (x + c))]
  exact ind_le_one' S (x + c)

private lemma setIntegral_Ioc_add_right' (g : ℝ → ℝ) (u v c : ℝ) :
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

private lemma setIntegral_Ioc_split' {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hg : IntegrableOn g (Ioc a c) volume) :
    ∫ x in Ioc a c, g x = (∫ x in Ioc a b, g x) + (∫ x in Ioc b c, g x) := by
  have hunion : Ioc a c = Ioc a b ∪ Ioc b c := (Ioc_union_Ioc_eq_Ioc hab hbc).symm
  rw [hunion]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg.mono_set (Ioc_subset_Ioc_right hbc)) (hg.mono_set (Ioc_subset_Ioc_left hab))

private lemma integral_ind_Ioc_le' {S : Set ℝ} (hSm : MeasurableSet S) {u v : ℝ} (huv : u ≤ v) :
    ∫ x in Ioc u v, ind S x ≤ v - u := by
  have h1 : ∫ x in Ioc u v, ind S x ≤ ∫ _ in Ioc u v, (1 : ℝ) :=
    setIntegral_mono_on (integrableOn_ind_Ioc' hSm u v)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun x _ => ind_le_one' S x)
  have h2 : ∫ _ in Ioc u v, (1 : ℝ) = v - u := by
    simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  linarith

/-! ## Step 1: The `K₄`-Free Intersection Set `B = S ∩ (S - a₀) ∩ (0, T]` -/

/-- If `S ⊆ (0, ∞)` is `K₄`-free and `a₀ ∈ S`, then positive differences of elements of
`S ∩ (S - a₀)` cannot lie in `S`. -/
lemma diff_not_mem_of_k4free {S : Set ℝ} (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S)
    {a₀ b₁ b₂ : ℝ} (ha₀ : a₀ ∈ S)
    (hb₁ : b₁ ∈ S) (hb₁' : b₁ + a₀ ∈ S)
    (hb₂ : b₂ ∈ S) (hb₂' : b₂ + a₀ ∈ S) (hlt : b₁ < b₂) :
    b₂ - b₁ ∉ S := by
  intro hdiff
  have ha₀_pos : 0 < a₀ := hSpos ha₀
  have hb₁_pos : 0 < b₁ := hSpos hb₁
  have h4 := hK4 1 (1 + a₀) (1 + a₀ + b₁) (1 + a₀ + b₂)
    (by linarith) (by linarith) (by linarith) (by linarith)
  apply h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert ha₀ using 1; ring
  · convert hb₁ using 1; ring
  · convert hdiff using 1; ring
  · convert hb₁' using 1; ring
  · convert hb₂ using 1; ring
  · convert hb₂' using 1; ring

/-- Lower bound on the measure of `B = S ∩ (S - a₀) ∩ (0, T]`. -/
lemma measure_inter_shift_ge {S : Set ℝ} (hSm : MeasurableSet S)
    {a₀ T : ℝ} (ha₀ : 0 < a₀) (hT : 0 < T) :
    2 * (volume (S ∩ Ioc 0 T)).toReal - T - a₀ ≤
      (volume (S ∩ ((fun x => x + a₀) ⁻¹' S) ∩ Ioc 0 T)).toReal := by
  set B : Set ℝ := S ∩ ((fun x => x + a₀) ⁻¹' S) ∩ Ioc 0 T
  have hBm : MeasurableSet B :=
    (hSm.inter (hSm.preimage (measurable_id.add_const a₀))).inter measurableSet_Ioc
  have hpt : ∀ x ∈ Ioc 0 T, ind S x + ind S (x + a₀) ≤ 1 + ind B x := by
    intro x hx
    by_cases h1 : x ∈ S <;> by_cases h2 : x + a₀ ∈ S
    · have hxB : x ∈ B := ⟨⟨h1, h2⟩, hx⟩
      simp [ind, h1, h2, hxB]
    · have hxB : x ∉ B := fun h => h2 h.1.2
      simp [ind, h1, h2, hxB]
    · have hxB : x ∉ B := fun h => h1 h.1.1
      simp [ind, h1, h2, hxB]
    · have hxB : x ∉ B := fun h => h1 h.1.1
      simp [ind, h1, h2, hxB]
  have hint : ∫ x in Ioc 0 T, (ind S x + ind S (x + a₀)) ≤
      ∫ x in Ioc 0 T, ((1 : ℝ) + ind B x) :=
    setIntegral_mono_on
      ((integrableOn_ind_Ioc' hSm 0 T).add (integrableOn_ind_shift_Ioc' hSm 0 T a₀))
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).add
        (integrableOn_ind_Ioc' hBm 0 T))
      measurableSet_Ioc hpt
  rw [integral_add (integrableOn_ind_Ioc' hSm 0 T) (integrableOn_ind_shift_Ioc' hSm 0 T a₀),
      integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        (integrableOn_ind_Ioc' hBm 0 T),
      setIntegral_Ioc_add_right' (ind S) 0 T a₀] at hint
  have h1 : ∫ _ in Ioc 0 T, (1 : ℝ) = T := by
    simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hT.le]
  have hB : ∫ x in Ioc 0 T, ind B x = (volume B).toReal := by
    rw [integral_ind_Ioc_eq_vol hBm 0 T]
    congr 2
    exact inter_eq_left.mpr (fun x hx => hx.2)
  have hshift : (∫ x in Ioc 0 T, ind S x) - a₀ ≤ ∫ x in Ioc (0 + a₀) (T + a₀), ind S x := by
    by_cases haT : a₀ ≤ T
    · have hsp1 : ∫ x in Ioc 0 T, ind S x =
          (∫ x in Ioc 0 a₀, ind S x) + (∫ x in Ioc a₀ T, ind S x) :=
        setIntegral_Ioc_split' ha₀.le haT (integrableOn_ind_Ioc' hSm 0 T)
      have hhead : ∫ x in Ioc 0 a₀, ind S x ≤ a₀ := by
        have := integral_ind_Ioc_le' hSm ha₀.le
        linarith
      have hmono : ∫ x in Ioc a₀ T, ind S x ≤ ∫ x in Ioc (0 + a₀) (T + a₀), ind S x :=
        setIntegral_mono_set (integrableOn_ind_Ioc' hSm (0 + a₀) (T + a₀))
          (Eventually.of_forall (ind_nonneg' S))
          (Eventually.of_forall (Ioc_subset_Ioc (by linarith) (by linarith)))
      linarith
    · push Not at haT
      have hle : ∫ x in Ioc 0 T, ind S x ≤ T := by
        have := integral_ind_Ioc_le' hSm hT.le
        linarith
      have hnn : 0 ≤ ∫ x in Ioc (0 + a₀) (T + a₀), ind S x :=
        setIntegral_nonneg measurableSet_Ioc (fun x _ => ind_nonneg' S x)
      linarith
  rw [integral_ind_Ioc_eq_vol hSm 0 T] at hint hshift
  linarith

/-- On any interval `(u, v] ⊆ (0, T]`, `2 ∫_u^v f ≤ (v - u) + λ(B ∩ (u, v]) + a₀`. -/
private lemma half_bound_outside {S : Set ℝ} (hSm : MeasurableSet S)
    {a₀ T u v : ℝ} (ha₀ : 0 < a₀) (hu0 : 0 ≤ u) (huv : u ≤ v) (hvT : v ≤ T) :
    2 * (∫ x in Ioc u v, ind S x) ≤
      (v - u) + (volume ((S ∩ ((fun x => x + a₀) ⁻¹' S) ∩ Ioc 0 T) ∩ Ioc u v)).toReal + a₀ := by
  set B : Set ℝ := S ∩ ((fun x => x + a₀) ⁻¹' S) ∩ Ioc 0 T
  have hBm : MeasurableSet B :=
    (hSm.inter (hSm.preimage (measurable_id.add_const a₀))).inter measurableSet_Ioc
  have hpt : ∀ x ∈ Ioc u v, ind S x + ind S (x + a₀) ≤ 1 + ind B x := by
    intro x hx
    have hxT : x ∈ Ioc 0 T := ⟨lt_of_le_of_lt hu0 hx.1, le_trans hx.2 hvT⟩
    by_cases h1 : x ∈ S <;> by_cases h2 : x + a₀ ∈ S
    · have hxB : x ∈ B := ⟨⟨h1, h2⟩, hxT⟩
      simp [ind, h1, h2, hxB]
    · have hxB : x ∉ B := fun h => h2 h.1.2
      simp [ind, h1, h2, hxB]
    · have hxB : x ∉ B := fun h => h1 h.1.1
      simp [ind, h1, h2, hxB]
    · have hxB : x ∉ B := fun h => h1 h.1.1
      simp [ind, h1, h2, hxB]
  have hint : ∫ x in Ioc u v, (ind S x + ind S (x + a₀)) ≤
      ∫ x in Ioc u v, ((1 : ℝ) + ind B x) :=
    setIntegral_mono_on
      ((integrableOn_ind_Ioc' hSm u v).add (integrableOn_ind_shift_Ioc' hSm u v a₀))
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).add
        (integrableOn_ind_Ioc' hBm u v))
      measurableSet_Ioc hpt
  rw [integral_add (integrableOn_ind_Ioc' hSm u v) (integrableOn_ind_shift_Ioc' hSm u v a₀),
      integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        (integrableOn_ind_Ioc' hBm u v),
      setIntegral_Ioc_add_right' (ind S) u v a₀] at hint
  have h1 : ∫ _ in Ioc u v, (1 : ℝ) = v - u := by
    simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  have hB : ∫ x in Ioc u v, ind B x = (volume (B ∩ Ioc u v)).toReal :=
    integral_ind_Ioc_eq_vol hBm u v
  have hshift : (∫ x in Ioc u v, ind S x) - a₀ ≤ ∫ x in Ioc (u + a₀) (v + a₀), ind S x := by
    by_cases huv_a : u + a₀ ≤ v
    · have hsp : ∫ x in Ioc u v, ind S x =
          (∫ x in Ioc u (u + a₀), ind S x) + (∫ x in Ioc (u + a₀) v, ind S x) :=
        setIntegral_Ioc_split' (by linarith) huv_a (integrableOn_ind_Ioc' hSm u v)
      have hhead : ∫ x in Ioc u (u + a₀), ind S x ≤ a₀ := by
        have := integral_ind_Ioc_le' hSm (by linarith : u ≤ u + a₀)
        linarith
      have hmono : ∫ x in Ioc (u + a₀) v, ind S x ≤ ∫ x in Ioc (u + a₀) (v + a₀), ind S x :=
        setIntegral_mono_set (integrableOn_ind_Ioc' hSm (u + a₀) (v + a₀))
          (Eventually.of_forall (ind_nonneg' S))
          (Eventually.of_forall (Ioc_subset_Ioc le_rfl (by linarith)))
      linarith
    · push Not at huv_a
      have hle : ∫ x in Ioc u v, ind S x ≤ v - u := integral_ind_Ioc_le' hSm huv
      have hnn : 0 ≤ ∫ x in Ioc (u + a₀) (v + a₀), ind S x :=
        setIntegral_nonneg measurableSet_Ioc (fun x _ => ind_nonneg' S x)
      linarith
  linarith

/-- Lower bound on the diameter `b₂ - b₁` of a compact subset `K ⊆ B` with `λ(B \ K) ≤ γ`. -/
lemma diameter_lower_bound {S K : Set ℝ} (hSm : MeasurableSet S)
    (hSpos : S ⊆ Ioi 0) (hK4 : IsK4Free S) {a₀ T b₁ b₂ γ : ℝ}
    (ha₀ : a₀ ∈ S) (h0b₁ : 0 ≤ b₁) (hb₁b₂ : b₁ ≤ b₂) (hb₂T : b₂ ≤ T)
    (hKIcc : K ⊆ Icc b₁ b₂)
    (hdiff : (volume ((S ∩ ((fun x => x + a₀) ⁻¹' S) ∩ Ioc 0 T) \ K)).toReal ≤ γ) :
    6 * (volume (S ∩ Ioc 0 T)).toReal - 3 * T - 3 * γ - 18 * a₀ ≤ b₂ - b₁ := by
  set B : Set ℝ := S ∩ ((fun x => x + a₀) ⁻¹' S) ∩ Ioc 0 T
  have ha₀_pos : 0 < a₀ := hSpos ha₀
  have hB_fin : volume B ≠ ⊤ :=
    (measure_mono (fun x hx => hx.2)).trans_lt measure_Ioc_lt_top |>.ne
  have hBm : MeasurableSet B :=
    (hSm.inter (hSm.preimage (measurable_id.add_const a₀))).inter measurableSet_Ioc
  have h1 := half_bound_outside hSm ha₀_pos le_rfl h0b₁ (le_trans hb₁b₂ hb₂T)
  have h2 := half_bound_outside hSm ha₀_pos (le_trans h0b₁ hb₁b₂) hb₂T le_rfl
  have hmid : ∫ x in Ioc b₁ b₂, ind S x ≤ 2 / 3 * (b₂ - b₁) + 2 * a₀ := by
    have h := integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ b₁ (L := b₂ - b₁)
      (sub_nonneg.mpr hb₁b₂)
    rwa [add_sub_cancel] at h
  -- Bound λ(B ∩ (0, b₁]) + λ(B ∩ (b₂, T]) ≤ λ(B \ K) ≤ γ
  have hdisj : Disjoint (B ∩ Ioo 0 b₁) (B ∩ Ioc b₂ T) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  have hsub : (B ∩ Ioo 0 b₁) ∪ (B ∩ Ioc b₂ T) ⊆ B \ K := by
    rintro x (⟨hxB, hx1⟩ | ⟨hxB, hx2⟩)
    · refine ⟨hxB, fun hxK => ?_⟩
      linarith [(hKIcc hxK).1, hx1.2]
    · refine ⟨hxB, fun hxK => ?_⟩
      linarith [(hKIcc hxK).2, hx2.1]
  have hvol_eq : volume (B ∩ Ioc 0 b₁) = volume (B ∩ Ioo 0 b₁) := by
    have hdiff_sub : (B ∩ Ioc 0 b₁) \ (B ∩ Ioo 0 b₁) ⊆ {b₁} := by
      intro x ⟨⟨hxB, hx⟩, hnot⟩
      simp only [mem_singleton_iff]
      by_contra hne
      exact hnot ⟨hxB, hx.1, lt_of_le_of_ne hx.2 hne⟩
    have hnull : volume ((B ∩ Ioc 0 b₁) \ (B ∩ Ioo 0 b₁)) = 0 :=
      measure_mono_null hdiff_sub (by simp)
    exact le_antisymm
      (by
        have hsub' : B ∩ Ioc 0 b₁ ⊆ (B ∩ Ioo 0 b₁) ∪ ((B ∩ Ioc 0 b₁) \ (B ∩ Ioo 0 b₁)) :=
          fun x hx => by by_cases h : x ∈ B ∩ Ioo 0 b₁ <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
        calc
          volume (B ∩ Ioc 0 b₁) ≤ volume (B ∩ Ioo 0 b₁) + volume ((B ∩ Ioc 0 b₁) \ (B ∩ Ioo 0 b₁)) :=
            (measure_mono hsub').trans (measure_union_le _ _)
          _ = volume (B ∩ Ioo 0 b₁) := by rw [hnull, add_zero])
      (measure_mono (inter_subset_inter_right B Ioo_subset_Ioc_self))
  have hsum_out : (volume (B ∩ Ioc 0 b₁)).toReal + (volume (B ∩ Ioc b₂ T)).toReal ≤ γ := by
    rw [hvol_eq]
    have hfin1 : volume (B ∩ Ioo 0 b₁) ≠ ⊤ :=
      (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hB_fin) |>.ne
    have hfin2 : volume (B ∩ Ioc b₂ T) ≠ ⊤ :=
      (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hB_fin) |>.ne
    have hfin_diff : volume (B \ K) ≠ ⊤ :=
      (measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hB_fin) |>.ne
    have hle : volume (B ∩ Ioo 0 b₁) + volume (B ∩ Ioc b₂ T) ≤ volume (B \ K) := by
      rw [← measure_union hdisj (hBm.inter measurableSet_Ioc)]
      exact measure_mono hsub
    have hreal : (volume (B ∩ Ioo 0 b₁)).toReal + (volume (B ∩ Ioc b₂ T)).toReal ≤
        (volume (B \ K)).toReal := by
      rw [← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono hfin_diff hle
    exact le_trans hreal hdiff
  have hsp1 : ∫ x in Ioc 0 T, ind S x =
      (∫ x in Ioc 0 b₁, ind S x) + (∫ x in Ioc b₁ T, ind S x) :=
    setIntegral_Ioc_split' h0b₁ (le_trans hb₁b₂ hb₂T) (integrableOn_ind_Ioc' hSm 0 T)
  have hsp2 : ∫ x in Ioc b₁ T, ind S x =
      (∫ x in Ioc b₁ b₂, ind S x) + (∫ x in Ioc b₂ T, ind S x) :=
    setIntegral_Ioc_split' hb₁b₂ hb₂T (integrableOn_ind_Ioc' hSm b₁ T)
  rw [integral_ind_Ioc_eq_vol hSm 0 T] at hsp1
  linarith

/-! ## Step 2: Raikov's Theorem on `[0, L]` via `ZMod.cauchy_davenport` -/

/-- **Raikov's theorem on `[0, L]`**: for any compact `K ⊆ [0, L]` with `λ(K) > 0`, the wrapped
difference set `Qbar = ((K - K) ∩ [0, L]) ∪ (((K - K) ∩ [-L, 0]) + L)` has Lebesgue measure at
least `min L (2 * λ(K))`. -/
lemma raikov_interval {L : ℝ} (hL : 0 < L) {K : Set ℝ}
    (hKc : IsCompact K) (hKsub : K ⊆ Icc 0 L) (hKpos : 0 < (volume K).toReal) :
    min L (2 * (volume K).toReal) ≤
      (volume (((K - K) ∩ Icc 0 L) ∪ ((fun x => x + L) '' ((K - K) ∩ Icc (-L) 0)))).toReal := by
  set D : Set ℝ := K - K
  set E₁ : Set ℝ := D ∩ Icc 0 L
  set E₂ : Set ℝ := (fun x => x + L) '' (D ∩ Icc (-L) 0)
  set Qbar : Set ℝ := E₁ ∪ E₂
  have hKne : K.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hKpos
  have hDc : IsCompact D := by
    have heq : D = (fun p : ℝ × ℝ => p.1 - p.2) '' (K ×ˢ K) := by
      ext z
      simp only [D, Set.mem_sub, mem_image, mem_prod, Prod.exists]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [heq]
    exact (hKc.prod hKc).image (continuous_fst.sub continuous_snd)
  have hE₁c : IsCompact E₁ := hDc.inter_right isClosed_Icc
  have hE₂c : IsCompact E₂ := (hDc.inter_right isClosed_Icc).image (continuous_id.add continuous_const)
  have hQc : IsCompact Qbar := hE₁c.union hE₂c
  have hQfin : volume Qbar ≠ ⊤ := hQc.measure_lt_top.ne
  have h0Q : (0 : ℝ) ∈ Qbar := by
    rcases hKne with ⟨x, hx⟩
    refine Or.inl ⟨⟨x, hx, x, hx, sub_self x⟩, le_rfl, hL.le⟩
  -- It suffices to show min L (2 * λ(K)) ≤ λ(Qbar) + 2 * ε for every ε > 0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Outer regularity: pick open U ⊇ Qbar with volume U < volume Qbar + ε/2
  have hQlt : volume Qbar < volume Qbar + ENNReal.ofReal (ε / 2) := by
    have hpos : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
    exact ENNReal.lt_add_right hQfin hpos.ne'
  rcases Qbar.exists_isOpen_lt_of_lt (volume Qbar + ENNReal.ofReal (ε / 2)) hQlt with
    ⟨U, hQU, hUopen, hUvol⟩
  have hUfin : volume U ≠ ⊤ :=
    (hUvol.trans_le (by
      exact ENNReal.add_lt_top.mpr ⟨hQc.measure_lt_top, ENNReal.ofReal_lt_top⟩ |>.le)).ne
  have hUreal : (volume U).toReal ≤ (volume Qbar).toReal + ε / 2 := by
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hQfin, ENNReal.ofReal_ne_top⟩) hUvol.le
    rw [ENNReal.toReal_add hQfin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 2)] at hle
    exact hle
  -- Compactness: pick ρ > 0 such that Metric.thickening ρ Qbar ⊆ U
  rcases hQc.exists_thickening_subset_open hUopen hQU with ⟨ρ, hρ, hthick⟩
  -- Pick a prime p large enough that 2 * L / p < ρ and L / p < ε / 2
  set N : ℕ := max (Nat.ceil (2 * L / ρ) + 1) (Nat.ceil (2 * L / ε) + 1)
  rcases Nat.exists_infinite_primes N with ⟨p, hpN, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have h2Lp_lt_ρ : 2 * (L / (p : ℝ)) < ρ := by
    have h1 : 2 * L / ρ < (p : ℝ) := by
      have hceil : 2 * L / ρ ≤ (Nat.ceil (2 * L / ρ) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (2 * L / ρ) + 1 ≤ p := le_trans (le_max_left _ _) hpN
      have hleR : (Nat.ceil (2 * L / ρ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hle
      linarith
    have h2 : 2 * L / (p : ℝ) < ρ := (div_lt_iff₀ hp_pos).mpr (by
      have := (div_lt_iff₀ hρ).mp h1
      linarith)
    have h3 : 2 * (L / (p : ℝ)) = 2 * L / (p : ℝ) := by ring
    linarith
  have hLp_lt_ε : L / (p : ℝ) < ε / 2 := by
    have h1 : 2 * L / ε < (p : ℝ) := by
      have hceil : 2 * L / ε ≤ (Nat.ceil (2 * L / ε) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (2 * L / ε) + 1 ≤ p := le_trans (le_max_right _ _) hpN
      have hleR : (Nat.ceil (2 * L / ε) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hle
      linarith
    have h2 : 2 * L < (p : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  -- Grid intervals I_j = [j * L / p, (j + 1) * L / p] for j : ZMod p
  let I : ZMod p → Set ℝ := fun j =>
    Icc ((j.val : ℝ) * (L / p)) (((j.val : ℝ) + 1) * (L / p))
  let Io : ZMod p → Set ℝ := fun j =>
    Ioo ((j.val : ℝ) * (L / p)) (((j.val : ℝ) + 1) * (L / p))
  classical
  let A : Finset (ZMod p) := Finset.univ.filter (fun j => (K ∩ I j).Nonempty)
  let B : Finset (ZMod p) := A.image (fun j => -j)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A neg_injective
  -- K ⊆ ⋃ j ∈ A, I j
  have hKcov : K ⊆ ⋃ j ∈ A, I j := by
    intro x hx
    have hx0 : 0 ≤ x := (hKsub hx).1
    have hxL : x ≤ L := (hKsub hx).2
    set m : ℕ := min (p - 1) (Nat.floor (x / (L / p)))
    have hm_lt : m < p := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hp.pos Nat.one_pos)
    let j : ZMod p := (m : ZMod p)
    have hjval : j.val = m := ZMod.val_natCast_of_lt hm_lt
    have hxI : x ∈ I j := by
      simp only [I, hjval, mem_Icc]
      have hLp_pos : 0 < L / (p : ℝ) := div_pos hL hp_pos
      have hq_nonneg : 0 ≤ x / (L / p) := div_nonneg hx0 hLp_pos.le
      constructor
      · have hm_le : (m : ℝ) ≤ (Nat.floor (x / (L / p)) : ℝ) := by
          exact_mod_cast min_le_right (p - 1) (Nat.floor (x / (L / p)))
        have hfl : (Nat.floor (x / (L / p)) : ℝ) ≤ x / (L / p) := Nat.floor_le hq_nonneg
        exact (le_div_iff₀ hLp_pos).mp (le_trans hm_le hfl)
      · by_cases hcase : Nat.floor (x / (L / p)) ≤ p - 1
        · have hm_eq : m = Nat.floor (x / (L / p)) := min_eq_right hcase
          rw [hm_eq]
          have hfl : x / (L / p) < (Nat.floor (x / (L / p)) : ℝ) + 1 := Nat.lt_floor_add_one _
          exact ((div_lt_iff₀ hLp_pos).mp hfl).le
        · push Not at hcase
          have hm_eq : m = p - 1 := min_eq_left (le_of_lt hcase)
          rw [hm_eq]
          have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
            rw [Nat.cast_sub hp.pos, Nat.cast_one]
            ring
          rw [hcast]
          have hmul : (p : ℝ) * (L / p) = L := mul_div_cancel₀ L hp_pos.ne'
          linarith
    have hjA : j ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, hxI⟩
    exact mem_biUnion hjA hxI
  -- Volume bound: λ(K) ≤ A.card * (L / p)
  have hAvol : (volume K).toReal ≤ (A.card : ℝ) * (L / p) := by
    have hle : volume K ≤ ∑ j ∈ A, volume (I j) :=
      (measure_mono hKcov).trans (measure_biUnion_finset_le A I)
    have hIvol : ∀ j : ZMod p, volume (I j) = ENNReal.ofReal (L / p) := by
      intro j
      simp only [I, Real.volume_Icc]
      congr 1
      ring
    simp_rw [hIvol, Finset.sum_const, nsmul_eq_mul] at hle
    have hfin_rhs : (A.card : ENNReal) * ENNReal.ofReal (L / p) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top A.card) ENNReal.ofReal_ne_top
    have hreal := ENNReal.toReal_mono hfin_rhs hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (div_nonneg hL.le hp_pos.le)] at hreal
    exact hreal
  have hAne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty] at hAvol
    simp at hAvol
    linarith
  have hBne : B.Nonempty := hAne.image _
  -- Apply Cauchy-Davenport in ZMod p
  have hcd := ZMod.cauchy_davenport hp hAne hBne
  rw [hBcard] at hcd
  -- Show Io k ⊆ U for every k ∈ A + B
  have hIo_sub : ∀ k ∈ A + B, Io k ⊆ U := by
    intro k hk z hz
    rw [Finset.mem_add] at hk
    rcases hk with ⟨i, hiA, b, hbB, rfl⟩
    rw [Finset.mem_image] at hbB
    rcases hbB with ⟨j, hjA, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hjA
    rcases hiA with ⟨x, hxK, hxI⟩
    rcases hjA with ⟨y, hyK, hyI⟩
    simp only [I, mem_Icc] at hxI hyI
    simp only [Io, mem_Ioo] at hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hij : j.val ≤ i.val
    · -- Case 1: i.val ≥ j.val
      have hkval : (i + -j).val = i.val - j.val := by
        have hlt : i.val - j.val < p := lt_of_le_of_lt (Nat.sub_le _ _) i.val_lt
        have heq : ((i.val - j.val : ℕ) : ZMod p) = i + -j := by
          rw [Nat.cast_sub hij, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_add_neg]
        rw [← heq, ZMod.val_natCast_of_lt hlt]
      have hkvalR : ((i + -j).val : ℝ) = (i.val : ℝ) - (j.val : ℝ) := by
        rw [hkval, Nat.cast_sub hij]
      rw [hkvalR] at hz
      by_cases hxy : 0 ≤ x - y
      · refine ⟨x - y, Or.inl ⟨⟨x, hxK, y, hyK, rfl⟩, hxy, ?_⟩, ?_⟩
        · linarith [(hKsub hxK).2, (hKsub hyK).1]
        · rw [Real.dist_eq, abs_lt]
          constructor <;> nlinarith
      · push Not at hxy
        -- Here x < y, which forces i.val = j.val, so (i + -j).val = 0
        have hi_eq_j : i.val = j.val := by
          by_contra hne
          have hlt : j.val + 1 ≤ i.val := Nat.succ_le_of_lt (lt_of_le_of_ne hij (Ne.symm hne))
          have hltR : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
          have hLp_nn : 0 ≤ L / (p : ℝ) := div_nonneg hL.le hp_pos.le
          nlinarith
        have hzero : (i.val : ℝ) - (j.val : ℝ) = 0 := by rw [hi_eq_j]; ring
        rw [hzero] at hz
        refine ⟨0, h0Q, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [div_pos hL hp_pos]
    · -- Case 2: i.val < j.val
      push Not at hij
      have hi_lt : i.val < p := i.val_lt
      have hj_lt : j.val < p := j.val_lt
      have hkval : (i + -j).val = i.val + p - j.val := by
        have hlt : i.val + p - j.val < p := by omega
        have heq : ((i.val + p - j.val : ℕ) : ZMod p) = i + -j := by
          have hle : j.val ≤ i.val + p := by omega
          rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
              ZMod.natCast_self, add_zero, sub_eq_add_neg]
        rw [← heq, ZMod.val_natCast_of_lt hlt]
      have hkvalR : ((i + -j).val : ℝ) = (i.val : ℝ) + (p : ℝ) - (j.val : ℝ) := by
        have hle : j.val ≤ i.val + p := by omega
        rw [hkval, Nat.cast_sub hle, Nat.cast_add]
      rw [hkvalR] at hz
      have hxy : x - y ≤ 0 := by
        have hle : i.val + 1 ≤ j.val := Nat.succ_le_of_lt hij
        have hleR : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hle
        have hLp_nn : 0 ≤ L / (p : ℝ) := div_nonneg hL.le hp_pos.le
        nlinarith
      refine ⟨(x - y) + L, Or.inr ⟨x - y, ⟨⟨x, hxK, y, hyK, rfl⟩, ?_, hxy⟩, rfl⟩, ?_⟩
      · linarith [(hKsub hxK).1, (hKsub hyK).2]
      · rw [Real.dist_eq, abs_lt]
        have hpLp : (p : ℝ) * (L / p) = L := mul_div_cancel₀ L hp_pos.ne'
        constructor <;> nlinarith
  -- Pairwise disjointness of Io k for k ∈ A + B
  have hdisj : Set.PairwiseDisjoint (↑(A + B) : Set (ZMod p)) Io := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    simp only [Io, mem_Ioo] at hz₁ hz₂
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne (ZMod.val_injective p h)
    have hLp_pos : 0 < L / (p : ℝ) := div_pos hL hp_pos
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h1 : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    · have h1 : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith
  -- Sum the measures of Io k inside U
  have hU_ge : ((A + B).card : ℝ) * (L / p) ≤ (volume U).toReal := by
    have hsubU : (⋃ k ∈ A + B, Io k) ⊆ U := by
      intro z hz
      simp only [mem_iUnion] at hz
      rcases hz with ⟨k, hk, hzk⟩
      exact hIo_sub k hk hzk
    have hvol_union : volume (⋃ k ∈ A + B, Io k) = ∑ k ∈ A + B, volume (Io k) :=
      measure_biUnion_finset hdisj (fun k _ => measurableSet_Ioo)
    have hle : ∑ k ∈ A + B, volume (Io k) ≤ volume U := by
      rw [← hvol_union]
      exact measure_mono hsubU
    have hIovol : ∀ k : ZMod p, volume (Io k) = ENNReal.ofReal (L / p) := by
      intro k
      simp only [Io, Real.volume_Ioo]
      congr 1
      ring
    simp_rw [hIovol, Finset.sum_const, nsmul_eq_mul] at hle
    have hreal := ENNReal.toReal_mono hUfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (div_nonneg hL.le hp_pos.le)] at hreal
    exact hreal
  -- Combine Cauchy-Davenport with volume bounds
  have hcdR : min (p : ℝ) (2 * (A.card : ℝ) - 1) ≤ ((A + B).card : ℝ) := by
    have hA1 : 1 ≤ A.card + A.card := by
      have := hAne.card_pos
      omega
    rcases le_total p (A.card + A.card - 1) with hle | hle
    · have hp_le : p ≤ (A + B).card := le_trans (by rw [min_eq_left hle]) hcd
      have hp_leR : (p : ℝ) ≤ ((A + B).card : ℝ) := by exact_mod_cast hp_le
      exact le_trans (min_le_left _ _) hp_leR
    · have h2_le : A.card + A.card - 1 ≤ (A + B).card :=
        le_trans (by rw [min_eq_right hle]) hcd
      have h2_leR : ((A.card + A.card - 1 : ℕ) : ℝ) ≤ ((A + B).card : ℝ) := by
        exact_mod_cast h2_le
      rw [Nat.cast_sub hA1, Nat.cast_add, Nat.cast_one] at h2_leR
      exact le_trans (min_le_right _ _) (by linarith)
  have hLp_nn : 0 ≤ L / (p : ℝ) := div_nonneg hL.le hp_pos.le
  have hmin_le : min L (2 * (volume K).toReal) - L / p ≤ ((A + B).card : ℝ) * (L / p) := by
    have hmul := mul_le_mul_of_nonneg_right hcdR hLp_nn
    rw [min_mul_of_nonneg _ _ hLp_nn, mul_div_cancel₀ L hp_pos.ne'] at hmul
    have hmin2 : min L (2 * (volume K).toReal - L / p) ≤
        min L ((2 * (A.card : ℝ) - 1) * (L / p)) := by
      apply min_le_min le_rfl
      have : (2 * (A.card : ℝ) - 1) * (L / p) = 2 * ((A.card : ℝ) * (L / p)) - L / p := by ring
      linarith
    have hmin1 : min L (2 * (volume K).toReal) - L / p ≤ min L (2 * (volume K).toReal - L / p) := by
      apply le_min
      · exact le_trans (sub_le_self _ hLp_nn) (min_le_left _ _)
      · exact sub_le_sub_right (min_le_right _ _) _
    exact le_trans (le_trans hmin1 hmin2) hmul
  linarith

/-! ## Step 3: Ruzsa's Continuous Freiman `3k - 4` Bound for Difference Sets -/

/-- **Continuous Freiman `3k - 4` for difference sets**: for any compact `K' ⊆ [0, L]` with
`0 ∈ K'`, `L ∈ K'`, and `λ(K') > 0`,
`λ((K' - K') ∩ (0, L]) ≥ min((L + λ(K')) / 2, (3 / 2) λ(K'))`. -/
lemma continuous_freiman_diff {L : ℝ} (hL : 0 < L) {K' : Set ℝ}
    (hKc : IsCompact K') (hKsub : K' ⊆ Icc 0 L) (h0 : (0 : ℝ) ∈ K') (hLmem : L ∈ K')
    (hKpos : 0 < (volume K').toReal) :
    min ((L + (volume K').toReal) / 2) (3 / 2 * (volume K').toReal) ≤
      (volume ((K' - K') ∩ Ioc 0 L)).toReal := by
  set D : Set ℝ := K' - K'
  set E₁ : Set ℝ := D ∩ Icc 0 L
  set E₂ : Set ℝ := (fun x => x + L) '' (D ∩ Icc (-L) 0)
  set Qbar : Set ℝ := E₁ ∪ E₂
  have hDc : IsCompact D := by
    have heq : D = (fun p : ℝ × ℝ => p.1 - p.2) '' (K' ×ˢ K') := by
      ext z
      simp only [D, Set.mem_sub, mem_image, mem_prod, Prod.exists]
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [heq]
    exact (hKc.prod hKc).image (continuous_fst.sub continuous_snd)
  have hE₁c : IsCompact E₁ := hDc.inter_right isClosed_Icc
  have hE₂c : IsCompact E₂ :=
    (hDc.inter_right isClosed_Icc).image (continuous_id.add continuous_const)
  have hE₁m : MeasurableSet E₁ := hE₁c.measurableSet
  have hE₂m : MeasurableSet E₂ := hE₂c.measurableSet
  have hE₁fin : volume E₁ ≠ ⊤ := hE₁c.measure_lt_top.ne
  have hE₂fin : volume E₂ ≠ ⊤ := hE₂c.measure_lt_top.ne
  have hQfin : volume Qbar ≠ ⊤ := (hE₁c.union hE₂c).measure_lt_top.ne
  have hIfin : volume (E₁ ∩ E₂) ≠ ⊤ :=
    (measure_mono inter_subset_left).trans_lt hE₁c.measure_lt_top |>.ne
  -- Step A: volume E₁ = volume E₂ by symmetry D = -D and translation invariance
  have hE₂_eq : volume E₂ = volume E₁ := by
    have htr : volume E₂ = volume (D ∩ Icc (-L) 0) := by
      have heq : E₂ = (fun x => x + (-L)) ⁻¹' (D ∩ Icc (-L) 0) := by
        ext z
        simp only [E₂, mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : x + L + -L = x := by ring
          rwa [this]
        · intro hz
          exact ⟨z + (-L), hz, by ring⟩
      rw [heq]
      exact measure_preimage_add_right volume (-L) (D ∩ Icc (-L) 0)
    rw [htr]
    have hneg : D ∩ Icc (-L) 0 = (fun x : ℝ => (-1 : ℝ) * x) ⁻¹' E₁ := by
      ext z
      simp only [E₁, D, Set.mem_sub, mem_inter_iff, mem_Icc, mem_preimage]
      constructor
      · rintro ⟨⟨x, hx, y, hy, rfl⟩, h1, h2⟩
        exact ⟨⟨y, hy, x, hx, by ring⟩, by linarith, by linarith⟩
      · rintro ⟨⟨x, hx, y, hy, hxy⟩, h1, h2⟩
        exact ⟨⟨y, hy, x, hx, by linarith⟩, by linarith, by linarith⟩
    rw [hneg]
    simpa using Real.volume_preimage_mul_left (show (-1 : ℝ) ≠ 0 by norm_num) E₁
  -- Step B: K' ⊆ E₁ ∩ E₂
  have hKsub_inter : K' ⊆ E₁ ∩ E₂ := by
    intro t ht
    have htI := hKsub ht
    refine ⟨⟨⟨t, ht, 0, h0, sub_zero t⟩, htI⟩, ?_⟩
    exact ⟨t - L, ⟨⟨t, ht, L, hLmem, rfl⟩, by linarith [htI.1], by linarith [htI.2]⟩, by ring⟩
  -- Step C: 2 * λ(E₁) = λ(E₁) + λ(E₂) = λ(Qbar) + λ(E₁ ∩ E₂) ≥ λ(Qbar) + λ(K')
  have hsum : volume E₁ + volume E₂ = volume Qbar + volume (E₁ ∩ E₂) :=
    (measure_union_add_inter E₁ hE₂m).symm
  have hsumR : (volume E₁).toReal + (volume E₂).toReal =
      (volume Qbar).toReal + (volume (E₁ ∩ E₂)).toReal := by
    rw [← ENNReal.toReal_add hE₁fin hE₂fin, hsum, ENNReal.toReal_add hQfin hIfin]
  rw [hE₂_eq] at hsumR
  have hK_le : (volume K').toReal ≤ (volume (E₁ ∩ E₂)).toReal :=
    ENNReal.toReal_mono hIfin (measure_mono hKsub_inter)
  -- Step D: λ(E₁) = λ(D ∩ Ioc 0 L) since {0} has measure 0
  have hE₁_Ioc : volume E₁ = volume (D ∩ Ioc 0 L) := by
    have hdiff : E₁ \ (D ∩ Ioc 0 L) ⊆ {0} := by
      intro x ⟨⟨hxD, hx1, hx2⟩, hnot⟩
      simp only [mem_singleton_iff]
      by_contra hne
      exact hnot ⟨hxD, lt_of_le_of_ne hx1 (Ne.symm hne), hx2⟩
    have hnull : volume (E₁ \ (D ∩ Ioc 0 L)) = 0 := measure_mono_null hdiff (by simp)
    exact le_antisymm
      (by
        have hsub : E₁ ⊆ (D ∩ Ioc 0 L) ∪ (E₁ \ (D ∩ Ioc 0 L)) :=
          fun x hx => by by_cases h : x ∈ D ∩ Ioc 0 L <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
        calc
          volume E₁ ≤ volume (D ∩ Ioc 0 L) + volume (E₁ \ (D ∩ Ioc 0 L)) :=
            (measure_mono hsub).trans (measure_union_le _ _)
          _ = volume (D ∩ Ioc 0 L) := by rw [hnull, add_zero])
      (measure_mono (inter_subset_inter_right D Ioc_subset_Icc_self))
  -- Step E: apply Raikov on [0, L]
  have hraikov := raikov_interval hL hKc hKsub hKpos
  rw [hE₁_Ioc] at hsumR
  have hmin : min L (2 * (volume K').toReal) + (volume K').toReal ≤
      2 * (volume (D ∩ Ioc 0 L)).toReal := by
    linarith
  rcases min_cases L (2 * (volume K').toReal) with ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · rw [hmin_eq] at hmin
    exact le_trans (min_le_left _ _) (by linarith)
  · rw [hmin_eq] at hmin
    exact le_trans (min_le_right _ _) (by linarith)

/-! ## Step 4: Main Theorems (`5 / 8` Upper Density and `3 / 8` Lower Density) -/

/-- **Theorem 1 (Sharpened)**: Every Lebesgue-measurable `K₄`-free subset `S ⊆ (0, ∞)` has upper
asymptotic density at most `5 / 8 = 0.625`. -/
theorem k4free_limsup_density_le_five_eighths (S : Set ℝ) (hSm : MeasurableSet S)
    (hSpos : S ⊆ Set.Ioi 0) (hK4 : IsK4Free S) :
    Filter.limsup (fun T : ℝ => (volume (S ∩ Set.Ioc 0 T)).toReal / T) Filter.atTop ≤ 5 / 8 := by
  set d : ℝ → ℝ := fun T => (volume (S ∩ Set.Ioc 0 T)).toReal / T
  have hd_nonneg : ∀ᶠ T : ℝ in atTop, 0 ≤ d T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact div_nonneg ENNReal.toReal_nonneg hT.le
  have hcobd : IsCoboundedUnder (· ≤ ·) atTop d :=
    isCoboundedUnder_le_of_eventually_le atTop hd_nonneg
  by_contra hgt
  push Not at hgt
  set α : ℝ := limsup d atTop
  have hα_pos : 0 < α := by linarith
  -- Existence of a₀ ∈ S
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
  -- Pick δ' ∈ (5 / 8, α) and a sufficiently large T
  set δ' : ℝ := (5 / 8 + α) / 2 with hδ'_def
  have hδ'_gt : 5 / 8 < δ' := by linarith
  have hδ'_lt : δ' < α := by linarith
  set η : ℝ := 4 * δ' - 5 / 2 with hη_def
  have hη_pos : 0 < η := by linarith
  set T₀ : ℝ := max 1 (max ((a₀ + 2) / (2 * δ' - 1)) ((20 * a₀ + 10) / η))
  have hfreq : ∃ᶠ T : ℝ in atTop, δ' < d T :=
    frequently_lt_of_lt_limsup hcobd hδ'_lt
  have hfreq' : ∃ᶠ T : ℝ in atTop, δ' < d T ∧ T₀ < T :=
    hfreq.and_eventually (eventually_gt_atTop T₀)
  rcases hfreq'.exists with ⟨T, hdT, hT_big⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_max_left _ _) hT_big.le)
  have hT_ge1 : (a₀ + 2) / (2 * δ' - 1) < T :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hT_big
  have hT_ge2 : (20 * a₀ + 10) / η < T :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hT_big
  have hdens : δ' * T ≤ (volume (S ∩ Ioc 0 T)).toReal := by
    change δ' < (volume (S ∩ Ioc 0 T)).toReal / T at hdT
    exact ((lt_div_iff₀ hT0).mp hdT).le
  -- Define B = S ∩ (S - a₀) ∩ (0, T]
  set B : Set ℝ := S ∩ ((fun x => x + a₀) ⁻¹' S) ∩ Ioc 0 T
  have hBm : MeasurableSet B :=
    (hSm.inter (hSm.preimage (measurable_id.add_const a₀))).inter measurableSet_Ioc
  have hBfin : volume B ≠ ⊤ :=
    (measure_mono (fun x hx => hx.2)).trans_lt measure_Ioc_lt_top |>.ne
  have hBvol : (2 * δ' - 1) * T - a₀ ≤ (volume B).toReal := by
    have h1 := measure_inter_shift_ge hSm ha₀_pos hT0
    linarith
  -- Inner regularity: pick compact K ⊆ B with volume (B \ K) < 1
  rcases hBm.exists_isCompact_sdiff_lt hBfin (by norm_num : (1 : ENNReal) ≠ 0) with
    ⟨K, hKB, hKc, hBK_lt⟩
  have hBK_real : (volume (B \ K)).toReal ≤ 1 := by
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top hBK_lt.le
    simpa using hle
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hKvol_ge : (volume B).toReal - 1 ≤ (volume K).toReal := by
    have hdecomp : volume B = volume K + volume (B \ K) := by
      conv_lhs => rw [← union_sdiff_cancel hKB]
      exact measure_union disjoint_sdiff_self_right (hBm.diff hKc.measurableSet)
    have hBKfin : volume (B \ K) ≠ ⊤ :=
      (measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hBfin) |>.ne
    have hreal : (volume B).toReal = (volume K).toReal + (volume (B \ K)).toReal := by
      rw [hdecomp, ENNReal.toReal_add hKfin hBKfin]
    linarith
  have hKpos : 0 < (volume K).toReal := by
    have h1 : a₀ + 2 < (2 * δ' - 1) * T := by
      have := (div_lt_iff₀ (by linarith : 0 < 2 * δ' - 1)).mp hT_ge1
      linarith
    linarith
  have hKne : K.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hKpos
  -- Endpoints b₁ = min K, b₂ = max K, L = b₂ - b₁
  rcases hKc.exists_isMinOn hKne continuousOn_id with ⟨b₁, hb₁K, hb₁_min⟩
  rcases hKc.exists_isMaxOn hKne continuousOn_id with ⟨b₂, hb₂K, hb₂_max⟩
  have hKIcc : K ⊆ Icc b₁ b₂ := fun x hx => ⟨hb₁_min hx, hb₂_max hx⟩
  have h0b₁ : 0 ≤ b₁ := (hKB hb₁K).2.1.le
  have hb₁b₂ : b₁ ≤ b₂ := hb₁_min hb₂K
  have hb₂T : b₂ ≤ T := (hKB hb₂K).2.2
  set L : ℝ := b₂ - b₁
  have hLpos : 0 < L := by
    have hle : (volume K).toReal ≤ L := by
      have hm := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume)).ne (measure_mono hKIcc)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb₁b₂)] at hm
      exact hm
    linarith
  -- Diameter lower bound
  have hL_ge : (6 * δ' - 3) * T - 3 - 18 * a₀ ≤ L := by
    have hd := diameter_lower_bound hSm hSpos hK4 ha₀ h0b₁ hb₁b₂ hb₂T hKIcc hBK_real
    linarith
  -- Shift K to K' = K - b₁ ⊆ [0, L]
  set K' : Set ℝ := (fun x => x - b₁) '' K
  have hK'c : IsCompact K' := hKc.image (continuous_id.sub continuous_const)
  have hK'sub : K' ⊆ Icc 0 L := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨sub_nonneg.mpr (hb₁_min hx), sub_le_sub_right (hb₂_max hx) b₁⟩
  have h0K' : (0 : ℝ) ∈ K' := ⟨b₁, hb₁K, sub_self b₁⟩
  have hLK' : L ∈ K' := ⟨b₂, hb₂K, rfl⟩
  have hK'vol : volume K' = volume K := by
    have heq : K' = (fun x => x + b₁) ⁻¹' K := by
      ext z
      simp only [K', mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have : x - b₁ + b₁ = x := by ring
        rwa [this]
      · intro hz
        exact ⟨z + b₁, hz, by ring⟩
    rw [heq]
    exact measure_preimage_add_right volume b₁ K
  have hK'pos : 0 < (volume K').toReal := by rwa [hK'vol]
  -- Apply continuous Freiman 3k - 4
  have hfreiman := continuous_freiman_diff hLpos hK'c hK'sub h0K' hLK' hK'pos
  rw [hK'vol] at hfreiman
  -- Positive differences (K' - K') ∩ (0, L] are disjoint from S and contained in (0, T]
  set Dpos : Set ℝ := (K' - K') ∩ Ioc 0 L
  have hDpos_sub : Dpos ⊆ Ioc 0 T := by
    intro d hd
    exact ⟨hd.2.1, le_trans hd.2.2 (by linarith)⟩
  have hDpos_disj : Disjoint (S ∩ Ioc 0 T) Dpos := by
    rw [Set.disjoint_left]
    intro d hdS hdD
    rcases hdD.1 with ⟨u, ⟨x, hxK, rfl⟩, v, ⟨y, hyK, rfl⟩, hduv⟩
    have hd_eq : d = x - y := by linarith
    have hyx : y < x := by linarith [hdD.2.1]
    have hxB := hKB hxK
    have hyB := hKB hyK
    have hnot := diff_not_mem_of_k4free hSpos hK4 ha₀ hyB.1.1 hyB.1.2 hxB.1.1 hxB.1.2 hyx
    exact hnot (hd_eq ▸ hdS.1)
  have hDpos_m : MeasurableSet Dpos := by
    have hD'c : IsCompact (K' - K') := by
      have heq : K' - K' = (fun p : ℝ × ℝ => p.1 - p.2) '' (K' ×ˢ K') := by
        ext z
        simp only [Set.mem_sub, mem_image, mem_prod, Prod.exists]
        constructor
        · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
        · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      rw [heq]
      exact (hK'c.prod hK'c).image (continuous_fst.sub continuous_snd)
    exact hD'c.measurableSet.inter measurableSet_Ioc
  -- Disjointness bound: λ(S ∩ (0, T]) + λ(Dpos) ≤ T
  have hdisj_sum : (volume (S ∩ Ioc 0 T)).toReal + (volume Dpos).toReal ≤ T := by
    have hle : volume (S ∩ Ioc 0 T) + volume Dpos ≤ volume (Ioc 0 T) := by
      rw [← measure_union hDpos_disj hDpos_m]
      exact measure_mono (union_subset inter_subset_right hDpos_sub)
    have hSfin : volume (S ∩ Ioc 0 T) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
    have hDfin : volume Dpos ≠ ⊤ :=
      (measure_mono hDpos_sub).trans_lt measure_Ioc_lt_top |>.ne
    have hreal := ENNReal.toReal_mono measure_Ioc_lt_top.ne hle
    rw [ENNReal.toReal_add hSfin hDfin, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ T - 0)] at hreal
    linarith
  -- Final contradiction
  have hT_eta : 20 * a₀ + 10 < η * T := by
    have := (div_lt_iff₀ hη_pos).mp hT_ge2
    linarith
  have hηT : η * T = (4 * δ' - 5 / 2) * T := by rw [hη_def]
  have h53 : (4 * δ' - 5 / 2) * T < (5 * δ' - 3) * T := by nlinarith
  rcases min_cases ((L + (volume K).toReal) / 2) (3 / 2 * (volume K).toReal) with
    ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
  · rw [hmin_eq] at hfreiman
    -- Case 1: (L + λ(K)) / 2 ≤ λ(Dpos), gives (5 δ' - 3) T ≤ 10 a₀ + 2, contradicting T > T₀
    linarith
  · rw [hmin_eq] at hfreiman
    -- Case 2: (3 / 2) λ(K) ≤ λ(Dpos), gives (4 δ' - 5/2) T ≤ (3/2) a₀ + 3/2, contradicting T > T₀
    linarith

/-- **Theorem 2 (Sharpened)**: If `L ⊆ ℝ` is measurable and `(0, ∞) \ L` is `K₄`-free (as holds
for the limit-point set `L₁` of normalized prime gaps by Merikoski 2020), then
`liminf_{T → ∞} (volume (L ∩ (0, T])).toReal / T ≥ 3 / 8 = 0.375`. -/
theorem l1_liminf_density_ge_three_eighths (L : Set ℝ) (hLm : MeasurableSet L)
    (hK4 : IsK4Free ((Set.Ioi 0) \ L)) :
    (3 / 8 : ℝ) ≤
      Filter.liminf (fun T : ℝ => (volume (L ∩ Set.Ioc 0 T)).toReal / T) Filter.atTop := by
  set S : Set ℝ := Set.Ioi 0 \ L
  have hSm : MeasurableSet S := measurableSet_Ioi.diff hLm
  have hSpos : S ⊆ Set.Ioi 0 := sdiff_subset
  have hS_bound := k4free_limsup_density_le_five_eighths S hSm hSpos hK4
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
    rw [← integral_ind_Ioc_eq_vol hSm 0 T, div_le_one hT]
    have := integral_ind_Ioc_le' hSm hT.le
    linarith
  have hL_cobd : IsCoboundedUnder (· ≥ ·) atTop dL := by
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := (1 : ℝ)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (volume (L ∩ Ioc 0 T)).toReal / T ≤ 1
    rw [← integral_ind_Ioc_eq_vol hLm 0 T, div_le_one hT]
    have := integral_ind_Ioc_le' hLm hT.le
    linarith
  by_contra hlt_lim
  push Not at hlt_lim
  set a : ℝ := (liminf dL atTop + 3 / 8) / 2 with ha_def
  have ha_gt : liminf dL atTop < a := by linarith
  have ha_lt : a < 3 / 8 := by linarith
  have hlt : limsup dS atTop < 1 - a := by linarith
  have hevS : ∀ᶠ T : ℝ in atTop, dS T < 1 - a :=
    eventually_lt_of_limsup_lt hlt hS_bd
  have hle_lim : a ≤ liminf dL atTop := by
    refine le_liminf_of_le hL_cobd ?_
    filter_upwards [heq, hevS] with T hTd hTS
    linarith
  linarith

end TwinPrimes.GapInteriors.L1DensitySharpened
