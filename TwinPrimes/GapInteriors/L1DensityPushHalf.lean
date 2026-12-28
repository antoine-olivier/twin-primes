import TwinPrimes.GapInteriors.L1DensitySharpened
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Pushing Unconditional `L₁` Density Beyond `3 / 8` to `19 / 50 = 0.38`

Formal Lean 4 verification (`0 sorry`, `0 native_decide`, standard axioms only) of:
1. `k4free_limsup_density_le_thirtyone_fiftieths`: every Lebesgue-measurable `K₄`-free subset
   `S ⊆ (0, ∞)` satisfies `limsup_{T → ∞} (volume (S ∩ (0, T])).toReal / T ≤ 31 / 50 = 0.62`.
2. `l1_liminf_density_ge_nineteen_fiftieths`: under Merikoski's (2020) theorem that
   `(0, ∞) \ L₁` is `K₄`-free, `liminf_{T → ∞} (volume (L₁ ∩ (0, T])).toReal / T ≥ 19 / 50 = 0.38`.

## Proof Overview (Two-Scale Subadditive Fejér + Dyadic Level-Set Hierarchy)

Assuming `limsup d(T) > 31 / 50`, we pick two scales `T₁` (large relative to a fixed `a₀ ∈ S`)
and `T₂` (large relative to `T₁`) where `S` has density at least `31 / 50`.
Let `f₂ = 1_{S ∩ (0, T₂]}`, `r(a) = (1 / T₂) ∫ f₂(x) f₂(x + a) dx`, and `d(a) = δ₂ - r(a)`.
1. **L¹ subadditivity**: `d(a) = (1 / (2 T₂)) ∫ |f₂(x + a) - f₂(x)| dx` is symmetric and
   subadditive (`d(a + b) ≤ d(a) + d(b)` and `d(a - b) ≤ d(a) + d(b)`).
2. **Fejér / Cauchy–Schwarz upper bound**: averaging `f₂` over `(0, T₁]` yields
   `(2 / T₁) ∫_{0}^{T₁} (1 - a / T₁) d(a) da ≤ δ₂ (1 - δ₂) + T₁ / T₂`.
3. **Uniform pointwise lower bound on `S ∩ (0, T₁]`**: applying `diameter_lower_bound` and
   `continuous_freiman_diff` (from `L1DensitySharpened`) to `B_a = S ∩ (S - a) ∩ (0, T₂]` for
   every `a ∈ S ∩ (0, T₁]` yields `d(a) ≥ c := 11 / 30 - (18 T₁ + 4) / T₂`.
4. **Dyadic level-set hierarchy**: for `I₁ = (0, T₁] \ S` and `I_{2^m} = {x ∈ (0, T₁] | d(x) < c / 2^m}`
   (`m = 1, 2, 3`), subadditivity gives `(I_{2^m} + I_{2^m}) ∩ (0, T₁] ⊆ I_{2^{m-1}}` and
   `(I_{2^m} - I_{2^m})_+ ⊆ I_{2^{m-1}}`.
   - 1D Brunn–Minkowski (`λ(K + K) ≥ 2 λ(K)`) controls `F_{I_{2^m}}(t)` on `(0, T₁ / 2]`.
   - `continuous_freiman_diff` plus the universal `2 / 3` local density bound controls
     `λ(I_{2^m})` on `(T₁ / 2, T₁]`.
   - Telescoping `d(x) ≥ c (1 - (1/2) 1_{I₁} - (1/4) 1_{I₂} - (1/8) 1_{I₄} - (1/8) 1_{I₈})`
     and integrating by parts against `(2 / T₁)(1 - x / T₁)` forces the Fejér integral strictly
     above `589 / 2500 = (31 / 50)(19 / 50)`, a contradiction for large `T₁` and `T₂`.

@domain GapInteriors
@role theorem
@status verified
@requires TwinPrimes.GapInteriors.L1DensitySharpened
@provides k4free_limsup_density_le_thirtyone_fiftieths, l1_liminf_density_ge_nineteen_fiftieths
-/

namespace TwinPrimes.GapInteriors.L1DensityPushHalf

open MeasureTheory Set Filter
open scoped Topology Pointwise
open TwinPrimes.GapInteriors.L1DensityBeatOneThird
open TwinPrimes.GapInteriors.L1DensitySharpened

/-! ## Helper Lemmas -/

private lemma ind_nonneg'' (S : Set ℝ) (x : ℝ) : 0 ≤ ind S x := by
  by_cases hx : x ∈ S <;> simp [ind, hx]

private lemma ind_le_one'' (S : Set ℝ) (x : ℝ) : ind S x ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [ind, hx]

private lemma measurable_ind'' {S : Set ℝ} (hSm : MeasurableSet S) : Measurable (ind S) :=
  measurable_const.indicator hSm

private lemma integral_ind_Ioc_eq_vol'' {S : Set ℝ} (hSm : MeasurableSet S) (u v : ℝ) :
    ∫ x in Ioc u v, ind S x = (volume (S ∩ Ioc u v)).toReal := by
  unfold ind
  rw [setIntegral_indicator hSm, inter_comm]
  simp [Measure.real]

private lemma integrableOn_ind_Ioc'' {S : Set ℝ} (hSm : MeasurableSet S) (u v : ℝ) :
    IntegrableOn (ind S) (Ioc u v) volume := by
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
    (measurable_ind'' hSm).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (ind_nonneg'' S x)]
  exact ind_le_one'' S x

private lemma integral_ind_Ioc_le'' {S : Set ℝ} (hSm : MeasurableSet S) {u v : ℝ} (huv : u ≤ v) :
    ∫ x in Ioc u v, ind S x ≤ v - u := by
  have h1 : ∫ x in Ioc u v, ind S x ≤ ∫ _ in Ioc u v, (1 : ℝ) :=
    setIntegral_mono_on (integrableOn_ind_Ioc'' hSm u v)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      (fun x _ => ind_le_one'' S x)
  have h2 : ∫ _ in Ioc u v, (1 : ℝ) = v - u := by
    simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  linarith

/-! ## Step 1: 1D Brunn–Minkowski `λ(A + A) ≥ 2 λ(A)` -/

/-- Elementary 1D Brunn–Minkowski: if `A, B ⊆ ℝ` are measurable of finite measure and
`x + y ∈ B` for all `x, y ∈ A`, then `2 * λ(A) ≤ λ(B)`. -/
lemma measure_add_self_le {A B : Set ℝ} (hAm : MeasurableSet A) (hAfin : volume A ≠ ⊤)
    (hBfin : volume B ≠ ⊤) (hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ B) :
    2 * (volume A).toReal ≤ (volume B).toReal := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  rcases hAm.exists_isCompact_sdiff_lt hAfin hε2 with ⟨K, hKA, hKc, hAK_lt⟩
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hAK_fin : volume (A \ K) ≠ ⊤ :=
    (measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hAfin) |>.ne
  have hAK_real : (volume (A \ K)).toReal ≤ ε / 2 := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAK_lt.le
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 2)] at hle
  have hA_eq : (volume A).toReal = (volume K).toReal + (volume (A \ K)).toReal := by
    have hdecomp : volume A = volume K + volume (A \ K) := by
      conv_lhs => rw [← union_sdiff_cancel hKA]
      exact measure_union disjoint_sdiff_self_right (hAm.diff hKc.measurableSet)
    rw [hdecomp, ENNReal.toReal_add hKfin hAK_fin]
  by_cases hKne : K.Nonempty
  · rcases hKc.exists_isMinOn hKne continuousOn_id with ⟨a, haK, ha_min⟩
    rcases hKc.exists_isMaxOn hKne continuousOn_id with ⟨b, hbK, hb_max⟩
    set K₁ : Set ℝ := (fun x => x + a) '' K
    set K₂ : Set ℝ := (fun x => x + b) '' K
    have hK₁c : IsCompact K₁ := hKc.image (continuous_id.add continuous_const)
    have hK₂c : IsCompact K₂ := hKc.image (continuous_id.add continuous_const)
    have hK₁vol : volume K₁ = volume K := by
      have heq : K₁ = (fun x => x + (-a)) ⁻¹' K := by
        ext z
        simp only [K₁, mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : x + a + -a = x := by ring
          rwa [this]
        · intro hz; exact ⟨z + -a, hz, by ring⟩
      rw [heq]
      exact measure_preimage_add_right volume (-a) K
    have hK₂vol : volume K₂ = volume K := by
      have heq : K₂ = (fun x => x + (-b)) ⁻¹' K := by
        ext z
        simp only [K₂, mem_image, mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have : x + b + -b = x := by ring
          rwa [this]
        · intro hz; exact ⟨z + -b, hz, by ring⟩
      rw [heq]
      exact measure_preimage_add_right volume (-b) K
    have hsub : K₁ ∪ K₂ ⊆ B := by
      rintro _ (⟨x, hxK, rfl⟩ | ⟨x, hxK, rfl⟩)
      · exact hadd x (hKA hxK) a (hKA haK)
      · exact hadd x (hKA hxK) b (hKA hbK)
    have hinter : K₁ ∩ K₂ ⊆ {a + b} := by
      rintro z ⟨⟨x, hxK, rfl⟩, ⟨y, hyK, hyz⟩⟩
      simp only [mem_singleton_iff]
      have hx_le : x ≤ b := hb_max hxK
      have hy_ge : a ≤ y := ha_min hyK
      linarith
    have hnull : volume (K₁ ∩ K₂) = 0 := measure_mono_null hinter (by simp)
    have hsum : volume K₁ + volume K₂ = volume (K₁ ∪ K₂) + volume (K₁ ∩ K₂) :=
      (measure_union_add_inter K₁ hK₂c.measurableSet).symm
    rw [hK₁vol, hK₂vol, hnull, add_zero] at hsum
    have hle : volume K + volume K ≤ volume B := hsum ▸ measure_mono hsub
    have hreal := ENNReal.toReal_mono hBfin hle
    rw [ENNReal.toReal_add hKfin hKfin] at hreal
    linarith
  · rw [not_nonempty_iff_eq_empty] at hKne
    rw [hKne] at hAK_real
    simp only [sdiff_empty] at hAK_real
    have hBnn : 0 ≤ (volume B).toReal := ENNReal.toReal_nonneg
    linarith

/-! ## Step 2: Measure Bound for Difference-Avoiding Subsets of `E = (0, T₁] \ S` -/

/-- If `S ⊆ (0, ∞)` is `K₄`-free, `a₀ ∈ S`, `I ⊆ (0, T₁] \ S` and `J ⊆ (0, T₁]` are measurable
such that `x - y ∈ J` for all `x, y ∈ I` with `y < x`, then
`λ(I) ≤ max ((2/3) λ(J)) ((2 λ(J) + 2 T₁ - 3 λ(S ∩ (0, T₁]) + 12 a₀) / 4)`. -/
lemma measure_diff_avoiding_le {S I J : Set ℝ} (hSm : MeasurableSet S) (hSpos : S ⊆ Ioi 0)
    (hK4 : IsK4Free S) {a₀ T₁ : ℝ} (ha₀ : a₀ ∈ S) (_hT₁ : 0 < T₁)
    (hIm : MeasurableSet I) (hIsub : I ⊆ Ioc 0 T₁ \ S)
    (hJsub : J ⊆ Ioc 0 T₁)
    (hdiff : ∀ x ∈ I, ∀ y ∈ I, y < x → x - y ∈ J) :
    (volume I).toReal ≤
      max (2 / 3 * (volume J).toReal)
        ((2 * (volume J).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4) := by
  have hIfin : volume I ≠ ⊤ :=
    (measure_mono (fun x hx => (hIsub hx).1)).trans_lt measure_Ioc_lt_top |>.ne
  have hJfin : volume J ≠ ⊤ :=
    (measure_mono hJsub).trans_lt measure_Ioc_lt_top |>.ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  rcases hIm.exists_isCompact_sdiff_lt hIfin hε0 with ⟨K, hKI, hKc, hIK_lt⟩
  have hKfin : volume K ≠ ⊤ := hKc.measure_lt_top.ne
  have hIK_fin : volume (I \ K) ≠ ⊤ :=
    (measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hIfin) |>.ne
  have hIK_real : (volume (I \ K)).toReal ≤ ε := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hIK_lt.le
    rwa [ENNReal.toReal_ofReal hε.le] at hle
  have hI_eq : (volume I).toReal = (volume K).toReal + (volume (I \ K)).toReal := by
    have hdecomp : volume I = volume K + volume (I \ K) := by
      conv_lhs => rw [← union_sdiff_cancel hKI]
      exact measure_union disjoint_sdiff_self_right (hIm.diff hKc.measurableSet)
    rw [hdecomp, ENNReal.toReal_add hKfin hIK_fin]
  by_cases hKpos : 0 < (volume K).toReal
  · have hKne : K.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hKpos
    rcases hKc.exists_isMinOn hKne continuousOn_id with ⟨b₁, hb₁K, hb₁_min⟩
    rcases hKc.exists_isMaxOn hKne continuousOn_id with ⟨b₂, hb₂K, hb₂_max⟩
    have hKIcc : K ⊆ Icc b₁ b₂ := fun x hx => ⟨hb₁_min hx, hb₂_max hx⟩
    have h0b₁ : 0 ≤ b₁ := (hIsub (hKI hb₁K)).1.1.le
    have hb₁b₂ : b₁ ≤ b₂ := hb₁_min hb₂K
    have hb₂T₁ : b₂ ≤ T₁ := (hIsub (hKI hb₂K)).1.2
    set L : ℝ := b₂ - b₁
    have hLpos : 0 < L := by
      have hle : (volume K).toReal ≤ L := by
        have hm := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume)).ne (measure_mono hKIcc)
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb₁b₂)] at hm
        exact hm
      linarith
    -- Lower bound on L from universal 2/3 density bound on (0, b₁] and (b₂, T₁] and K ⊆ (Icc b₁ b₂) \ S
    have hS1 : ∫ x in Ioc 0 b₁, ind S x ≤ 2 / 3 * b₁ + 2 * a₀ := by
      have h := integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ 0 (L := b₁) h0b₁
      simpa using h
    have hS3 : ∫ x in Ioc b₂ T₁, ind S x ≤ 2 / 3 * (T₁ - b₂) + 2 * a₀ := by
      have h := integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ b₂ (L := T₁ - b₂)
        (sub_nonneg.mpr hb₂T₁)
      rwa [add_sub_cancel] at h
    have hS2 : ∫ x in Ioc b₁ b₂, ind S x ≤ L - (volume K).toReal := by
      rw [integral_ind_Ioc_eq_vol'' hSm b₁ b₂]
      have hdisj : Disjoint (S ∩ Ioc b₁ b₂) K := by
        rw [Set.disjoint_left]
        intro x hxS hxK
        exact (hIsub (hKI hxK)).2 hxS.1
      have hsub : (S ∩ Ioc b₁ b₂) ∪ K ⊆ Icc b₁ b₂ :=
        union_subset (fun x hx => Ioc_subset_Icc_self hx.2) hKIcc
      have hsum : volume (S ∩ Ioc b₁ b₂) + volume K ≤ volume (Icc b₁ b₂) := by
        rw [← measure_union hdisj hKc.measurableSet]
        exact measure_mono hsub
      have hS2fin : volume (S ∩ Ioc b₁ b₂) ≠ ⊤ :=
        (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
      have hreal := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume)).ne hsum
      rw [ENNReal.toReal_add hS2fin hKfin, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hb₁b₂)] at hreal
      linarith
    have hsp1 : ∫ x in Ioc 0 T₁, ind S x =
        (∫ x in Ioc 0 b₁, ind S x) + (∫ x in Ioc b₁ T₁, ind S x) := by
      have hunion : Ioc 0 T₁ = Ioc 0 b₁ ∪ Ioc b₁ T₁ :=
        (Ioc_union_Ioc_eq_Ioc h0b₁ (le_trans hb₁b₂ hb₂T₁)).symm
      rw [hunion]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_ind_Ioc'' hSm 0 b₁) (integrableOn_ind_Ioc'' hSm b₁ T₁)
    have hsp2 : ∫ x in Ioc b₁ T₁, ind S x =
        (∫ x in Ioc b₁ b₂, ind S x) + (∫ x in Ioc b₂ T₁, ind S x) := by
      have hunion : Ioc b₁ T₁ = Ioc b₁ b₂ ∪ Ioc b₂ T₁ :=
        (Ioc_union_Ioc_eq_Ioc hb₁b₂ hb₂T₁).symm
      rw [hunion]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (integrableOn_ind_Ioc'' hSm b₁ b₂) (integrableOn_ind_Ioc'' hSm b₂ T₁)
    rw [integral_ind_Ioc_eq_vol'' hSm 0 T₁] at hsp1
    have hL_ge : 3 * (volume K).toReal + 3 * (volume (S ∩ Ioc 0 T₁)).toReal - 2 * T₁ - 12 * a₀ ≤ L := by
      linarith
    -- Shift K to K' = K - b₁ ⊆ [0, L] and apply continuous_freiman_diff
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
        · intro hz; exact ⟨z + b₁, hz, by ring⟩
      rw [heq]
      exact measure_preimage_add_right volume b₁ K
    have hK'pos : 0 < (volume K').toReal := by rwa [hK'vol]
    have hfreiman := continuous_freiman_diff hLpos hK'c hK'sub h0K' hLK' hK'pos
    rw [hK'vol] at hfreiman
    have hDsubJ : (K' - K') ∩ Ioc 0 L ⊆ J := by
      intro d hd
      rcases hd.1 with ⟨u, ⟨x, hxK, rfl⟩, v, ⟨y, hyK, rfl⟩, hduv⟩
      have hd_eq : d = x - y := by linarith
      have hyx : y < x := by linarith [hd.2.1]
      rw [hd_eq]
      exact hdiff x (hKI hxK) y (hKI hyK) hyx
    have hD_le_J : (volume ((K' - K') ∩ Ioc 0 L)).toReal ≤ (volume J).toReal :=
      ENNReal.toReal_mono hJfin (measure_mono hDsubJ)
    have hmin_le : min ((L + (volume K).toReal) / 2) (3 / 2 * (volume K).toReal) ≤
        (volume J).toReal := le_trans hfreiman hD_le_J
    rcases min_cases ((L + (volume K).toReal) / 2) (3 / 2 * (volume K).toReal) with
      ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
    · rw [hmin_eq] at hmin_le
      have hK_le : (volume K).toReal ≤
          (2 * (volume J).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4 := by
        linarith
      linarith [le_max_right (2 / 3 * (volume J).toReal)
        ((2 * (volume J).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4)]
    · rw [hmin_eq] at hmin_le
      have hK_le : (volume K).toReal ≤ 2 / 3 * (volume J).toReal := by linarith
      linarith [le_max_left (2 / 3 * (volume J).toReal)
        ((2 * (volume J).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4)]
  · push Not at hKpos
    have hK0 : (volume K).toReal = 0 := le_antisymm hKpos ENNReal.toReal_nonneg
    have hJnn : 0 ≤ (volume J).toReal := ENNReal.toReal_nonneg
    have hmax_nn : 0 ≤ max (2 / 3 * (volume J).toReal)
        ((2 * (volume J).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4) :=
      le_trans (by linarith) (le_max_left _ _)
    linarith

/-! ## Step 3: Autocorrelation, `L¹` Shift Distance `d`, and Fejér Bound -/

/-- Indicator of `S ∩ (0, T₂]`. -/
private noncomputable def fTrunc (S : Set ℝ) (T₂ : ℝ) : ℝ → ℝ :=
  ind (S ∩ Ioc 0 T₂)

private lemma fTrunc_measurable {S : Set ℝ} (hSm : MeasurableSet S) (T₂ : ℝ) :
    Measurable (fTrunc S T₂) :=
  measurable_ind'' (hSm.inter measurableSet_Ioc)

private lemma fTrunc_nonneg (S : Set ℝ) (T₂ x : ℝ) : 0 ≤ fTrunc S T₂ x :=
  ind_nonneg'' _ x

private lemma fTrunc_le_one (S : Set ℝ) (T₂ x : ℝ) : fTrunc S T₂ x ≤ 1 :=
  ind_le_one'' _ x

private lemma fTrunc_eq_zero_of_not_mem (S : Set ℝ) (T₂ x : ℝ) (hx : x ∉ Ioc 0 T₂) :
    fTrunc S T₂ x = 0 := by
  have : x ∉ S ∩ Ioc 0 T₂ := fun h => hx h.2
  simp [fTrunc, ind, this]

private lemma integrable_fTrunc {S : Set ℝ} (hSm : MeasurableSet S) (T₂ : ℝ) :
    Integrable (fTrunc S T₂) volume := by
  have hfin : volume (S ∩ Ioc 0 T₂) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top
  exact (integrable_indicator_iff (hSm.inter measurableSet_Ioc)).mpr
    (integrableOn_const (hs := hfin.ne))

private lemma integral_fTrunc {S : Set ℝ} (hSm : MeasurableSet S) (T₂ : ℝ) :
    ∫ x, fTrunc S T₂ x = (volume (S ∩ Ioc 0 T₂)).toReal := by
  unfold fTrunc ind
  rw [integral_indicator (hSm.inter measurableSet_Ioc)]
  simp [Measure.real]

private lemma integrable_fTrunc_shift {S : Set ℝ} (hSm : MeasurableSet S) (T₂ a : ℝ) :
    Integrable (fun x => fTrunc S T₂ (x + a)) volume :=
  (integrable_fTrunc hSm T₂).comp_add_right a

private lemma integrable_fTrunc_mul_shift {S : Set ℝ} (hSm : MeasurableSet S) (T₂ a : ℝ) :
    Integrable (fun x => fTrunc S T₂ x * fTrunc S T₂ (x + a)) volume := by
  refine Integrable.mono' (integrable_fTrunc hSm T₂)
    ((fTrunc_measurable hSm T₂).mul
      ((fTrunc_measurable hSm T₂).comp (measurable_id.add_const a))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (fTrunc_nonneg S T₂ x) (fTrunc_nonneg S T₂ (x + a)))]
  calc
    fTrunc S T₂ x * fTrunc S T₂ (x + a) ≤ fTrunc S T₂ x * 1 :=
      mul_le_mul_of_nonneg_left (fTrunc_le_one S T₂ (x + a)) (fTrunc_nonneg S T₂ x)
    _ = fTrunc S T₂ x := mul_one _

/-- Normalized autocorrelation `r(a) = (1 / T₂) ∫ f₂(x) f₂(x + a) dx`. -/
private noncomputable def autoCorr (S : Set ℝ) (T₂ a : ℝ) : ℝ :=
  (∫ x, fTrunc S T₂ x * fTrunc S T₂ (x + a)) / T₂

/-- Normalized `L¹` shift distance `d(a) = δ₂ - r(a)`. -/
private noncomputable def shiftDist (S : Set ℝ) (T₂ a : ℝ) : ℝ :=
  (volume (S ∩ Ioc 0 T₂)).toReal / T₂ - autoCorr S T₂ a

private lemma shiftDist_eq_l1 {S : Set ℝ} (hSm : MeasurableSet S) {T₂ : ℝ} (hT₂ : 0 < T₂) (a : ℝ) :
    shiftDist S T₂ a = (∫ x, |fTrunc S T₂ (x + a) - fTrunc S T₂ x|) / (2 * T₂) := by
  have hpt : ∀ x, |fTrunc S T₂ (x + a) - fTrunc S T₂ x| =
      fTrunc S T₂ (x + a) + fTrunc S T₂ x - 2 * (fTrunc S T₂ x * fTrunc S T₂ (x + a)) := by
    intro x
    by_cases h1 : x ∈ S ∩ Ioc 0 T₂ <;> by_cases h2 : x + a ∈ S ∩ Ioc 0 T₂ <;>
      (simp [fTrunc, ind, h1, h2]; try norm_num)
  simp_rw [hpt]
  have hint1 := integrable_fTrunc_shift hSm T₂ a
  have hint2 := integrable_fTrunc hSm T₂
  have hint12 : Integrable (fun x => fTrunc S T₂ (x + a) + fTrunc S T₂ x) volume := hint1.add hint2
  have hint3 : Integrable (fun x => 2 * (fTrunc S T₂ x * fTrunc S T₂ (x + a))) volume :=
    (integrable_fTrunc_mul_shift hSm T₂ a).const_mul (2 : ℝ)
  rw [integral_sub hint12 hint3, integral_add hint1 hint2, integral_const_mul,
      MeasureTheory.integral_add_right_eq_self (fTrunc S T₂) a, integral_fTrunc hSm T₂]
  unfold shiftDist autoCorr
  field_simp [hT₂.ne']
  ring

private lemma shiftDist_nonneg {S : Set ℝ} (hSm : MeasurableSet S) {T₂ : ℝ} (hT₂ : 0 < T₂) (a : ℝ) :
    0 ≤ shiftDist S T₂ a := by
  rw [shiftDist_eq_l1 hSm hT₂ a]
  exact div_nonneg (integral_nonneg fun x => abs_nonneg _) (by linarith)

private lemma shiftDist_neg {S : Set ℝ} (hSm : MeasurableSet S) {T₂ : ℝ} (hT₂ : 0 < T₂) (a : ℝ) :
    shiftDist S T₂ (-a) = shiftDist S T₂ a := by
  rw [shiftDist_eq_l1 hSm hT₂ (-a), shiftDist_eq_l1 hSm hT₂ a]
  congr 1
  have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x => |fTrunc S T₂ (x + -a) - fTrunc S T₂ x|) a
  rw [← htr]
  congr 1
  ext x
  have : x + a + -a = x := by ring
  rw [this, abs_sub_comm]

private lemma shiftDist_add_le {S : Set ℝ} (hSm : MeasurableSet S) {T₂ : ℝ} (hT₂ : 0 < T₂)
    (a b : ℝ) : shiftDist S T₂ (a + b) ≤ shiftDist S T₂ a + shiftDist S T₂ b := by
  rw [shiftDist_eq_l1 hSm hT₂ (a + b), shiftDist_eq_l1 hSm hT₂ a, shiftDist_eq_l1 hSm hT₂ b,
      ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have hint_ab : Integrable (fun x => |fTrunc S T₂ (x + (a + b)) - fTrunc S T₂ x|) volume :=
    ((integrable_fTrunc_shift hSm T₂ (a + b)).sub (integrable_fTrunc hSm T₂)).norm
  have hint_b_shift : Integrable (fun x => |fTrunc S T₂ ((x + a) + b) - fTrunc S T₂ (x + a)|) volume :=
    (((integrable_fTrunc_shift hSm T₂ b).sub (integrable_fTrunc hSm T₂)).norm).comp_add_right a
  have hint_a : Integrable (fun x => |fTrunc S T₂ (x + a) - fTrunc S T₂ x|) volume :=
    ((integrable_fTrunc_shift hSm T₂ a).sub (integrable_fTrunc hSm T₂)).norm
  have hle : ∫ x, |fTrunc S T₂ (x + (a + b)) - fTrunc S T₂ x| ≤
      ∫ x, (|fTrunc S T₂ ((x + a) + b) - fTrunc S T₂ (x + a)| +
            |fTrunc S T₂ (x + a) - fTrunc S T₂ x|) := by
    refine integral_mono hint_ab (hint_b_shift.add hint_a) fun x => ?_
    have h1 : x + (a + b) = (x + a) + b := by ring
    rw [h1]
    exact abs_sub_le _ _ _
  rw [integral_add hint_b_shift hint_a,
      MeasureTheory.integral_add_right_eq_self
        (fun x => |fTrunc S T₂ (x + b) - fTrunc S T₂ x|) a] at hle
  linarith

private lemma shiftDist_sub_le {S : Set ℝ} (hSm : MeasurableSet S) {T₂ : ℝ} (hT₂ : 0 < T₂)
    (a b : ℝ) : shiftDist S T₂ (a - b) ≤ shiftDist S T₂ a + shiftDist S T₂ b := by
  rw [sub_eq_add_neg]
  calc
    shiftDist S T₂ (a + -b) ≤ shiftDist S T₂ a + shiftDist S T₂ (-b) :=
      shiftDist_add_le hSm hT₂ a (-b)
    _ = shiftDist S T₂ a + shiftDist S T₂ b := by rw [shiftDist_neg hSm hT₂ b]

private lemma autoCorr_symm {S : Set ℝ} (T₂ a : ℝ) :
    autoCorr S T₂ (-a) = autoCorr S T₂ a := by
  unfold autoCorr
  congr 1
  have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x => fTrunc S T₂ x * fTrunc S T₂ (x + -a)) a
  rw [← htr]
  congr 1
  ext x
  have : x + a + -a = x := by ring
  rw [this, mul_comm]

private lemma autoCorr_measurable {S : Set ℝ} (hSm : MeasurableSet S) (T₂ : ℝ) :
    Measurable (autoCorr S T₂) := by
  unfold autoCorr
  refine Measurable.div_const ?_ T₂
  have hm : Measurable (fun p : ℝ × ℝ => fTrunc S T₂ p.2 * fTrunc S T₂ (p.2 + p.1)) :=
    ((fTrunc_measurable hSm T₂).comp measurable_snd).mul
      ((fTrunc_measurable hSm T₂).comp (measurable_snd.add measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private lemma shiftDist_measurable {S : Set ℝ} (hSm : MeasurableSet S) (T₂ : ℝ) :
    Measurable (shiftDist S T₂) :=
  measurable_const.sub (autoCorr_measurable hSm T₂)

private lemma autoCorr_nonneg (S : Set ℝ) {T₂ : ℝ} (hT₂ : 0 < T₂) (a : ℝ) :
    0 ≤ autoCorr S T₂ a :=
  div_nonneg (integral_nonneg fun x => mul_nonneg (fTrunc_nonneg S T₂ x) (fTrunc_nonneg S T₂ (x + a)))
    hT₂.le

private lemma autoCorr_le_one {S : Set ℝ} (hSm : MeasurableSet S) {T₂ : ℝ} (hT₂ : 0 < T₂) (a : ℝ) :
    autoCorr S T₂ a ≤ 1 := by
  unfold autoCorr
  rw [div_le_one hT₂]
  have h1 : ∫ x, fTrunc S T₂ x * fTrunc S T₂ (x + a) ≤ ∫ x, fTrunc S T₂ x := by
    refine integral_mono (integrable_fTrunc_mul_shift hSm T₂ a) (integrable_fTrunc hSm T₂) fun x => ?_
    calc
      fTrunc S T₂ x * fTrunc S T₂ (x + a) ≤ fTrunc S T₂ x * 1 :=
        mul_le_mul_of_nonneg_left (fTrunc_le_one S T₂ (x + a)) (fTrunc_nonneg S T₂ x)
      _ = fTrunc S T₂ x := mul_one _
  rw [integral_fTrunc hSm T₂] at h1
  have h2 : (volume (S ∩ Ioc 0 T₂)).toReal ≤ T₂ := by
    have hlt : volume (Ioc 0 T₂) < ⊤ := measure_Ioc_lt_top
    have hm := ENNReal.toReal_mono hlt.ne (measure_mono (inter_subset_right (s := S) (t := Ioc 0 T₂)))
    rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ T₂ - 0), sub_zero] at hm
  linarith

/-- **Fejér / Cauchy–Schwarz upper bound** on the weighted average of `shiftDist`:
`(2 / T₁) ∫_{0}^{T₁} (1 - a / T₁) d(a) da ≤ δ₂ (1 - δ₂) + T₁ / T₂`. -/
lemma fejer_shiftDist_upper_bound {S : Set ℝ} (hSm : MeasurableSet S) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    (2 / T₁) * ∫ a in Ioc 0 T₁, (1 - a / T₁) * shiftDist S T₂ a ≤
      ((volume (S ∩ Ioc 0 T₂)).toReal / T₂) * (1 - (volume (S ∩ Ioc 0 T₂)).toReal / T₂) +
        T₁ / T₂ := by
  set δ₂ : ℝ := (volume (S ∩ Ioc 0 T₂)).toReal / T₂
  have hδ₂_nn : 0 ≤ δ₂ := div_nonneg ENNReal.toReal_nonneg hT₂.le
  have hδ₂_le1 : δ₂ ≤ 1 := by
    rw [div_le_one hT₂]
    have hlt : volume (Ioc 0 T₂) < ⊤ := measure_Ioc_lt_top
    have hm := ENNReal.toReal_mono hlt.ne (measure_mono (inter_subset_right (s := S) (t := Ioc 0 T₂)))
    rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ T₂ - 0), sub_zero] at hm
  -- Define h(x) = (1 / T₁) ∫ u in Ioc 0 T₁, f₂(x + u)
  let h : ℝ → ℝ := fun x => (1 / T₁) * ∫ u in Ioc 0 T₁, fTrunc S T₂ (x + u)
  have hh_meas : Measurable h := by
    refine measurable_const.mul ?_
    have hm : Measurable (fun p : ℝ × ℝ => fTrunc S T₂ (p.1 + p.2)) :=
      (fTrunc_measurable hSm T₂).comp (measurable_fst.add measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hh_nn : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun u _ => fTrunc_nonneg S T₂ _)
  have hh_le1 : ∀ x, h x ≤ 1 := by
    intro x
    have hle : ∫ u in Ioc 0 T₁, fTrunc S T₂ (x + u) ≤ ∫ _ in Ioc 0 T₁, (1 : ℝ) :=
      setIntegral_mono_on
        (Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
          ((fTrunc_measurable hSm T₂).comp (measurable_const.add measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (fTrunc_nonneg S T₂ _)]; exact fTrunc_le_one S T₂ _))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        (fun u _ => fTrunc_le_one S T₂ _)
    have h1 : ∫ _ in Ioc 0 T₁, (1 : ℝ) = T₁ := by
      simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hT₁.le]
    have : (1 / T₁) * ∫ u in Ioc 0 T₁, fTrunc S T₂ (x + u) ≤ (1 / T₁) * T₁ :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    simpa [h, one_div, inv_mul_cancel₀ hT₁.ne'] using this
  have hh_supp : ∀ x, x ∉ Ioc (-T₁) T₂ → h x = 0 := by
    intro x hx
    simp only [h]
    have hz : ∀ u ∈ Ioc 0 T₁, fTrunc S T₂ (x + u) = 0 := by
      intro u hu
      apply fTrunc_eq_zero_of_not_mem
      intro hmem
      apply hx
      simp only [mem_Ioc] at hu hmem ⊢
      constructor <;> linarith
    rw [setIntegral_eq_zero_of_forall_eq_zero hz, mul_zero]
  -- Integrability of h and h^2 on Ioc (-T₁) T₂ and on ℝ
  have hh_int_Ioc : IntegrableOn h (Ioc (-T₁) T₂) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      hh_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hh_nn x)]
    exact hh_le1 x
  have hh2_int_Ioc : IntegrableOn (fun x => (h x) ^ 2) (Ioc (-T₁) T₂) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      (hh_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hh_nn x, hh_le1 x]
  -- Step A: ∫ x in Ioc (-T₁) T₂, h x = δ₂ * T₂
  have hh_integral : ∫ x in Ioc (-T₁) T₂, h x = δ₂ * T₂ := by
    have hprod_int : Integrable (fun p : ℝ × ℝ => fTrunc S T₂ (p.1 + p.2))
        ((volume.restrict (Ioc (-T₁) T₂)).prod (volume.restrict (Ioc 0 T₁))) := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((fTrunc_measurable hSm T₂).comp (measurable_fst.add measurable_snd)).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_of_nonneg (fTrunc_nonneg S T₂ _)]
      exact fTrunc_le_one S T₂ _
    have hswap : ∫ x in Ioc (-T₁) T₂, ∫ u in Ioc 0 T₁, fTrunc S T₂ (x + u) =
        ∫ u in Ioc 0 T₁, ∫ x in Ioc (-T₁) T₂, fTrunc S T₂ (x + u) :=
      MeasureTheory.integral_integral_swap hprod_int
    have hinner : ∀ u ∈ Ioc 0 T₁,
        ∫ x in Ioc (-T₁) T₂, fTrunc S T₂ (x + u) = (volume (S ∩ Ioc 0 T₂)).toReal := by
      intro u hu
      have heq : ∫ x in Ioc (-T₁) T₂, fTrunc S T₂ (x + u) = ∫ x, fTrunc S T₂ (x + u) := by
        rw [← integral_indicator measurableSet_Ioc]
        congr 1
        ext x
        by_cases hx : x ∈ Ioc (-T₁) T₂
        · simp [hx]
        · simp only [indicator_of_notMem hx]
          symm
          apply fTrunc_eq_zero_of_not_mem
          intro hmem
          apply hx
          simp only [mem_Ioc] at hu hmem ⊢
          constructor <;> linarith
      rw [heq, MeasureTheory.integral_add_right_eq_self (fTrunc S T₂) u, integral_fTrunc hSm T₂]
    calc
      ∫ x in Ioc (-T₁) T₂, h x
          = (1 / T₁) * ∫ x in Ioc (-T₁) T₂, ∫ u in Ioc 0 T₁, fTrunc S T₂ (x + u) := by
            simp only [h, integral_const_mul]
      _ = (1 / T₁) * ∫ u in Ioc 0 T₁, ∫ x in Ioc (-T₁) T₂, fTrunc S T₂ (x + u) := by rw [hswap]
      _ = (1 / T₁) * ∫ _ in Ioc 0 T₁, (volume (S ∩ Ioc 0 T₂)).toReal := by
            rw [setIntegral_congr_fun measurableSet_Ioc hinner]
      _ = (1 / T₁) * (T₁ * (volume (S ∩ Ioc 0 T₂)).toReal) := by
            simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hT₁.le]
      _ = δ₂ * T₂ := by
            simp only [δ₂]
            field_simp [hT₁.ne', hT₂.ne']
  -- Step B: Cauchy–Schwarz via ∫ (h x - avg)^2 ≥ 0
  set avg : ℝ := δ₂ * T₂ / (T₂ + T₁)
  have hTsum : 0 < T₂ + T₁ := by linarith
  have hcs : (δ₂ * T₂) ^ 2 / (T₂ + T₁) ≤ ∫ x in Ioc (-T₁) T₂, (h x) ^ 2 := by
    have hnn : 0 ≤ ∫ x in Ioc (-T₁) T₂, (h x - avg) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
    have hexp : ∀ x, (h x - avg) ^ 2 = (h x) ^ 2 - 2 * avg * h x + avg ^ 2 := fun x => by ring
    simp_rw [hexp] at hnn
    have hlt_Ioc : volume (Ioc (-T₁) T₂) < ⊤ := measure_Ioc_lt_top
    have hc1 : IntegrableOn (fun _ => avg ^ 2) (Ioc (-T₁) T₂) volume :=
      integrableOn_const (hs := hlt_Ioc.ne)
    have hsub_int : IntegrableOn (fun x => (h x) ^ 2 - 2 * avg * h x) (Ioc (-T₁) T₂) volume :=
      hh2_int_Ioc.sub (hh_int_Ioc.const_mul (2 * avg))
    rw [integral_add hsub_int hc1,
        integral_sub hh2_int_Ioc (hh_int_Ioc.const_mul (2 * avg)),
        integral_const_mul, hh_integral] at hnn
    have hc_val : ∫ _ in Ioc (-T₁) T₂, avg ^ 2 = (T₂ + T₁) * avg ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T₂ - -T₁)]
      ring
    rw [hc_val] at hnn
    have halg : (δ₂ * T₂) ^ 2 / (T₂ + T₁) = 2 * avg * (δ₂ * T₂) - (T₂ + T₁) * avg ^ 2 := by
      simp only [avg]
      field_simp [hTsum.ne']
      ring
    linarith
  -- Step C: Expand ∫ x in Ioc (-T₁) T₂, (h x)^2 = (T₂ / T₁^2) ∫ u ∫ v, autoCorr (v - u)
  have hh2_expand : ∫ x in Ioc (-T₁) T₂, (h x) ^ 2 =
      (T₂ / T₁ ^ 2) * ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, autoCorr S T₂ (v - u) := by
    have hsq : ∀ x, (h x) ^ 2 =
        (1 / T₁ ^ 2) * ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁,
          fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) := by
      intro x
      simp only [h]
      have h1 : ((1 / T₁) * ∫ u in Ioc 0 T₁, fTrunc S T₂ (x + u)) ^ 2 =
          (1 / T₁ ^ 2) * ((∫ u in Ioc 0 T₁, fTrunc S T₂ (x + u)) *
            (∫ v in Ioc 0 T₁, fTrunc S T₂ (x + v))) := by ring
      rw [h1]
      congr 1
      rw [← integral_mul_const]
      congr 1
      ext u
      rw [← integral_const_mul]
    simp_rw [hsq]
    rw [integral_const_mul]
    -- Swap x with (u, v) via Fubini on Ioc (-T₁) T₂ × (Ioc 0 T₁ × Ioc 0 T₁)
    let μx : Measure ℝ := volume.restrict (Ioc (-T₁) T₂)
    let μu : Measure ℝ := volume.restrict (Ioc 0 T₁)
    have : IsFiniteMeasure μx := ⟨by simp [μx]⟩
    have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
    have h3int : Integrable
        (fun p : ℝ × (ℝ × ℝ) => fTrunc S T₂ (p.1 + p.2.1) * fTrunc S T₂ (p.1 + p.2.2))
        (μx.prod (μu.prod μu)) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
      · exact (((fTrunc_measurable hSm T₂).comp (measurable_fst.add (measurable_fst.comp measurable_snd))).mul
          ((fTrunc_measurable hSm T₂).comp (measurable_fst.add (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
      · filter_upwards with p
        rw [Real.norm_of_nonneg (mul_nonneg (fTrunc_nonneg S T₂ _) (fTrunc_nonneg S T₂ _))]
        nlinarith [fTrunc_nonneg S T₂ (p.1 + p.2.1), fTrunc_le_one S T₂ (p.1 + p.2.1),
                   fTrunc_nonneg S T₂ (p.1 + p.2.2), fTrunc_le_one S T₂ (p.1 + p.2.2)]
    have hprod_eq : ∫ x in Ioc (-T₁) T₂, ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁,
          fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) =
        ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, ∫ x in Ioc (-T₁) T₂,
          fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) := by
      have hL : ∫ x in Ioc (-T₁) T₂, ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁,
            fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) =
          ∫ x, ∫ p : ℝ × ℝ, fTrunc S T₂ (x + p.1) * fTrunc S T₂ (x + p.2) ∂(μu.prod μu) ∂μx := by
        congr 1
        ext x
        have hxint : Integrable (fun p : ℝ × ℝ => fTrunc S T₂ (x + p.1) * fTrunc S T₂ (x + p.2))
            (μu.prod μu) := by
          refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
          · exact (((fTrunc_measurable hSm T₂).comp (measurable_const.add measurable_fst)).mul
              ((fTrunc_measurable hSm T₂).comp (measurable_const.add measurable_snd))).aestronglyMeasurable
          · filter_upwards with p
            rw [Real.norm_of_nonneg (mul_nonneg (fTrunc_nonneg S T₂ _) (fTrunc_nonneg S T₂ _))]
            nlinarith [fTrunc_nonneg S T₂ (x + p.1), fTrunc_le_one S T₂ (x + p.1),
                       fTrunc_nonneg S T₂ (x + p.2), fTrunc_le_one S T₂ (x + p.2)]
        exact (MeasureTheory.integral_prod _ hxint).symm
      have hR : ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, ∫ x in Ioc (-T₁) T₂,
            fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) =
          ∫ p : ℝ × ℝ, ∫ x, fTrunc S T₂ (x + p.1) * fTrunc S T₂ (x + p.2) ∂μx ∂(μu.prod μu) := by
        have hpint : Integrable
            (fun p : ℝ × ℝ => ∫ x, fTrunc S T₂ (x + p.1) * fTrunc S T₂ (x + p.2) ∂μx)
            (μu.prod μu) :=
          h3int.swap.integral_prod_left
        exact (MeasureTheory.integral_prod _ hpint).symm
      rw [hL, hR]
      exact MeasureTheory.integral_integral_swap h3int
    rw [hprod_eq]
    have hinner : ∀ u ∈ Ioc 0 T₁, ∀ v ∈ Ioc 0 T₁,
        ∫ x in Ioc (-T₁) T₂, fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) =
          T₂ * autoCorr S T₂ (v - u) := by
      intro u hu v _
      have heq : ∫ x in Ioc (-T₁) T₂, fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) =
          ∫ x, fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) := by
        rw [← integral_indicator measurableSet_Ioc]
        congr 1
        ext x
        by_cases hx : x ∈ Ioc (-T₁) T₂
        · simp [hx]
        · simp only [indicator_of_notMem hx]
          have h0 : fTrunc S T₂ (x + u) = 0 := by
            apply fTrunc_eq_zero_of_not_mem
            intro hmem
            apply hx
            simp only [mem_Ioc] at hu hmem ⊢
            constructor <;> linarith
          simp [h0]
      rw [heq]
      have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun x => fTrunc S T₂ x * fTrunc S T₂ (x + (v - u))) u
      have heq2 : (fun x => fTrunc S T₂ (x + u) * fTrunc S T₂ (x + u + (v - u))) =
          (fun x => fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v)) := by
        ext x; congr 2; ring
      rw [heq2] at htr
      rw [htr]
      unfold autoCorr
      field_simp [hT₂.ne']
    have hcongr : ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁,
          ∫ x in Ioc (-T₁) T₂, fTrunc S T₂ (x + u) * fTrunc S T₂ (x + v) =
        ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, T₂ * autoCorr S T₂ (v - u) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      exact setIntegral_congr_fun measurableSet_Ioc fun v hv => hinner u hu v hv
    rw [hcongr]
    simp_rw [integral_const_mul]
    ring
  -- Step D: ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, r(v - u) = 2 * T₁ * ∫ a in Ioc 0 T₁, (1 - a / T₁) * r(a)
  have hfejer_eq : ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, autoCorr S T₂ (v - u) =
      2 * T₁ * ∫ a in Ioc 0 T₁, (1 - a / T₁) * autoCorr S T₂ a := by
    let r : ℝ → ℝ := autoCorr S T₂
    have hr_meas : Measurable r := autoCorr_measurable hSm T₂
    have hr_nn : ∀ a, 0 ≤ r a := autoCorr_nonneg S hT₂
    have hr_le1 : ∀ a, r a ≤ 1 := autoCorr_le_one hSm hT₂
    have hr_int_Ioc : ∀ c d : ℝ, IntegrableOn r (Ioc c d) volume := fun c d =>
      Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        hr_meas.aestronglyMeasurable
        (Eventually.of_forall fun a => by rw [Real.norm_of_nonneg (hr_nn a)]; exact hr_le1 a)
    -- Split inner integral at u into Ioc 0 u and Ioc u T₁
    have hsplit : ∀ u ∈ Ioc 0 T₁,
        ∫ v in Ioc 0 T₁, r (v - u) =
          (∫ v in Ioc 0 u, r (v - u)) + (∫ v in Ioc u T₁, r (v - u)) := by
      intro u hu
      have hunion : Ioc 0 T₁ = Ioc 0 u ∪ Ioc u T₁ := (Ioc_union_Ioc_eq_Ioc hu.1.le hu.2).symm
      rw [hunion]
      have hint : IntegrableOn (fun v => r (v - u)) (Ioc 0 T₁) volume :=
        Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
          (hr_meas.comp (measurable_id.sub_const u)).aestronglyMeasurable
          (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hr_nn _)]; exact hr_le1 _)
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right hu.2)) (hint.mono_set (Ioc_subset_Ioc_left hu.1.le))
    -- Upper triangle: ∫ v in Ioc u T₁, r (v - u) = ∫ a in Ioc 0 (T₁ - u), r a
    have hupper : ∀ u ∈ Ioc 0 T₁,
        ∫ v in Ioc u T₁, r (v - u) = ∫ a in Ioc 0 (T₁ - u), r a := by
      intro u _
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      have heq : (Ioc u T₁).indicator (fun v => r (v - u)) =
          fun v => (Ioc 0 (T₁ - u)).indicator r (v + (-u)) := by
        ext v
        by_cases hv : v ∈ Ioc u T₁
        · have hv' : v + (-u) ∈ Ioc 0 (T₁ - u) := by
            simp only [mem_Ioc] at hv ⊢; constructor <;> linarith
          rw [indicator_of_mem hv, indicator_of_mem hv', sub_eq_add_neg]
        · have hv' : v + (-u) ∉ Ioc 0 (T₁ - u) := by
            simp only [mem_Ioc] at hv ⊢; intro h; apply hv; constructor <;> linarith
          simp [hv, hv']
      rw [heq]
      exact MeasureTheory.integral_add_right_eq_self (fun x => (Ioc 0 (T₁ - u)).indicator r x) (-u)
    -- Lower triangle: ∫ v in Ioc 0 u, r (v - u) = ∫ a in Ioc 0 u, r a
    have hlower : ∀ u ∈ Ioc 0 T₁,
        ∫ v in Ioc 0 u, r (v - u) = ∫ a in Ioc 0 u, r a := by
      intro u _
      have hsym : ∀ v, r (v - u) = r (u - v) := fun v => by
        have : v - u = -(u - v) := by ring
        rw [this]
        exact autoCorr_symm T₂ (u - v)
      simp_rw [hsym]
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      -- Use Ioo for exact symmetry under v ↦ u - v (endpoints have measure 0)
      have hIoo1 : ∫ v, (Ioc 0 u).indicator (fun v => r (u - v)) v =
          ∫ v, (Ioo 0 u).indicator (fun v => r (u - v)) v := by
        rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioo]
        exact integral_Ioc_eq_integral_Ioo
      have hIoo2 : ∫ a, (Ioc 0 u).indicator r a = ∫ a, (Ioo 0 u).indicator r a := by
        rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioo]
        exact integral_Ioc_eq_integral_Ioo
      rw [hIoo1, hIoo2]
      have heq : (Ioo 0 u).indicator (fun v => r (u - v)) =
          fun v => (Ioo 0 u).indicator r (u - v) := by
        ext v
        by_cases hv : v ∈ Ioo 0 u
        · have hv' : u - v ∈ Ioo 0 u := by
            simp only [mem_Ioo] at hv ⊢; constructor <;> linarith
          simp [hv, hv']
        · have hv' : u - v ∉ Ioo 0 u := by
            simp only [mem_Ioo] at hv ⊢; intro h; apply hv; constructor <;> linarith
          simp [hv, hv']
      rw [heq]
      exact MeasureTheory.integral_sub_left_eq_self (fun x => (Ioo 0 u).indicator r x) volume u
    -- Fubini on {(u, a) ∈ (0, T₁] × (0, T₁] : a ≤ u}
    have hfub_low : ∫ u in Ioc 0 T₁, ∫ a in Ioc 0 u, r a =
        ∫ a in Ioc 0 T₁, (T₁ - a) * r a := by
      let g : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then r p.2 else 0
      have hg_meas : Measurable g :=
        Measurable.ite (measurableSet_le measurable_snd measurable_fst)
          (hr_meas.comp measurable_snd) measurable_const
      have hg_int : Integrable g ((volume.restrict (Ioc 0 T₁)).prod (volume.restrict (Ioc 0 T₁))) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) hg_meas.aestronglyMeasurable ?_
        filter_upwards with p
        by_cases h : p.2 ≤ p.1
        · simp [g, h, Real.norm_of_nonneg (hr_nn p.2), hr_le1 p.2]
        · simp [g, h]
      have hL : ∫ u in Ioc 0 T₁, ∫ a in Ioc 0 u, r a =
          ∫ u in Ioc 0 T₁, ∫ a in Ioc 0 T₁, g (u, a) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        congr 1; ext a
        by_cases ha : a ∈ Ioc 0 T₁
        · by_cases hau : a ≤ u
          · have ha' : a ∈ Ioc 0 u := ⟨ha.1, hau⟩
            simp [g, ha, hau, ha']
          · have ha' : a ∉ Ioc 0 u := fun h => hau h.2
            simp [g, ha, hau, ha']
        · have ha' : a ∉ Ioc 0 u := fun h => ha ⟨h.1, le_trans h.2 hu.2⟩
          simp [g, ha, ha']
      have hR : ∫ a in Ioc 0 T₁, ∫ u in Ioc 0 T₁, g (u, a) =
          ∫ a in Ioc 0 T₁, (T₁ - a) * r a := by
        refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
        have heq : ∫ u in Ioc 0 T₁, g (u, a) = ∫ u in Icc a T₁, r a := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
          congr 1; ext u
          by_cases hu : u ∈ Ioc 0 T₁
          · by_cases hau : a ≤ u
            · have hu' : u ∈ Icc a T₁ := ⟨hau, hu.2⟩
              simp [g, hu, hau, hu']
            · have hu' : u ∉ Icc a T₁ := fun h => hau h.1
              simp [g, hu, hau, hu']
          · have hu' : u ∉ Icc a T₁ := fun h => hu ⟨lt_of_lt_of_le ha.1 h.1, h.2⟩
            simp [g, hu, hu']
        rw [heq]
        simp [Real.volume_Icc, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]
      rw [hL, MeasureTheory.integral_integral_swap hg_int, hR]
    -- Upper triangle integral equals lower triangle integral by u ↦ T₁ - u
    have hfub_up : ∫ u in Ioc 0 T₁, ∫ a in Ioc 0 (T₁ - u), r a =
        ∫ u in Ioc 0 T₁, ∫ a in Ioc 0 u, r a := by
      rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      have heq : (Ioo 0 T₁).indicator (fun u => ∫ a in Ioc 0 (T₁ - u), r a) =
          fun u => (Ioo 0 T₁).indicator (fun w => ∫ a in Ioc 0 w, r a) (T₁ - u) := by
        ext u
        by_cases hu : u ∈ Ioo 0 T₁
        · have hu' : T₁ - u ∈ Ioo 0 T₁ := by
            simp only [mem_Ioo] at hu ⊢; constructor <;> linarith
          simp [hu, hu']
        · have hu' : T₁ - u ∉ Ioo 0 T₁ := by
            simp only [mem_Ioo] at hu ⊢; intro h; apply hu; constructor <;> linarith
          simp [hu, hu']
      rw [heq]
      exact MeasureTheory.integral_sub_left_eq_self
        (fun w => (Ioo 0 T₁).indicator (fun w => ∫ a in Ioc 0 w, r a) w) volume T₁
    -- Combine
    have hsum_int : ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, r (v - u) =
        (∫ u in Ioc 0 T₁, ∫ a in Ioc 0 u, r a) +
        (∫ u in Ioc 0 T₁, ∫ a in Ioc 0 (T₁ - u), r a) := by
      have hcongr : ∫ u in Ioc 0 T₁, ∫ v in Ioc 0 T₁, r (v - u) =
          ∫ u in Ioc 0 T₁, ((∫ a in Ioc 0 u, r a) + (∫ a in Ioc 0 (T₁ - u), r a)) :=
        setIntegral_congr_fun measurableSet_Ioc fun u hu => by
          rw [hsplit u hu, hlower u hu, hupper u hu]
      rw [hcongr]
      have hint1 : IntegrableOn (fun u => ∫ a in Ioc 0 u, r a) (Ioc 0 T₁) volume := by
        refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T₁)) ?_ ?_
        · -- Measurability via g
          have heq : ∀ u ∈ Ioc 0 T₁, (∫ a in Ioc 0 u, r a) =
              ∫ a in Ioc 0 T₁, (if a ≤ u then r a else 0) := by
            intro u hu
            rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
            congr 1; ext a
            by_cases ha : a ∈ Ioc 0 T₁
            · by_cases hau : a ≤ u
              · simp [ha, hau, show a ∈ Ioc 0 u from ⟨ha.1, hau⟩]
              · simp [ha, hau, show a ∉ Ioc 0 u from fun h => hau h.2]
            · simp [ha, show a ∉ Ioc 0 u from fun h => ha ⟨h.1, le_trans h.2 hu.2⟩]
          have hm : Measurable (fun u => ∫ a in Ioc 0 T₁, (if a ≤ u then r a else 0)) :=
            (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
              (hr_meas.comp measurable_snd) measurable_const).stronglyMeasurable.integral_prod_right.measurable
          exact hm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
            fun u hu => (heq u hu).symm)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hnn : 0 ≤ ∫ a in Ioc 0 u, r a :=
            setIntegral_nonneg measurableSet_Ioc fun a _ => hr_nn a
          have hle : ∫ a in Ioc 0 u, r a ≤ ∫ _ in Ioc 0 u, (1 : ℝ) :=
            setIntegral_mono_on (hr_int_Ioc 0 u)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              (fun a _ => hr_le1 a)
          have h1 : ∫ _ in Ioc 0 u, (1 : ℝ) = u := by
            simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hu.1.le]
          rw [Real.norm_of_nonneg hnn]
          linarith [hu.2]
      have hint2 : IntegrableOn (fun u => ∫ a in Ioc 0 (T₁ - u), r a) (Ioc 0 T₁) volume := by
        refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T₁)) ?_ ?_
        · have heq : ∀ u ∈ Ioc 0 T₁, (∫ a in Ioc 0 (T₁ - u), r a) =
              ∫ a in Ioc 0 T₁, (if a ≤ T₁ - u then r a else 0) := by
            intro u hu
            rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
            congr 1; ext a
            by_cases ha : a ∈ Ioc 0 T₁
            · by_cases hau : a ≤ T₁ - u
              · simp [ha, hau, show a ∈ Ioc 0 (T₁ - u) from ⟨ha.1, hau⟩]
              · simp [ha, hau, show a ∉ Ioc 0 (T₁ - u) from fun h => hau h.2]
            · simp [ha, show a ∉ Ioc 0 (T₁ - u) from fun h => ha ⟨h.1, by linarith [h.2, hu.1]⟩]
          have hm : Measurable (fun u => ∫ a in Ioc 0 T₁, (if a ≤ T₁ - u then r a else 0)) :=
            (Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
              (hr_meas.comp measurable_snd) measurable_const).stronglyMeasurable.integral_prod_right.measurable
          exact hm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
            fun u hu => (heq u hu).symm)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hnn : 0 ≤ ∫ a in Ioc 0 (T₁ - u), r a :=
            setIntegral_nonneg measurableSet_Ioc fun a _ => hr_nn a
          have hle : ∫ a in Ioc 0 (T₁ - u), r a ≤ ∫ _ in Ioc 0 (T₁ - u), (1 : ℝ) :=
            setIntegral_mono_on (hr_int_Ioc 0 (T₁ - u))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              (fun a _ => hr_le1 a)
          have h1 : ∫ _ in Ioc 0 (T₁ - u), (1 : ℝ) = T₁ - u := by
            simp [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2)]
          rw [Real.norm_of_nonneg hnn]
          linarith [hu.1]
      exact integral_add hint1 hint2
    rw [hsum_int, hfub_up, hfub_low]
    have hfact : ∀ a, (T₁ - a) * r a = T₁ * ((1 - a / T₁) * r a) := fun a => by
      field_simp [hT₁.ne']
    simp_rw [hfact, integral_const_mul]
    ring
  -- Step E: Combine Cauchy–Schwarz, expansion, and d(a) = δ₂ - r(a)
  have hr_avg : δ₂ ^ 2 / (1 + T₁ / T₂) ≤
      (2 / T₁) * ∫ a in Ioc 0 T₁, (1 - a / T₁) * autoCorr S T₂ a := by
    rw [hh2_expand, hfejer_eq] at hcs
    have hL : (δ₂ * T₂) ^ 2 / (T₂ + T₁) = T₂ * (δ₂ ^ 2 / (1 + T₁ / T₂)) := by
      field_simp [hT₂.ne', hTsum.ne']
    have hR : (T₂ / T₁ ^ 2) * (2 * T₁ * ∫ a in Ioc 0 T₁, (1 - a / T₁) * autoCorr S T₂ a) =
        T₂ * ((2 / T₁) * ∫ a in Ioc 0 T₁, (1 - a / T₁) * autoCorr S T₂ a) := by
      field_simp [hT₁.ne', hT₂.ne']
    rw [hL, hR] at hcs
    exact le_of_mul_le_mul_left hcs hT₂
  have hw_int : (2 / T₁) * ∫ a in Ioc 0 T₁, (1 - a / T₁) = 1 := by
    have h1 : ∫ a in Ioc 0 T₁, (1 - a / T₁) = T₁ / 2 := by
      rw [← intervalIntegral.integral_of_le hT₁.le]
      have hsub : ∫ a in (0 : ℝ)..T₁, (1 - a / T₁) =
          (∫ _ in (0 : ℝ)..T₁, (1 : ℝ)) - ∫ a in (0 : ℝ)..T₁, a / T₁ :=
        intervalIntegral.integral_sub intervalIntegrable_const
          ((continuous_id.div_const T₁).intervalIntegrable 0 T₁)
      rw [hsub, intervalIntegral.integral_const, intervalIntegral.integral_div,
          integral_id]
      field_simp [hT₁.ne']
      ring
    rw [h1]
    field_simp [hT₁.ne']
  have hd_split : (2 / T₁) * ∫ a in Ioc 0 T₁, (1 - a / T₁) * shiftDist S T₂ a =
      δ₂ - (2 / T₁) * ∫ a in Ioc 0 T₁, (1 - a / T₁) * autoCorr S T₂ a := by
    have hpt : ∀ a, (1 - a / T₁) * shiftDist S T₂ a =
        δ₂ * (1 - a / T₁) - (1 - a / T₁) * autoCorr S T₂ a := fun a => by
      simp only [shiftDist, δ₂]; ring
    simp_rw [hpt]
    have hint1 : IntegrableOn (fun a => δ₂ * (1 - a / T₁)) (Ioc 0 T₁) volume := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := δ₂))
        (measurable_const.mul (measurable_const.sub (measurable_id.div_const T₁))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have h1 : 0 ≤ 1 - a / T₁ := sub_nonneg.mpr ((div_le_one hT₁).mpr ha.2)
      have h2 : 1 - a / T₁ ≤ 1 := by linarith [div_pos ha.1 hT₁]
      rw [Real.norm_of_nonneg (mul_nonneg hδ₂_nn h1)]
      nlinarith
    have hint2 : IntegrableOn (fun a => (1 - a / T₁) * autoCorr S T₂ a) (Ioc 0 T₁) volume := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
        ((measurable_const.sub (measurable_id.div_const T₁)).mul
          (autoCorr_measurable hSm T₂)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have h1 : 0 ≤ 1 - a / T₁ := sub_nonneg.mpr ((div_le_one hT₁).mpr ha.2)
      have h2 : 1 - a / T₁ ≤ 1 := by linarith [div_pos ha.1 hT₁]
      rw [Real.norm_of_nonneg (mul_nonneg h1 (autoCorr_nonneg S hT₂ a))]
      nlinarith [autoCorr_nonneg S hT₂ a, autoCorr_le_one hSm hT₂ a]
    rw [integral_sub hint1 hint2, integral_const_mul]
    have hmul : (2 / T₁) * (δ₂ * ∫ a in Ioc 0 T₁, (1 - a / T₁)) = δ₂ := by
      calc
        (2 / T₁) * (δ₂ * ∫ a in Ioc 0 T₁, (1 - a / T₁))
            = δ₂ * ((2 / T₁) * ∫ a in Ioc 0 T₁, (1 - a / T₁)) := by ring
        _ = δ₂ * 1 := by rw [hw_int]
        _ = δ₂ := mul_one _
    linarith
  -- Final algebra: δ₂ - δ₂^2 / (1 + T₁/T₂) ≤ δ₂(1 - δ₂) + T₁/T₂
  have hfinal : δ₂ - δ₂ ^ 2 / (1 + T₁ / T₂) ≤ δ₂ * (1 - δ₂) + T₁ / T₂ := by
    have hpos : 0 < 1 + T₁ / T₂ := by positivity
    have hdiff : δ₂ - δ₂ ^ 2 / (1 + T₁ / T₂) - δ₂ * (1 - δ₂) =
        δ₂ ^ 2 * (T₁ / T₂) / (1 + T₁ / T₂) := by
      field_simp [hpos.ne']
      ring
    have hle1 : δ₂ ^ 2 * (T₁ / T₂) / (1 + T₁ / T₂) ≤ T₁ / T₂ := by
      rw [div_le_iff₀ hpos]
      have hδ₂sq : δ₂ ^ 2 ≤ 1 := by nlinarith
      have hq : 0 ≤ T₁ / T₂ := div_nonneg hT₁.le hT₂.le
      nlinarith
    linarith
  linarith

/-! ## Step 4: Uniform Pointwise Lower Bound `shiftDist S T₂ a ≥ c` on `S ∩ (0, T₁]` -/

/-- For every `a ∈ S ∩ (0, T₁]` when `δ₂ ≥ 31 / 50`, `continuous_freiman_diff` on
`B_a = S ∩ (S - a) ∩ (0, T₂]` gives `r(a) ≤ (2 / 3) (1 - δ₂) + (18 T₁ + 4) / T₂`, hence
`d(a) ≥ (5 δ₂ - 2) / 3 - (18 T₁ + 4) / T₂`. -/
lemma shiftDist_ge_of_mem_S {S : Set ℝ} (hSm : MeasurableSet S) (hSpos : S ⊆ Ioi 0)
    (hK4 : IsK4Free S) {T₁ T₂ a : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hδ₂_ge : 31 / 50 ≤ (volume (S ∩ Ioc 0 T₂)).toReal / T₂)
    (ha : a ∈ S ∩ Ioc 0 T₁) :
    (5 * ((volume (S ∩ Ioc 0 T₂)).toReal / T₂) - 2) / 3 - (18 * T₁ + 4) / T₂ ≤
      shiftDist S T₂ a := by
  set δ₂ : ℝ := (volume (S ∩ Ioc 0 T₂)).toReal / T₂
  have hvolS : δ₂ * T₂ = (volume (S ∩ Ioc 0 T₂)).toReal := div_mul_cancel₀ _ hT₂.ne'
  set B : Set ℝ := S ∩ ((fun x => x + a) ⁻¹' S) ∩ Ioc 0 T₂
  have hBm : MeasurableSet B :=
    (hSm.inter (hSm.preimage (measurable_id.add_const a))).inter measurableSet_Ioc
  have hBfin : volume B ≠ ⊤ :=
    (measure_mono (fun x hx => hx.2)).trans_lt measure_Ioc_lt_top |>.ne
  -- λ(B) ≥ autoCorr S T₂ a * T₂
  have hBvol : autoCorr S T₂ a * T₂ ≤ (volume B).toReal := by
    have heq : autoCorr S T₂ a * T₂ = ∫ x, fTrunc S T₂ x * fTrunc S T₂ (x + a) :=
      div_mul_cancel₀ _ hT₂.ne'
    rw [heq]
    have hpt : ∀ x, fTrunc S T₂ x * fTrunc S T₂ (x + a) ≤ ind B x := by
      intro x
      by_cases h1 : x ∈ S ∩ Ioc 0 T₂ <;> by_cases h2 : x + a ∈ S ∩ Ioc 0 T₂
      · have hxB : x ∈ B := ⟨⟨h1.1, h2.1⟩, h1.2⟩
        simp [fTrunc, ind, h1, h2, hxB]
      · have h0 : fTrunc S T₂ x * fTrunc S T₂ (x + a) = 0 := by simp [fTrunc, ind, h1, h2]
        rw [h0]; exact ind_nonneg'' B x
      · have h0 : fTrunc S T₂ x * fTrunc S T₂ (x + a) = 0 := by simp [fTrunc, ind, h1, h2]
        rw [h0]; exact ind_nonneg'' B x
      · have h0 : fTrunc S T₂ x * fTrunc S T₂ (x + a) = 0 := by simp [fTrunc, ind, h1, h2]
        rw [h0]; exact ind_nonneg'' B x
    have hBint : Integrable (ind B) volume :=
      (integrable_indicator_iff hBm).mpr (integrableOn_const (hs := (lt_top_iff_ne_top.mpr hBfin).ne))
    have hle := integral_mono (integrable_fTrunc_mul_shift hSm T₂ a) hBint hpt
    have hBind : ∫ x, ind B x = (volume B).toReal := by
      unfold ind; rw [integral_indicator hBm]; simp [Measure.real]
    linarith
  -- It suffices to show autoCorr S T₂ a ≤ (2/3)*(1 - δ₂) + (18*T₁ + 4) / T₂
  suffices hr_le : autoCorr S T₂ a ≤ 2 / 3 * (1 - δ₂) + (18 * T₁ + 4) / T₂ by
    unfold shiftDist
    linarith
  -- Inner regularity: pick compact K ⊆ B with λ(B \ K) ≤ 1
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
  by_cases hKpos : 0 < (volume K).toReal
  · have hKne : K.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hKpos
    rcases hKc.exists_isMinOn hKne continuousOn_id with ⟨b₁, hb₁K, hb₁_min⟩
    rcases hKc.exists_isMaxOn hKne continuousOn_id with ⟨b₂, hb₂K, hb₂_max⟩
    have hKIcc : K ⊆ Icc b₁ b₂ := fun x hx => ⟨hb₁_min hx, hb₂_max hx⟩
    have h0b₁ : 0 ≤ b₁ := (hKB hb₁K).2.1.le
    have hb₁b₂ : b₁ ≤ b₂ := hb₁_min hb₂K
    have hb₂T₂ : b₂ ≤ T₂ := (hKB hb₂K).2.2
    set L : ℝ := b₂ - b₁
    have hLpos : 0 < L := by
      have hle : (volume K).toReal ≤ L := by
        have hm := ENNReal.toReal_mono (measure_Icc_lt_top (μ := volume)).ne (measure_mono hKIcc)
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb₁b₂)] at hm
        exact hm
      linarith
    have hL_ge : 6 * (volume (S ∩ Ioc 0 T₂)).toReal - 3 * T₂ - 3 - 18 * a ≤ L := by
      have h := diameter_lower_bound hSm hSpos hK4 ha.1 h0b₁ hb₁b₂ hb₂T₂ hKIcc hBK_real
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
        · intro hz; exact ⟨z + b₁, hz, by ring⟩
      rw [heq]
      exact measure_preimage_add_right volume b₁ K
    have hK'pos : 0 < (volume K').toReal := by rwa [hK'vol]
    have hfreiman := continuous_freiman_diff hLpos hK'c hK'sub h0K' hLK' hK'pos
    rw [hK'vol] at hfreiman
    set Dpos : Set ℝ := (K' - K') ∩ Ioc 0 L
    have hDpos_sub : Dpos ⊆ Ioc 0 T₂ := fun d hd => ⟨hd.2.1, le_trans hd.2.2 (by linarith)⟩
    have hDpos_disj : Disjoint (S ∩ Ioc 0 T₂) Dpos := by
      rw [Set.disjoint_left]
      intro d hdS hdD
      rcases hdD.1 with ⟨u, ⟨x, hxK, rfl⟩, v, ⟨y, hyK, rfl⟩, hduv⟩
      have hd_eq : d = x - y := by linarith
      have hyx : y < x := by linarith [hdD.2.1]
      exact diff_not_mem_of_k4free hSpos hK4 ha.1 (hKB hyK).1.1 (hKB hyK).1.2
        (hKB hxK).1.1 (hKB hxK).1.2 hyx (hd_eq ▸ hdS.1)
    have hDpos_m : MeasurableSet Dpos := by
      have hD'c : IsCompact (K' - K') := by
        have heq : K' - K' = (fun p : ℝ × ℝ => p.1 - p.2) '' (K' ×ˢ K') := by
          ext z
          simp only [Set.mem_sub, mem_image, mem_prod, Prod.exists]
          constructor
          · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
          · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
        rw [heq]
        exact (hK'c.prod hK'c).image (continuous_fst.sub continuous_snd)
      exact hD'c.measurableSet.inter measurableSet_Ioc
    have hdisj_sum : (volume (S ∩ Ioc 0 T₂)).toReal + (volume Dpos).toReal ≤ T₂ := by
      have hle : volume (S ∩ Ioc 0 T₂) + volume Dpos ≤ volume (Ioc 0 T₂) := by
        rw [← measure_union hDpos_disj hDpos_m]
        exact measure_mono (union_subset inter_subset_right hDpos_sub)
      have hSfin : volume (S ∩ Ioc 0 T₂) ≠ ⊤ :=
        (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
      have hDfin : volume Dpos ≠ ⊤ :=
        (measure_mono hDpos_sub).trans_lt measure_Ioc_lt_top |>.ne
      have hreal := ENNReal.toReal_mono measure_Ioc_lt_top.ne hle
      rw [ENNReal.toReal_add hSfin hDfin, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T₂ - 0)] at hreal
      linarith
    have haT₁ : a ≤ T₁ := ha.2.2
    have hK_le : (volume K).toReal ≤ 2 / 3 * (1 - δ₂) * T₂ + 18 * T₁ + 3 := by
      rcases min_cases ((L + (volume K).toReal) / 2) (3 / 2 * (volume K).toReal) with
        ⟨hmin_eq, _⟩ | ⟨hmin_eq, _⟩
      · rw [hmin_eq] at hfreiman
        -- Branch 1: (volume K).toReal ≤ (5 - 8 δ₂) T₂ + 18 T₁ + 3 ≤ (2/3)(1 - δ₂) T₂ + 18 T₁ + 3
        -- since 5 - 8 δ₂ ≤ (2/3)(1 - δ₂) ⟺ 13/22 ≤ δ₂ (which holds for δ₂ ≥ 31/50)
        nlinarith
      · rw [hmin_eq] at hfreiman
        -- Branch 2: (3/2) λ(K) ≤ (1 - δ₂) T₂
        linarith
    have hmul : autoCorr S T₂ a * T₂ ≤ (2 / 3 * (1 - δ₂) + (18 * T₁ + 4) / T₂) * T₂ := by
      have : (2 / 3 * (1 - δ₂) + (18 * T₁ + 4) / T₂) * T₂ =
          2 / 3 * (1 - δ₂) * T₂ + 18 * T₁ + 4 := by
        field_simp [hT₂.ne']
        ring
      linarith
    exact le_of_mul_le_mul_right hmul hT₂
  · push Not at hKpos
    have hK0 : (volume K).toReal = 0 := le_antisymm hKpos ENNReal.toReal_nonneg
    have hδ₂_le1 : δ₂ ≤ 1 := by
      rw [div_le_one hT₂]
      have hlt : volume (Ioc 0 T₂) < ⊤ := measure_Ioc_lt_top
      have hm := ENNReal.toReal_mono hlt.ne (measure_mono (inter_subset_right (s := S) (t := Ioc 0 T₂)))
      rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ T₂ - 0), sub_zero] at hm
    have hmul : autoCorr S T₂ a * T₂ ≤ (2 / 3 * (1 - δ₂) + (18 * T₁ + 4) / T₂) * T₂ := by
      have : (2 / 3 * (1 - δ₂) + (18 * T₁ + 4) / T₂) * T₂ =
          2 / 3 * (1 - δ₂) * T₂ + 18 * T₁ + 4 := by
        field_simp [hT₂.ne']
        ring
      nlinarith
    exact le_of_mul_le_mul_right hmul hT₂

/-! ## Step 5: Integration by Parts & Dyadic Recurrence on `(0, T₁]` -/

/-- Integration by parts on `(0, T₁]`:
`∫ a in Ioc 0 T₁, (1 - a / T₁) * ind A a = (1 / T₁) * ∫ t in Ioc 0 T₁, (volume (A ∩ Ioc 0 t)).toReal`. -/
private lemma integral_weight_ind_eq {A : Set ℝ} (hAm : MeasurableSet A) {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∫ a in Ioc 0 T₁, (1 - a / T₁) * ind A a =
      (1 / T₁) * ∫ t in Ioc 0 T₁, (volume (A ∩ Ioc 0 t)).toReal := by
  let g : ℝ → ℝ → ℝ := fun a t => if a ≤ t then ind A a else 0
  have hg_meas : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      ((measurable_ind'' hAm).comp measurable_fst) measurable_const
  have hg_int : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc 0 T₁)).prod (volume.restrict (Ioc 0 T₁))) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hg_meas.aestronglyMeasurable ?_
    filter_upwards with p
    by_cases h : p.1 ≤ p.2
    · simp [Function.uncurry, g, h, Real.norm_of_nonneg (ind_nonneg'' A p.1), ind_le_one'' A p.1]
    · simp [Function.uncurry, g, h]
  have hL : ∫ a in Ioc 0 T₁, ∫ t in Ioc 0 T₁, g a t =
      T₁ * ∫ a in Ioc 0 T₁, (1 - a / T₁) * ind A a := by
    have hcongr : ∫ a in Ioc 0 T₁, ∫ t in Ioc 0 T₁, g a t =
        ∫ a in Ioc 0 T₁, (T₁ - a) * ind A a := by
      refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
      have heq : ∫ t in Ioc 0 T₁, g a t = ∫ _ in Icc a T₁, ind A a := by
        rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
        congr 1; ext t
        by_cases ht : t ∈ Ioc 0 T₁
        · by_cases hat : a ≤ t
          · simp [g, ht, hat, show t ∈ Icc a T₁ from ⟨hat, ht.2⟩]
          · simp [g, ht, hat, show t ∉ Icc a T₁ from fun h => hat h.1]
        · simp [g, ht, show t ∉ Icc a T₁ from fun h => ht ⟨lt_of_lt_of_le ha.1 h.1, h.2⟩]
      rw [heq]
      simp [Real.volume_Icc, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]
    rw [hcongr, ← integral_const_mul]
    congr 1; ext a
    field_simp [hT₁.ne']
  have hR : ∫ t in Ioc 0 T₁, ∫ a in Ioc 0 T₁, g a t =
      ∫ t in Ioc 0 T₁, (volume (A ∩ Ioc 0 t)).toReal := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← integral_ind_Ioc_eq_vol'' hAm 0 t]
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext a
    by_cases ha : a ∈ Ioc 0 T₁
    · by_cases hat : a ≤ t
      · simp [g, ha, hat, show a ∈ Ioc 0 t from ⟨ha.1, hat⟩]
      · simp [g, ha, hat, show a ∉ Ioc 0 t from fun h => hat h.2]
    · simp [g, ha, show a ∉ Ioc 0 t from fun h => ha ⟨h.1, le_trans h.2 ht.2⟩]
  have hswap := MeasureTheory.integral_integral_swap hg_int
  rw [hL, hR] at hswap
  have hdiv : ∫ a in Ioc 0 T₁, (1 - a / T₁) * ind A a =
      (∫ t in Ioc 0 T₁, (volume (A ∩ Ioc 0 t)).toReal) / T₁ := by
    rw [← hswap, mul_div_cancel_left₀ _ hT₁.ne']
  rw [hdiv, one_div, div_eq_inv_mul]

private lemma integrableOn_cumVol {A : Set ℝ} {T₁ : ℝ} (_hT₁ : 0 < T₁) :
    IntegrableOn (fun t => (volume (A ∩ Ioc 0 t)).toReal) (Ioc 0 T₁) volume := by
  have hmono : Monotone (fun t : ℝ => (volume (A ∩ Ioc 0 t)).toReal) := by
    intro t₁ t₂ hle
    have hfin : volume (A ∩ Ioc 0 t₂) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
    exact ENNReal.toReal_mono hfin (measure_mono (inter_subset_inter_right A (Ioc_subset_Ioc_right hle)))
  refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T₁))
    hmono.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hlt : volume (Ioc 0 t) < ⊤ := measure_Ioc_lt_top
  have hm := ENNReal.toReal_mono hlt.ne (measure_mono (inter_subset_right (s := A) (t := Ioc 0 t)))
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.1] : 0 ≤ t - 0), sub_zero] at hm
  linarith [ht.2]

/-- Dyadic recurrence step: if `A, B ⊆ Ioc 0 T₁` are measurable and `x + y ∈ B` for all
`x, y ∈ A` with `x + y ≤ T₁`, then
`∫ t in Ioc 0 T₁, F_A(t) ≤ (1 / 4) * ∫ u in Ioc 0 T₁, F_B(u) + (T₁ / 2) * λ(A)`. -/
private lemma int_cumVol_dyadic_step {A B : Set ℝ} {T₁ : ℝ} (hAm : MeasurableSet A)
    (hAsub : A ⊆ Ioc 0 T₁) (_hBsub : B ⊆ Ioc 0 T₁) (hT₁ : 0 < T₁)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ≤ T₁ → x + y ∈ B) :
    ∫ t in Ioc 0 T₁, (volume (A ∩ Ioc 0 t)).toReal ≤
      (1 / 4) * (∫ u in Ioc 0 T₁, (volume (B ∩ Ioc 0 u)).toReal) +
        (T₁ / 2) * (volume A).toReal := by
  have hintA := integrableOn_cumVol (A := A) hT₁
  have hintB := integrableOn_cumVol (A := B) hT₁
  have hsplit : ∫ t in Ioc 0 T₁, (volume (A ∩ Ioc 0 t)).toReal =
      (∫ t in Ioc 0 (T₁ / 2), (volume (A ∩ Ioc 0 t)).toReal) +
      (∫ t in Ioc (T₁ / 2) T₁, (volume (A ∩ Ioc 0 t)).toReal) := by
    have hunion : Ioc 0 T₁ = Ioc 0 (T₁ / 2) ∪ Ioc (T₁ / 2) T₁ :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    rw [hunion]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hintA.mono_set (Ioc_subset_Ioc_right (by linarith)))
      (hintA.mono_set (Ioc_subset_Ioc_left (by linarith)))
  -- Part 1: on (0, T₁/2], F_A(t) ≤ (1/2) * F_B(2*t) by 1D Brunn–Minkowski
  have hpart1 : ∫ t in Ioc 0 (T₁ / 2), (volume (A ∩ Ioc 0 t)).toReal ≤
      (1 / 4) * ∫ u in Ioc 0 T₁, (volume (B ∩ Ioc 0 u)).toReal := by
    have hpt : ∀ t ∈ Ioc 0 (T₁ / 2),
        (volume (A ∩ Ioc 0 t)).toReal ≤ (1 / 2) * (volume (B ∩ Ioc 0 (2 * t))).toReal := by
      intro t ht
      have hAfin : volume (A ∩ Ioc 0 t) ≠ ⊤ :=
        (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
      have hBfin : volume (B ∩ Ioc 0 (2 * t)) ≠ ⊤ :=
        (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
      have hbm := measure_add_self_le (hAm.inter measurableSet_Ioc) hAfin hBfin
        (fun x hx y hy => ⟨hadd x hx.1 y hy.1 (by linarith [hx.2.2, hy.2.2, ht.2]),
          by linarith [hx.2.1, hy.2.1], by linarith [hx.2.2, hy.2.2]⟩)
      linarith
    have hmonoB : Monotone (fun t : ℝ => (volume (B ∩ Ioc 0 (2 * t))).toReal) := by
      intro t₁ t₂ hle
      have hfin : volume (B ∩ Ioc 0 (2 * t₂)) ≠ ⊤ :=
        (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
      exact ENNReal.toReal_mono hfin
        (measure_mono (inter_subset_inter_right B (Ioc_subset_Ioc_right (by linarith))))
    have hintB2 : IntegrableOn (fun t => (1 / 2) * (volume (B ∩ Ioc 0 (2 * t))).toReal)
        (Ioc 0 (T₁ / 2)) volume := by
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T₁))
        (measurable_const.mul hmonoB.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
      have hlt : volume (Ioc 0 (2 * t)) < ⊤ := measure_Ioc_lt_top
      have hm := ENNReal.toReal_mono hlt.ne
        (measure_mono (inter_subset_right (s := B) (t := Ioc 0 (2 * t))))
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.1] : 0 ≤ 2 * t - 0), sub_zero] at hm
      linarith [ht.2]
    have hle := setIntegral_mono_on (hintA.mono_set (Ioc_subset_Ioc_right (by linarith)))
      hintB2 measurableSet_Ioc hpt
    rw [integral_const_mul] at hle
    -- Change of variables u = 2 * t: ∫ t in Ioc 0 (T₁/2), g(2*t) = (1/2) ∫ u in Ioc 0 T₁, g(u)
    have hcov : ∫ t in Ioc 0 (T₁ / 2), (volume (B ∩ Ioc 0 (2 * t))).toReal =
        (1 / 2) * ∫ u in Ioc 0 T₁, (volume (B ∩ Ioc 0 u)).toReal := by
      rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T₁ / 2),
          ← intervalIntegral.integral_of_le hT₁.le]
      have hmul := intervalIntegral.mul_integral_comp_mul_left
        (f := fun u => (volume (B ∩ Ioc 0 u)).toReal) (a := (0 : ℝ)) (b := T₁ / 2) (c := (2 : ℝ))
      have h20 : (2 : ℝ) * 0 = 0 := by ring
      have h2T : (2 : ℝ) * (T₁ / 2) = T₁ := by ring
      rw [h20, h2T] at hmul
      linarith
    rw [hcov] at hle
    linarith
  -- Part 2: on (T₁/2, T₁], F_A(t) ≤ λ(A)
  have hpart2 : ∫ t in Ioc (T₁ / 2) T₁, (volume (A ∩ Ioc 0 t)).toReal ≤
      (T₁ / 2) * (volume A).toReal := by
    have hAfin : volume A ≠ ⊤ := (measure_mono hAsub).trans_lt measure_Ioc_lt_top |>.ne
    have hle : ∫ t in Ioc (T₁ / 2) T₁, (volume (A ∩ Ioc 0 t)).toReal ≤
        ∫ _ in Ioc (T₁ / 2) T₁, (volume A).toReal :=
      setIntegral_mono_on (hintA.mono_set (Ioc_subset_Ioc_left (by linarith)))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        (fun t _ => ENNReal.toReal_mono hAfin (measure_mono inter_subset_left))
    have hc : ∫ _ in Ioc (T₁ / 2) T₁, (volume A).toReal = (T₁ / 2) * (volume A).toReal := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T₁ - T₁ / 2)]
      ring
    linarith
  linarith

/-- Base integral bound for `E = Ioc 0 T₁ \ S` when `volume(S ∩ (0, T₁]) ≥ (31 / 50) * T₁`:
`∫ t in Ioc 0 T₁, (volume (E ∩ Ioc 0 t)).toReal ≤ (2117 / 10000) * T₁^2 + 2 * a₀ * T₁`. -/
private lemma int_cumVol_E_le {S : Set ℝ} (hSm : MeasurableSet S) (hSpos : S ⊆ Ioi 0)
    (hK4 : IsK4Free S) {a₀ T₁ : ℝ} (ha₀ : a₀ ∈ S) (hT₁ : 0 < T₁)
    (hδ₁ : 31 / 50 * T₁ ≤ (volume (S ∩ Ioc 0 T₁)).toReal) :
    ∫ t in Ioc 0 T₁, (volume ((Ioc 0 T₁ \ S) ∩ Ioc 0 t)).toReal ≤
      2117 / 10000 * T₁ ^ 2 + 2 * a₀ * T₁ := by
  set E : Set ℝ := Ioc 0 T₁ \ S
  have hEm : MeasurableSet E := measurableSet_Ioc.diff hSm
  have hE_vol : (volume E).toReal ≤ 19 / 50 * T₁ := by
    have hunion : (S ∩ Ioc 0 T₁) ∪ E = Ioc 0 T₁ := by
      ext x
      simp only [E, mem_union, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : x ∈ S <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨h, hx⟩]
    have hdisj : Disjoint (S ∩ Ioc 0 T₁) E := by
      rw [Set.disjoint_left]; intro x hxS hxE; exact hxE.2 hxS.1
    have hsum : volume (S ∩ Ioc 0 T₁) + volume E = volume (Ioc 0 T₁) := by
      rw [← measure_union hdisj hEm, hunion]
    have hSfin : volume (S ∩ Ioc 0 T₁) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
    have hEfin : volume E ≠ ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_Ioc_lt_top |>.ne
    have hreal : (volume (S ∩ Ioc 0 T₁)).toReal + (volume E).toReal = T₁ := by
      rw [← ENNReal.toReal_add hSfin hEfin, hsum, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T₁ - 0), sub_zero]
    linarith
  have hintE := integrableOn_cumVol (A := E) hT₁
  set t₀ : ℝ := 7 / 100 * T₁ with ht₀_def
  have ht₀_nn : 0 ≤ t₀ := by rw [ht₀_def]; positivity
  have ht₀_le : t₀ ≤ T₁ := by rw [ht₀_def]; linarith
  have hsplit : ∫ t in Ioc 0 T₁, (volume (E ∩ Ioc 0 t)).toReal =
      (∫ t in Ioc 0 t₀, (volume (E ∩ Ioc 0 t)).toReal) +
      (∫ t in Ioc t₀ T₁, (volume (E ∩ Ioc 0 t)).toReal) := by
    have hunion : Ioc 0 T₁ = Ioc 0 t₀ ∪ Ioc t₀ T₁ :=
      (Ioc_union_Ioc_eq_Ioc ht₀_nn ht₀_le).symm
    rw [hunion]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hintE.mono_set (Ioc_subset_Ioc_right ht₀_le))
      (hintE.mono_set (Ioc_subset_Ioc_left ht₀_nn))
  -- Part 1: on (0, t₀], F_E(t) ≤ t
  have hpart1 : ∫ t in Ioc 0 t₀, (volume (E ∩ Ioc 0 t)).toReal ≤ 49 / 20000 * T₁ ^ 2 := by
    have hle : ∫ t in Ioc 0 t₀, (volume (E ∩ Ioc 0 t)).toReal ≤ ∫ t in Ioc 0 t₀, t := by
      refine setIntegral_mono_on (hintE.mono_set (Ioc_subset_Ioc_right ht₀_le))
        (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
      have hlt : volume (Ioc 0 t) < ⊤ := measure_Ioc_lt_top
      have hm := ENNReal.toReal_mono hlt.ne
        (measure_mono (inter_subset_right (s := E) (t := Ioc 0 t)))
      rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ht.1] : 0 ≤ t - 0), sub_zero] at hm
    have hid : ∫ t in Ioc 0 t₀, t = t₀ ^ 2 / 2 := by
      rw [← intervalIntegral.integral_of_le ht₀_nn, integral_id]
      ring
    rw [hid] at hle
    have : t₀ ^ 2 / 2 = 49 / 20000 * T₁ ^ 2 := by simp only [t₀]; ring
    linarith
  -- Part 2: on (t₀, T₁], F_E(t) ≤ (7/150) * T₁ + t / 3 + 2 * a₀
  have hpart2 : ∫ t in Ioc t₀ T₁, (volume (E ∩ Ioc 0 t)).toReal ≤
      (2117 / 10000 - 49 / 20000) * T₁ ^ 2 + 2 * a₀ * T₁ := by
    have hpt : ∀ t ∈ Ioc t₀ T₁,
        (volume (E ∩ Ioc 0 t)).toReal ≤ 7 / 150 * T₁ + t / 3 + 2 * a₀ := by
      intro t ht
      have hdisj : Disjoint (E ∩ Ioc 0 t) (E ∩ Ioc t T₁) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2.2, hx2.2.1]
      have hunion : (E ∩ Ioc 0 t) ∪ (E ∩ Ioc t T₁) = E := by
        ext x
        simp only [mem_union, mem_inter_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          by_cases hxt : x ≤ t
          · exact Or.inl ⟨hx, hx.1.1, hxt⟩
          · exact Or.inr ⟨hx, lt_of_not_ge hxt, hx.1.2⟩
      have hsum : volume (E ∩ Ioc 0 t) + volume (E ∩ Ioc t T₁) = volume E := by
        rw [← measure_union hdisj (hEm.inter measurableSet_Ioc), hunion]
      have hfin1 : volume (E ∩ Ioc 0 t) ≠ ⊤ :=
        (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
      have hfin2 : volume (E ∩ Ioc t T₁) ≠ ⊤ :=
        (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
      have hreal : (volume (E ∩ Ioc 0 t)).toReal + (volume (E ∩ Ioc t T₁)).toReal =
          (volume E).toReal := by
        rw [← ENNReal.toReal_add hfin1 hfin2, hsum]
      -- Lower bound on volume (E ∩ Ioc t T₁) from 2/3 bound on S ∩ Ioc t T₁
      have hS_tail : (volume (S ∩ Ioc t T₁)).toReal ≤ 2 / 3 * (T₁ - t) + 2 * a₀ := by
        rw [← integral_ind_Ioc_eq_vol'' hSm t T₁]
        have h := integral_ind_Ioc_le_two_thirds hSm hSpos hK4 ha₀ t (L := T₁ - t)
          (sub_nonneg.mpr ht.2)
        rwa [add_sub_cancel] at h
      have hE_tail : (T₁ - t) - (volume (S ∩ Ioc t T₁)).toReal = (volume (E ∩ Ioc t T₁)).toReal := by
        have hu : (S ∩ Ioc t T₁) ∪ (E ∩ Ioc t T₁) = Ioc t T₁ := by
          ext x
          simp only [E, mem_union, mem_inter_iff, Set.mem_sdiff]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h
            by_cases hx : x ∈ S
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨⟨⟨lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ t₀) (lt_trans ht.1 h.1), h.2⟩, hx⟩, h⟩
        have hd : Disjoint (S ∩ Ioc t T₁) (E ∩ Ioc t T₁) := by
          rw [Set.disjoint_left]; intro x hxS hxE; exact hxE.1.2 hxS.1
        have hs : volume (S ∩ Ioc t T₁) + volume (E ∩ Ioc t T₁) = volume (Ioc t T₁) := by
          rw [← measure_union hd (hEm.inter measurableSet_Ioc), hu]
        have hSfin : volume (S ∩ Ioc t T₁) ≠ ⊤ :=
          (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
        have hr : (volume (S ∩ Ioc t T₁)).toReal + (volume (E ∩ Ioc t T₁)).toReal = T₁ - t := by
          rw [← ENNReal.toReal_add hSfin hfin2, hs, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
        linarith
      linarith
    have hint_rhs : IntegrableOn (fun t => 7 / 150 * T₁ + t / 3 + 2 * a₀) (Ioc t₀ T₁) volume :=
      (((continuous_const.add (continuous_id.div_const 3)).add
        continuous_const).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hle := setIntegral_mono_on (hintE.mono_set (Ioc_subset_Ioc_left ht₀_nn))
      hint_rhs measurableSet_Ioc hpt
    have heval : ∫ t in Ioc t₀ T₁, (7 / 150 * T₁ + t / 3 + 2 * a₀) =
        (2117 / 10000 - 49 / 20000) * T₁ ^ 2 + 2 * a₀ * (93 / 100 * T₁) := by
      rw [← intervalIntegral.integral_of_le ht₀_le]
      have hi1 : IntervalIntegrable (fun x : ℝ => 7 / 150 * T₁ + x / 3) volume t₀ T₁ :=
        (continuous_const.add (continuous_id.div_const 3)).intervalIntegrable t₀ T₁
      have hi2 : IntervalIntegrable (fun x : ℝ => x / 3) volume t₀ T₁ :=
        (continuous_id.div_const 3).intervalIntegrable t₀ T₁
      rw [intervalIntegral.integral_add hi1 intervalIntegrable_const,
          intervalIntegral.integral_add intervalIntegrable_const hi2,
          intervalIntegral.integral_const, intervalIntegral.integral_const,
          intervalIntegral.integral_div, integral_id]
      simp only [t₀, smul_eq_mul]
      ring
    have ha₀_pos : 0 < a₀ := hSpos ha₀
    rw [heval] at hle
    nlinarith
  linarith

/-! ## Step 6: Main Theorems (`31 / 50 = 0.62` and `19 / 50 = 0.38`) -/

private lemma dyadic_final_contradiction {T₁ T₂ a₀ c S₁ S₂ S₄ S₈ V₂ V₄ V₈ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (ha₀ : 0 < a₀)
    (hT₁_big : 100000 * a₀ + 1 < T₁) (hT₂_big : 1000000 * (18 * T₁ + 4) + 1 < T₂)
    (hc_def : c = 11 / 30 - (18 * T₁ + 4) / T₂)
    (hV₂ : V₂ ≤ 19 / 75 * T₁ + 3 * a₀)
    (hV₄ : V₄ ≤ 38 / 225 * T₁ + 3 * a₀)
    (hV₈ : V₈ ≤ 43 / 360 * T₁ + 9 / 2 * a₀)
    (hF₁ : S₁ ≤ 2117 / 10000 * T₁ ^ 2 + 2 * a₀ * T₁)
    (hF₂ : S₂ ≤ 1 / 4 * S₁ + T₁ / 2 * V₂)
    (hF₄ : S₄ ≤ 1 / 4 * S₂ + T₁ / 2 * V₄)
    (hF₈ : S₈ ≤ 1 / 4 * S₄ + T₁ / 2 * V₈)
    (hbeta_mul : c * (T₁ ^ 2 - (S₁ + 1 / 2 * S₂ + 1 / 4 * S₄ + 1 / 4 * S₈)) ≤
      (589 / 2500 + T₁ / T₂) * T₁ ^ 2) : False := by
  have hS_comb : S₁ + 1 / 2 * S₂ + 1 / 4 * S₄ + 1 / 4 * S₈ ≤
      (293 / 256 * (2117 / 10000) + 37 / 128 * (19 / 75) + 5 / 32 * (38 / 225) +
        1 / 8 * (43 / 360)) * T₁ ^ 2 + 5 * a₀ * T₁ := by
    nlinarith only [hF₁, hF₂, hF₄, hF₈, hV₂, hV₄, hV₈, hT₁, ha₀]
  have ha₀T₁ : 5 * a₀ * T₁ < 5 / 100000 * T₁ ^ 2 := by nlinarith only [hT₁_big, hT₁, ha₀]
  have hT₁T₂_small : (18 * T₁ + 4) / T₂ < 1 / 1000000 := by
    rw [div_lt_div_iff₀ hT₂ (by norm_num : (0 : ℝ) < 1000000)]; linarith
  have hT₁_div_T₂ : T₁ / T₂ < 1 / 1000000 := by
    rw [div_lt_div_iff₀ hT₂ (by norm_num : (0 : ℝ) < 1000000)]; linarith
  have hβ_num : (6431 / 10000 : ℝ) <
      1 - (293 / 256 * (2117 / 10000) + 37 / 128 * (19 / 75) +
        5 / 32 * (38 / 225) + 1 / 8 * (43 / 360)) - 5 / 100000 := by norm_num
  have hc_num : (11 / 30 - 1 / 1000000 : ℝ) < c := by linarith
  have hT₁sq_pos : 0 < T₁ ^ 2 := sq_pos_of_pos hT₁
  have hlow : (6431 / 10000 : ℝ) * T₁ ^ 2 ≤ T₁ ^ 2 - (S₁ + 1 / 2 * S₂ + 1 / 4 * S₄ + 1 / 4 * S₈) := by
    nlinarith only [hS_comb, ha₀T₁, hβ_num, hT₁sq_pos]
  nlinarith only [hbeta_mul, hlow, hc_num, hT₁_div_T₂, hT₁sq_pos]

/-- **Theorem 1 (Pushed Beyond `5 / 8`)**: Every Lebesgue-measurable `K₄`-free subset
`S ⊆ (0, ∞)` has upper asymptotic density at most `31 / 50 = 0.62`. -/
theorem k4free_limsup_density_le_thirtyone_fiftieths (S : Set ℝ) (hSm : MeasurableSet S)
    (hSpos : S ⊆ Set.Ioi 0) (hK4 : IsK4Free S) :
    Filter.limsup (fun T : ℝ => (volume (S ∩ Set.Ioc 0 T)).toReal / T) Filter.atTop ≤ 31 / 50 := by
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
  -- Step A: Existence of a fixed a₀ ∈ S
  have ha₀_exists : ∃ a₀ : ℝ, a₀ ∈ S := by
    have hfreq : ∃ᶠ T : ℝ in atTop, (0 : ℝ) < d T :=
      frequently_lt_of_lt_limsup hcobd hα_pos
    have hfreq' : ∃ᶠ T : ℝ in atTop, (0 : ℝ) < d T ∧ 0 < T :=
      hfreq.and_eventually (eventually_gt_atTop (0 : ℝ))
    rcases hfreq'.exists with ⟨T, hdT, hT⟩
    have hvol_pos : 0 < (volume (S ∩ Ioc 0 T)).toReal :=
      (div_pos_iff_of_pos_right hT).mp hdT
    have hne : (S ∩ Ioc 0 T).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hvol_pos
    rcases hne with ⟨a₀, ha₀S, _⟩
    exact ⟨a₀, ha₀S⟩
  rcases ha₀_exists with ⟨a₀, ha₀⟩
  have ha₀_pos : 0 < a₀ := hSpos ha₀
  -- Step B: Pick scale T₁ large enough relative to a₀ with d(T₁) > 31 / 50
  have hfreq1 : ∃ᶠ T : ℝ in atTop, (31 / 50 : ℝ) < d T :=
    frequently_lt_of_lt_limsup hcobd hgt
  have hfreq1' : ∃ᶠ T : ℝ in atTop, (31 / 50 : ℝ) < d T ∧ 100000 * a₀ + 1 < T :=
    hfreq1.and_eventually (eventually_gt_atTop (100000 * a₀ + 1))
  rcases hfreq1'.exists with ⟨T₁, hdT₁, hT₁_big⟩
  have hT₁ : 0 < T₁ := by linarith
  have hδ₁ : 31 / 50 * T₁ ≤ (volume (S ∩ Ioc 0 T₁)).toReal :=
    ((lt_div_iff₀ hT₁).mp hdT₁).le
  -- Step C: Pick scale T₂ large enough relative to T₁ with d(T₂) > 31 / 50
  have hfreq2' : ∃ᶠ T : ℝ in atTop, (31 / 50 : ℝ) < d T ∧ 1000000 * (18 * T₁ + 4) + 1 < T :=
    hfreq1.and_eventually (eventually_gt_atTop (1000000 * (18 * T₁ + 4) + 1))
  rcases hfreq2'.exists with ⟨T₂, hdT₂, hT₂_big⟩
  have hT₂ : 0 < T₂ := by linarith
  have hδ₂_ge : 31 / 50 ≤ (volume (S ∩ Ioc 0 T₂)).toReal / T₂ := hdT₂.le
  set δ₂ : ℝ := (volume (S ∩ Ioc 0 T₂)).toReal / T₂ with hδ₂_def
  -- Step D: Define c and the dyadic level sets I₁, I₂, I₄, I₈ ⊆ (0, T₁]
  set c : ℝ := 11 / 30 - (18 * T₁ + 4) / T₂ with hc_def
  have hc_pos : 0 < c := by
    have h1 : (18 * T₁ + 4) / T₂ < 1 / 1000000 := by
      rw [div_lt_div_iff₀ hT₂ (by norm_num : (0 : ℝ) < 1000000)]
      linarith
    rw [hc_def]; linarith
  have hd_on_S : ∀ a ∈ S ∩ Ioc 0 T₁, c ≤ shiftDist S T₂ a := by
    intro a ha
    have h1 := shiftDist_ge_of_mem_S hSm hSpos hK4 hT₁ hT₂ hδ₂_ge ha
    have h2 : 11 / 30 ≤ (5 * δ₂ - 2) / 3 := by linarith
    rw [hc_def]; rw [← hδ₂_def] at h1; linarith
  set I₁ : Set ℝ := Ioc 0 T₁ \ S
  set I₂ : Set ℝ := {x ∈ Ioc 0 T₁ | shiftDist S T₂ x < c / 2}
  set I₄ : Set ℝ := {x ∈ Ioc 0 T₁ | shiftDist S T₂ x < c / 4}
  set I₈ : Set ℝ := {x ∈ Ioc 0 T₁ | shiftDist S T₂ x < c / 8}
  have hI₁m : MeasurableSet I₁ := measurableSet_Ioc.diff hSm
  have hI₂m : MeasurableSet I₂ :=
    measurableSet_Ioc.inter ((shiftDist_measurable hSm T₂) measurableSet_Iio)
  have hI₄m : MeasurableSet I₄ :=
    measurableSet_Ioc.inter ((shiftDist_measurable hSm T₂) measurableSet_Iio)
  have hI₈m : MeasurableSet I₈ :=
    measurableSet_Ioc.inter ((shiftDist_measurable hSm T₂) measurableSet_Iio)
  -- Inclusions I₈ ⊆ I₄ ⊆ I₂ ⊆ I₁
  have hI₂_sub_I₁ : I₂ ⊆ I₁ := by
    intro x hx
    refine ⟨hx.1, fun hxS => ?_⟩
    have hge := hd_on_S x ⟨hxS, hx.1⟩
    linarith [hx.2]
  have hI₄_sub_I₂ : I₄ ⊆ I₂ := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hI₈_sub_I₄ : I₈ ⊆ I₄ := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  -- Additive and difference closure between consecutive dyadic levels
  have hI₂_add : ∀ x ∈ I₂, ∀ y ∈ I₂, x + y ≤ T₁ → x + y ∈ I₁ := by
    intro x hx y hy hxy
    have hxy_Ioc : x + y ∈ Ioc 0 T₁ := ⟨by linarith [hx.1.1, hy.1.1], hxy⟩
    refine ⟨hxy_Ioc, fun hS => ?_⟩
    have h1 := hd_on_S (x + y) ⟨hS, hxy_Ioc⟩
    have h2 := shiftDist_add_le hSm hT₂ x y
    linarith [hx.2, hy.2]
  have hI₄_add : ∀ x ∈ I₄, ∀ y ∈ I₄, x + y ≤ T₁ → x + y ∈ I₂ := by
    intro x hx y hy hxy
    refine ⟨⟨by linarith [hx.1.1, hy.1.1], hxy⟩, ?_⟩
    have h2 := shiftDist_add_le hSm hT₂ x y
    linarith [hx.2, hy.2]
  have hI₈_add : ∀ x ∈ I₈, ∀ y ∈ I₈, x + y ≤ T₁ → x + y ∈ I₄ := by
    intro x hx y hy hxy
    refine ⟨⟨by linarith [hx.1.1, hy.1.1], hxy⟩, ?_⟩
    have h2 := shiftDist_add_le hSm hT₂ x y
    linarith [hx.2, hy.2]
  have hI₂_diff : ∀ x ∈ I₂, ∀ y ∈ I₂, y < x → x - y ∈ I₁ := by
    intro x hx y hy hyx
    have hxy_Ioc : x - y ∈ Ioc 0 T₁ := ⟨by linarith, by linarith [hx.1.2, hy.1.1]⟩
    refine ⟨hxy_Ioc, fun hS => ?_⟩
    have h1 := hd_on_S (x - y) ⟨hS, hxy_Ioc⟩
    have h2 := shiftDist_sub_le hSm hT₂ x y
    linarith [hx.2, hy.2]
  have hI₄_diff : ∀ x ∈ I₄, ∀ y ∈ I₄, y < x → x - y ∈ I₂ := by
    intro x hx y hy hyx
    refine ⟨⟨by linarith, by linarith [hx.1.2, hy.1.1]⟩, ?_⟩
    have h2 := shiftDist_sub_le hSm hT₂ x y
    linarith [hx.2, hy.2]
  have hI₈_diff : ∀ x ∈ I₈, ∀ y ∈ I₈, y < x → x - y ∈ I₄ := by
    intro x hx y hy hyx
    refine ⟨⟨by linarith, by linarith [hx.1.2, hy.1.1]⟩, ?_⟩
    have h2 := shiftDist_sub_le hSm hT₂ x y
    linarith [hx.2, hy.2]
  -- Step E: Measure upper bounds for I₁, I₂, I₄, I₈
  have hvolI₁ : (volume I₁).toReal ≤ 19 / 50 * T₁ := by
    have hunion : (S ∩ Ioc 0 T₁) ∪ I₁ = Ioc 0 T₁ := by
      ext x; simp only [I₁, mem_union, mem_inter_iff, Set.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : x ∈ S <;> [exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨h, hx⟩]
    have hdisj : Disjoint (S ∩ Ioc 0 T₁) I₁ := by
      rw [Set.disjoint_left]; intro x hxS hxI; exact hxI.2 hxS.1
    have hsum : volume (S ∩ Ioc 0 T₁) + volume I₁ = volume (Ioc 0 T₁) := by
      rw [← measure_union hdisj hI₁m, hunion]
    have hSfin : volume (S ∩ Ioc 0 T₁) ≠ ⊤ :=
      (measure_mono inter_subset_right).trans_lt measure_Ioc_lt_top |>.ne
    have hIfin : volume I₁ ≠ ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_Ioc_lt_top |>.ne
    have hreal : (volume (S ∩ Ioc 0 T₁)).toReal + (volume I₁).toReal = T₁ := by
      rw [← ENNReal.toReal_add hSfin hIfin, hsum, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T₁ - 0), sub_zero]
    linarith
  have hvolI₂ : (volume I₂).toReal ≤ 19 / 75 * T₁ + 3 * a₀ := by
    have h := measure_diff_avoiding_le hSm hSpos hK4 ha₀ hT₁ hI₂m hI₂_sub_I₁ sdiff_subset hI₂_diff
    rcases max_cases (2 / 3 * (volume I₁).toReal)
      ((2 * (volume I₁).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4) with
      ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at h <;> linarith
  have hvolI₄ : (volume I₄).toReal ≤ 38 / 225 * T₁ + 3 * a₀ := by
    have h := measure_diff_avoiding_le hSm hSpos hK4 ha₀ hT₁ hI₄m
      (hI₄_sub_I₂.trans hI₂_sub_I₁) (fun x hx => hx.1) hI₄_diff
    rcases max_cases (2 / 3 * (volume I₂).toReal)
      ((2 * (volume I₂).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4) with
      ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at h <;> linarith
  have hvolI₈ : (volume I₈).toReal ≤ 43 / 360 * T₁ + 9 / 2 * a₀ := by
    have h := measure_diff_avoiding_le hSm hSpos hK4 ha₀ hT₁ hI₈m
      ((hI₈_sub_I₄.trans hI₄_sub_I₂).trans hI₂_sub_I₁) (fun x hx => hx.1) hI₈_diff
    rcases max_cases (2 / 3 * (volume I₄).toReal)
      ((2 * (volume I₄).toReal + 2 * T₁ - 3 * (volume (S ∩ Ioc 0 T₁)).toReal + 12 * a₀) / 4) with
      ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at h <;> linarith
  -- Step F: Cumulative integral bounds via int_cumVol_E_le and int_cumVol_dyadic_step
  have hF₁ := int_cumVol_E_le hSm hSpos hK4 ha₀ hT₁ hδ₁
  have hF₂ := int_cumVol_dyadic_step hI₂m (fun x hx => hx.1) sdiff_subset hT₁ hI₂_add
  have hF₄ := int_cumVol_dyadic_step hI₄m (fun x hx => hx.1) (fun x hx => hx.1) hT₁ hI₄_add
  have hF₈ := int_cumVol_dyadic_step hI₈m (fun x hx => hx.1) (fun x hx => hx.1) hT₁ hI₈_add
  -- Step G: Telescoping lower bound on shiftDist S T₂ x on Ioc 0 T₁
  have htele : ∀ x ∈ Ioc 0 T₁,
      c * (1 - 1 / 2 * ind I₁ x - 1 / 4 * ind I₂ x - 1 / 8 * ind I₄ x - 1 / 8 * ind I₈ x) ≤
        shiftDist S T₂ x := by
    intro x hx
    by_cases h1 : x ∈ I₁
    · by_cases h2 : x ∈ I₂
      · by_cases h4 : x ∈ I₄
        · by_cases h8 : x ∈ I₈
          · simp [ind, h1, h2, h4, h8]
            have h0 : (1 : ℝ) - 2⁻¹ - 4⁻¹ - 8⁻¹ - 8⁻¹ = 0 := by norm_num
            rw [h0, mul_zero]
            exact shiftDist_nonneg hSm hT₂ x
          · have hge : c / 8 ≤ shiftDist S T₂ x := by
              by_contra hlt; push Not at hlt; exact h8 ⟨hx, hlt⟩
            simp [ind, h1, h2, h4, h8]; linarith
        · have hge : c / 4 ≤ shiftDist S T₂ x := by
            by_contra hlt; push Not at hlt; exact h4 ⟨hx, hlt⟩
          have h8 : x ∉ I₈ := fun h => h4 (hI₈_sub_I₄ h)
          simp [ind, h1, h2, h4, h8]; linarith
      · have hge : c / 2 ≤ shiftDist S T₂ x := by
          by_contra hlt; push Not at hlt; exact h2 ⟨hx, hlt⟩
        have h4 : x ∉ I₄ := fun h => h2 (hI₄_sub_I₂ h)
        have h8 : x ∉ I₈ := fun h => h4 (hI₈_sub_I₄ h)
        simp [ind, h1, h2, h4, h8]; linarith
    · have hxS : x ∈ S := by
        by_contra hnot; exact h1 ⟨hx, hnot⟩
      have hge := hd_on_S x ⟨hxS, hx⟩
      have h2 : x ∉ I₂ := fun h => h1 (hI₂_sub_I₁ h)
      have h4 : x ∉ I₄ := fun h => h2 (hI₄_sub_I₂ h)
      have h8 : x ∉ I₈ := fun h => h4 (hI₈_sub_I₄ h)
      simp [ind, h1, h2, h4, h8]; linarith
  -- Integrate htele against (1 - x / T₁) on Ioc 0 T₁
  have hint_w : ∀ {A : Set ℝ}, MeasurableSet A →
      IntegrableOn (fun x => (1 - x / T₁) * ind A x) (Ioc 0 T₁) volume := by
    intro A hAm
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      ((measurable_const.sub (measurable_id.div_const T₁)).mul
        (measurable_ind'' hAm)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1 : 0 ≤ 1 - x / T₁ := sub_nonneg.mpr ((div_le_one hT₁).mpr hx.2)
    have h2 : 1 - x / T₁ ≤ 1 := by linarith [div_pos hx.1 hT₁]
    rw [Real.norm_of_nonneg (mul_nonneg h1 (ind_nonneg'' A x))]
    nlinarith [ind_nonneg'' A x, ind_le_one'' A x]
  have hint_w1 : IntegrableOn (fun x => 1 - x / T₁) (Ioc 0 T₁) volume :=
    ((continuous_const.sub (continuous_id.div_const T₁)).continuousOn.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hint_wd : IntegrableOn (fun x => (1 - x / T₁) * shiftDist S T₂ x) (Ioc 0 T₁) volume := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
      ((measurable_const.sub (measurable_id.div_const T₁)).mul
        (shiftDist_measurable hSm T₂)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1 : 0 ≤ 1 - x / T₁ := sub_nonneg.mpr ((div_le_one hT₁).mpr hx.2)
    have h2 : 1 - x / T₁ ≤ 1 := by linarith [div_pos hx.1 hT₁]
    have hd_nn := shiftDist_nonneg hSm hT₂ x
    have hd_le1 : shiftDist S T₂ x ≤ 1 := by
      unfold shiftDist
      have hδ₂_le1 : (volume (S ∩ Ioc 0 T₂)).toReal / T₂ ≤ 1 := by
        rw [div_le_one hT₂]
        have hlt : volume (Ioc 0 T₂) < ⊤ := measure_Ioc_lt_top
        have hm := ENNReal.toReal_mono hlt.ne (measure_mono (inter_subset_right (s := S) (t := Ioc 0 T₂)))
        rwa [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ T₂ - 0), sub_zero] at hm
      linarith [autoCorr_nonneg S hT₂ x]
    rw [Real.norm_of_nonneg (mul_nonneg h1 hd_nn)]
    nlinarith
  have hpt_w : ∀ x ∈ Ioc 0 T₁,
      c * ((1 - x / T₁) - 1 / 2 * ((1 - x / T₁) * ind I₁ x) -
        1 / 4 * ((1 - x / T₁) * ind I₂ x) - 1 / 8 * ((1 - x / T₁) * ind I₄ x) -
        1 / 8 * ((1 - x / T₁) * ind I₈ x)) ≤ (1 - x / T₁) * shiftDist S T₂ x := by
    intro x hx
    have hw_nn : 0 ≤ 1 - x / T₁ := sub_nonneg.mpr ((div_le_one hT₁).mpr hx.2)
    have hmul := mul_le_mul_of_nonneg_left (htele x hx) hw_nn
    linarith
  have hint_a1 : IntegrableOn (fun x => (1 - x / T₁) - 1 / 2 * ((1 - x / T₁) * ind I₁ x))
      (Ioc 0 T₁) volume := hint_w1.sub ((hint_w hI₁m).const_mul (1 / 2))
  have hint_a2 : IntegrableOn (fun x => (1 - x / T₁) - 1 / 2 * ((1 - x / T₁) * ind I₁ x) -
      1 / 4 * ((1 - x / T₁) * ind I₂ x)) (Ioc 0 T₁) volume :=
    hint_a1.sub ((hint_w hI₂m).const_mul (1 / 4))
  have hint_a4 : IntegrableOn (fun x => (1 - x / T₁) - 1 / 2 * ((1 - x / T₁) * ind I₁ x) -
      1 / 4 * ((1 - x / T₁) * ind I₂ x) - 1 / 8 * ((1 - x / T₁) * ind I₄ x))
      (Ioc 0 T₁) volume := hint_a2.sub ((hint_w hI₄m).const_mul (1 / 8))
  have hint_lhs : IntegrableOn (fun x => (1 - x / T₁) - 1 / 2 * ((1 - x / T₁) * ind I₁ x) -
      1 / 4 * ((1 - x / T₁) * ind I₂ x) - 1 / 8 * ((1 - x / T₁) * ind I₄ x) -
      1 / 8 * ((1 - x / T₁) * ind I₈ x)) (Ioc 0 T₁) volume :=
    hint_a4.sub ((hint_w hI₈m).const_mul (1 / 8))
  have hmono_int := setIntegral_mono_on (hint_lhs.const_mul c) hint_wd measurableSet_Ioc hpt_w
  rw [integral_const_mul,
      integral_sub hint_a4 ((hint_w hI₈m).const_mul (1 / 8)),
      integral_sub hint_a2 ((hint_w hI₄m).const_mul (1 / 8)),
      integral_sub hint_a1 ((hint_w hI₂m).const_mul (1 / 4)),
      integral_sub hint_w1 ((hint_w hI₁m).const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono_int
  have hw1_val : ∫ x in Ioc 0 T₁, (1 - x / T₁) = T₁ / 2 := by
    rw [← intervalIntegral.integral_of_le hT₁.le]
    have hi : IntervalIntegrable (fun x : ℝ => x / T₁) volume 0 T₁ :=
      (continuous_id.div_const T₁).intervalIntegrable 0 T₁
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
        intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id]
    field_simp [hT₁.ne']; ring
  rw [hw1_val, integral_weight_ind_eq hI₁m hT₁, integral_weight_ind_eq hI₂m hT₁,
      integral_weight_ind_eq hI₄m hT₁, integral_weight_ind_eq hI₈m hT₁] at hmono_int
  -- Multiply by 2 / T₁ and combine with fejer_shiftDist_upper_bound
  have hfejer := fejer_shiftDist_upper_bound hSm hT₁ hT₂
  have hδ₂_prod : δ₂ * (1 - δ₂) ≤ 589 / 2500 := by
    change ((volume (S ∩ Ioc 0 T₂)).toReal / T₂) * (1 - (volume (S ∩ Ioc 0 T₂)).toReal / T₂) ≤
      589 / 2500
    nlinarith
  -- Combine the dyadic recurrences in T₁² units
  set S₁ : ℝ := ∫ t in Ioc 0 T₁, (volume (I₁ ∩ Ioc 0 t)).toReal
  set S₂ : ℝ := ∫ t in Ioc 0 T₁, (volume (I₂ ∩ Ioc 0 t)).toReal
  set S₄ : ℝ := ∫ t in Ioc 0 T₁, (volume (I₄ ∩ Ioc 0 t)).toReal
  set S₈ : ℝ := ∫ t in Ioc 0 T₁, (volume (I₈ ∩ Ioc 0 t)).toReal
  have hbeta_mul : c * (T₁ ^ 2 - (S₁ + 1 / 2 * S₂ + 1 / 4 * S₄ + 1 / 4 * S₈)) ≤
      (589 / 2500 + T₁ / T₂) * T₁ ^ 2 := by
    have hmul1 := mul_le_mul_of_nonneg_left hmono_int (by positivity : 0 ≤ 2 / T₁)
    have hle1 : (2 / T₁) * (c * (T₁ / 2 - 1 / 2 * (1 / T₁ * S₁) - 1 / 4 * (1 / T₁ * S₂) -
        1 / 8 * (1 / T₁ * S₄) - 1 / 8 * (1 / T₁ * S₈))) ≤ 589 / 2500 + T₁ / T₂ :=
      le_trans hmul1 (le_trans hfejer (by linarith))
    have hmul2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg T₁)
    have hsimp : (2 / T₁) * (c * (T₁ / 2 - 1 / 2 * (1 / T₁ * S₁) - 1 / 4 * (1 / T₁ * S₂) -
        1 / 8 * (1 / T₁ * S₄) - 1 / 8 * (1 / T₁ * S₈))) * T₁ ^ 2 =
        c * (T₁ ^ 2 - (S₁ + 1 / 2 * S₂ + 1 / 4 * S₄ + 1 / 4 * S₈)) := by
      field_simp [hT₁.ne']; ring
    linarith
  exact dyadic_final_contradiction hT₁ hT₂ ha₀_pos hT₁_big hT₂_big hc_def
    hvolI₂ hvolI₄ hvolI₈ hF₁ hF₂ hF₄ hF₈ hbeta_mul

/-- **Theorem 2 (Pushed Beyond `3 / 8`)**: If `L ⊆ ℝ` is Lebesgue-measurable and `(0, ∞) \ L` is
`K₄`-free (as holds unconditionally for the limit-point set `L₁` of normalized prime gaps by
Merikoski 2020), then
`liminf_{T → ∞} (volume (L ∩ (0, T])).toReal / T ≥ 19 / 50 = 0.38`. -/
theorem l1_liminf_density_ge_nineteen_fiftieths (L : Set ℝ) (hLm : MeasurableSet L)
    (hK4 : IsK4Free ((Set.Ioi 0) \ L)) :
    (19 / 50 : ℝ) ≤
      Filter.liminf (fun T : ℝ => (volume (L ∩ Set.Ioc 0 T)).toReal / T) Filter.atTop := by
  set S : Set ℝ := Set.Ioi 0 \ L
  have hSm : MeasurableSet S := measurableSet_Ioi.diff hLm
  have hSpos : S ⊆ Set.Ioi 0 := sdiff_subset
  have hS_bound := k4free_limsup_density_le_thirtyone_fiftieths S hSm hSpos hK4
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
    rw [← integral_ind_Ioc_eq_vol'' hSm 0 T, div_le_one hT]
    have := integral_ind_Ioc_le'' hSm hT.le
    linarith
  have hL_cobd : IsCoboundedUnder (· ≥ ·) atTop dL := by
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := (1 : ℝ)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (volume (L ∩ Ioc 0 T)).toReal / T ≤ 1
    rw [← integral_ind_Ioc_eq_vol'' hLm 0 T, div_le_one hT]
    have := integral_ind_Ioc_le'' hLm hT.le
    linarith
  by_contra hlt_lim
  push Not at hlt_lim
  set a : ℝ := (liminf dL atTop + 19 / 50) / 2 with ha_def
  have ha_gt : liminf dL atTop < a := by rw [ha_def]; linarith
  have ha_lt : a < 19 / 50 := by rw [ha_def]; linarith
  have hlt : limsup dS atTop < 1 - a := by linarith
  have hevS : ∀ᶠ T : ℝ in atTop, dS T < 1 - a :=
    eventually_lt_of_limsup_lt hlt hS_bd
  have hle_lim : a ≤ liminf dL atTop := by
    refine le_liminf_of_le hL_cobd ?_
    filter_upwards [heq, hevS] with T hTd hTS
    linarith
  linarith

end TwinPrimes.GapInteriors.L1DensityPushHalf
