import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Analysis.Convex.Function, Mathlib.MeasureTheory.Integral.Bochner.Basic
@provides: coord, clipped_chord, mean_gain
@combines-with: ChordQuadrature, ChordKernel2, ChordKernel3

Increasing kernel in kernel.py (k=3) and refine.py (full cells).
The input is clipped BEFORE applying concavity on [2,16]. -/

open MeasureTheory Set
namespace TwinPrimes.TwinUpperBound.ChordKernel1

noncomputable def coord (l h x : ℝ) : ℝ := (max 2 x - l) / (h - l)

variable {F : ℝ → ℝ} {l h x : ℝ}

/-- The raw ratio may be below 2. Only its clipped value enters the chord. -/
theorem clipped_chord (hc : ConcaveOn ℝ (Icc 2 16) F)
    (hl : 2 ≤ l) (hh : h ≤ 16) (hlt : l < h)
    (hx : max 2 x ∈ Icc l h) :
    F l + (F h - F l) * coord l h x ≤ F (max 2 x) := by
  have hd := sub_pos.mpr hlt
  have ht : 0 ≤ coord l h x := div_nonneg (sub_nonneg.mpr hx.1) hd.le
  have hu : coord l h x ≤ 1 :=
    (div_le_iff₀ hd).mpr (by rw [one_mul]; exact sub_le_sub hx.2 le_rfl)
  have he : (1 - coord l h x) * l + coord l h x * h = max 2 x := by
    have e : coord l h x * (h - l) = max 2 x - l := div_mul_cancel₀ _ hd.ne'
    linarith
  have H := hc.2 (show l ∈ Icc (2:ℝ) 16 from ⟨hl, hlt.le.trans hh⟩)
    (show h ∈ Icc (2:ℝ) 16 from ⟨hl.trans hlt.le, hh⟩)
    (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)
  simp only [smul_eq_mul, he] at H
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Endpoints can be independently rounded down. The weight need only
underestimate the average chord coordinate. The old mean bound is external. -/
theorem mean_gain (hc : ConcaveOn ℝ (Icc 2 16) F) (hm : MonotoneOn F (Icc 2 16))
    (hl : 2 ≤ l) (hh : h ≤ 16) (hlt : l < h)
    (X Old : Ω → ℝ) (hx : ∀ᵐ i ∂μ, max 2 (X i) ∈ Icc l h)
    (ht : Integrable (fun i => coord l h (X i)) μ)
    (hn : Integrable (fun i => F (max 2 (X i))) μ)
    (ho : Integrable Old μ)
    {L H w U : ℝ} (hL : L ≤ F l) (hH : H ≤ F h) (hw : w ∈ Icc (0:ℝ) 1)
    (hw' : w ≤ ∫ i, coord l h (X i) ∂μ) (hU : (∫ i, Old i ∂μ) ≤ U) :
    max 0 (L + (H - L) * w - U) ≤
      ∫ i, max 0 (F (max 2 (X i)) - Old i) ∂μ := by
  have hi : Integrable (fun i => F l + (F h - F l) * coord l h (X i)) μ :=
    (integrable_const _).add (ht.const_mul _)
  have hch := integral_mono_ae hi hn
    (hx.mono fun _ hxi => clipped_chord hc hl hh hlt hxi)
  rw [integral_add (integrable_const _) (ht.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hch
  have hs : F l ≤ F h := hm ⟨hl, hlt.le.trans hh⟩ ⟨hl.trans hlt.le, hh⟩ hlt.le
  have hmean : L + (H - L) * w ≤ ∫ i, F (max 2 (X i)) ∂μ := by
    apply le_trans _ hch
    linarith only [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hw.2),
      mul_le_mul_of_nonneg_right hH hw.1,
      mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr hs)]
  refine max_le (integral_nonneg fun _ => le_max_left _ _) ?_
  have hd : Integrable (fun i => F (max 2 (X i)) - Old i) μ := hn.sub ho
  have hdom := integral_mono hd ((integrable_const (0:ℝ)).sup hd)
    (fun _ => le_max_right _ _)
  apply le_trans _ hdom
  rw [integral_sub hn ho]
  exact sub_le_sub hmean hU

end TwinPrimes.TwinUpperBound.ChordKernel1

#print axioms TwinPrimes.TwinUpperBound.ChordKernel1.clipped_chord
#print axioms TwinPrimes.TwinUpperBound.ChordKernel1.mean_gain
