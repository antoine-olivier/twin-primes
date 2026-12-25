import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-!
# Pointwise bounds for the central quadratic

Sections 1, 2 and 6 of `twin-weight-lift.md`. The two endpoint distances
on a site with a central factor can be taken as a/2 and a multiple of 1/L.
The estimates on these distances and on C are inputs.

@domain ParityBarriers
@role central-quadratic-weight-bounds
@status proved
@requires none
@provides f, gap, margin, f_zero, gap_pos, margin_pos, f_bounds, abs_f_le_one
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.CentralQuadratic

noncomputable section

def f (C t : ℝ) : ℝ := 1 - t * (1 - t) / C

def gap (C : ℝ) : ℝ := 2 - (1 / 4) / C

def margin (C u v : ℝ) : ℝ := min (gap C) (u * v / C)

variable {C t u v : ℝ}

@[simp] theorem f_zero (C : ℝ) : f C 0 = 1 := by simp [f]

theorem gap_pos (hC : 1 / 8 < C) : 0 < gap C := by
  have hc : 0 < C := by linarith
  exact sub_pos.mpr ((div_lt_iff₀ hc).mpr (by linarith))

theorem margin_pos (hC : 1 / 8 < C) (hu : 0 < u) (hv : 0 < v) :
    0 < margin C u v :=
  lt_min (gap_pos hC) (div_pos (mul_pos hu hv) (by linarith))

theorem f_bounds (hC : 1 / 8 < C) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    -1 + gap C ≤ f C t ∧ f C t ≤ 1 := by
  have hc : 0 < C := by linarith
  have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hdiv := div_le_div_of_nonneg_right hq hc.le
  unfold f gap
  exact ⟨by linarith, sub_le_self _ (div_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) hc.le)⟩

theorem abs_f_le_one (hC : 1 / 8 < C) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |f C t| ≤ 1 := by
  obtain ⟨lo, hi⟩ := f_bounds hC ht ht'
  exact abs_le.mpr ⟨by linarith [gap_pos hC], hi⟩

theorem abs_f_margin (hC : 1 / 8 < C) (hu : 0 < u) (hv : 0 < v)
    (ht : u ≤ t) (ht' : v ≤ 1 - t) :
    |f C t| ≤ 1 - margin C u v := by
  have ht0 := hu.le.trans ht
  have ht1 : t ≤ 1 := by linarith
  have lo := (f_bounds hC ht0 ht1).1
  have hq := mul_le_mul ht ht' hv.le ht0
  have hdiv := div_le_div_of_nonneg_right hq (show 0 ≤ C by linarith)
  have hm₁ : margin C u v ≤ gap C := min_le_left _ _
  have hm₂ : margin C u v ≤ u * v / C := min_le_right _ _
  refine abs_le.mpr ⟨by linarith, ?_⟩
  unfold f
  linarith

theorem filtered_le {F x : ℝ} (hF : 0 ≤ F ∧ F ≤ 1) : |F * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg hF.1]
  exact mul_le_of_le_one_left (abs_nonneg x) hF.2

/-- A nonzero perturbation needs slack at just one of the two sites. -/
theorem perturbed_bounds {H₁ H₂ δ ε : ℝ} (h₁ : |H₁| ≤ 1) (h₂ : |H₂| ≤ 1)
    (small : |δ| ≤ ε)
    (support : δ ≠ 0 → |H₁| ≤ 1 - ε ∨ |H₂| ≤ 1 - ε) :
    0 ≤ 1 - H₁ * H₂ + δ ∧ 1 - H₁ * H₂ + δ ≤ 2 := by
  have left : |H₁ * H₂| ≤ |H₁| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h₂
  have right : |H₁ * H₂| ≤ |H₂| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h₁
  have h : |H₁ * H₂| ≤ 1 - |δ| := by
    by_cases hz : δ = 0
    · rw [hz, abs_zero, sub_zero]
      exact left.trans h₁
    rcases support hz with hs | hs
    · exact (left.trans hs).trans (sub_le_sub_left small 1)
    · exact (right.trans hs).trans (sub_le_sub_left small 1)
  obtain ⟨lo, hi⟩ := abs_le.mp h
  constructor <;> linarith [neg_le_abs δ, le_abs_self δ]

/-- The correction can be supported anywhere that either site has the
specified distances from both endpoints. Outside that set it must vanish. -/
theorem central_weight_bounds {F₁ F₂ t₁ t₂ δ : ℝ}
    (hC : 1 / 8 < C) (hu : 0 < u) (hv : 0 < v)
    (hF₁ : 0 ≤ F₁ ∧ F₁ ≤ 1) (hF₂ : 0 ≤ F₂ ∧ F₂ ≤ 1)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ 1) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ 1)
    (small : |δ| ≤ margin C u v)
    (support : δ ≠ 0 → (u ≤ t₁ ∧ v ≤ 1 - t₁) ∨ (u ≤ t₂ ∧ v ≤ 1 - t₂)) :
    let w := 1 - (F₁ * f C t₁) * (F₂ * f C t₂) + δ
    0 ≤ w ∧ w ≤ 2 := by
  refine perturbed_bounds
    ((filtered_le hF₁).trans (abs_f_le_one hC ht₁.1 ht₁.2))
    ((filtered_le hF₂).trans (abs_f_le_one hC ht₂.1 ht₂.2)) small ?_
  intro hd
  rcases support hd with hs | hs
  · exact Or.inl ((filtered_le hF₁).trans (abs_f_margin hC hu hv hs.1 hs.2))
  · exact Or.inr ((filtered_le hF₂).trans (abs_f_margin hC hu hv hs.1 hs.2))

#print axioms f_bounds
#print axioms margin_pos
#print axioms abs_f_margin
#print axioms central_weight_bounds

end

end TwinPrimes.ParityBarriers.CentralQuadratic
