import TwinPrimes.H1Record156.SelbergEscape
import TwinPrimes.H1Record156.SelbergSurplus

/-! # Uniform removal of arbitrary families of divisors, preserving the remaining signs -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def removable (N : ℕ) (D : Finset (Finset ℕ)) := scale N^1609 * density D ≤ 1

def retained (N : ℕ) (D : Finset (Finset ℕ)) :=
  ∑ t ∈ exceptional N with ¬ ∃ u ∈ D, u ⊆ t, contribution N t

lemma removed_bound {N : ℕ} (hn : 32 ≤ N) {D : Finset (Finset ℕ)} (hd : removable N D) :
    |residual N - retained N D| * scale N ≤ constantLoss * budget N := by
  let S := (exceptional N).filter (fun t => ∃ u ∈ D, u ⊆ t)
  have he : residual N - retained N D = ∑ t ∈ S, contribution N t := by
    rw [sub_eq_iff_eq_add]
    unfold S residual retained
    rw [sum_filter_add_sum_filter_not]
  have hs : S ⊆ exceptional N := filter_subset _ _
  have hu := density_cover_aux (by omega : 1 ≤ N) (hs.trans (exceptional_sub.trans split_subset))
    D (fun _ ht => (mem_filter.mp ht).2)
  have hb : |∑ t ∈ S, contribution N t| ≤
      constantLoss * budget N * scale N^1606 * density S := by
    rw [density,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
      fun t ht => sparse_loss hn (mem_filter.mp (hs ht)).1)
  have hl := zero_lt_one.trans_le (scale_one (by omega : 1 ≤ N))
  have hc := mul_nonneg constantLoss_pos.le (budget_nn N)
  have ha := mul_le_mul_of_nonneg_left hu (mul_nonneg hc (pow_nonneg hl.le 1606))
  rw [he]
  refine (mul_le_mul_of_nonneg_right (hb.trans ha) hl.le).trans ?_
  calc
    _ = constantLoss * budget N * (scale N^1609 * density D) := by ring
    _ ≤ _ := mul_le_of_le_one_right hc hd

theorem uniform_trim {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ D, removable N D →
      |signedError N - retained N D| < ε * budget N := by
  filter_upwards [residual_small (half_pos hε),margin_eventually,eventually_ge_atTop 32,
    scale_top.eventually (eventually_gt_atTop (constantLoss/(ε/2)))] with N he hm hn hs
  intro D hd
  have hb : |residual N - retained N D| < ε/2 * budget N := by
    apply lt_of_mul_lt_mul_right _ (zero_le_one.trans (scale_one (by omega : 1 ≤ N)))
    refine (removed_bound hn hd).trans_lt ?_
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ (half_pos hε)).mp hs) hm.1]
  exact (abs_sub_le (signedError N) (residual N) (retained N D)).trans_lt
    (by linarith only [he,hb])

/-- An unconditional lower estimate with a choice of discarded families on each window. -/
theorem gain_uniform {δ : ℝ} (hd : δ < 39/3701) :
    ∃ᶠ N in atTop, 0 < budget N ∧ ∀ D, removable N D →
      δ * budget N + retained N D < dyadicGain weight N := by
  have h := half_pos (sub_pos.mpr hd)
  refine ((gain_sharp h).and_eventually
    ((eventually_ge_atTop 32).and
      (scale_top.eventually (eventually_gt_atTop (constantLoss/((39/3701-δ)/2)))))).mono ?_
  rintro N ⟨⟨hb,hg⟩,hn,hs⟩
  refine ⟨hb,fun D hD => ?_⟩
  have hr : |residual N - retained N D| < (39/3701-δ)/2 * budget N := by
    apply lt_of_mul_lt_mul_right _ (zero_le_one.trans (scale_one (by omega : 1 ≤ N)))
    refine (removed_bound hn hD).trans_lt ?_
    linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ h).mp hs) hb]
  linarith only [hg,(abs_lt.mp hr).1]

theorem gap_of_trim
    (h : ∀ᶠ N in atTop, ∃ D, removable N D ∧ -(21/2000)*budget N ≤ retained N D) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_gain weight
  refine ((gain_uniform (by norm_num : (21/2000:ℝ) < 39/3701)).and_eventually h).mono ?_
  rintro N ⟨⟨_,hg⟩,D,hd,hr⟩
  linarith only [hg D hd,hr]

theorem signed_of_trim
    (h : ∀ᶠ N in atTop, ∃ D, removable N D ∧ -(74/10000)*budget N ≤ retained N D) :
    ∀ᶠ N in atTop, -(3/400)*budget N < signedError N := by
  filter_upwards [uniform_trim (by norm_num : (0:ℝ) < 1/10000),h] with N he hm
  obtain ⟨D,hd,hr⟩ := hm
  linarith only [(abs_lt.mp (he D hd)).1,hr]

end
#print axioms uniform_trim
#print axioms gain_uniform
#print axioms gap_of_trim
#print axioms signed_of_trim
end TwinPrimes.H1Record156.Selberg
