import TwinPrimes.H1Record156.SelbergTail

/-! # A signed reduction retaining cancellation on the exceptional moduli -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def threshold (N : ℕ) (q : ℕ) := (N:ℝ) / q / scale N^1608
def regular (N : ℕ) := (sparse N).filter (fun t => maxAP N (size t) ≤ threshold N (size t))
def exceptional (N : ℕ) := (sparse N).filter (fun t => ¬ maxAP N (size t) ≤ threshold N (size t))
def residual (N : ℕ) := ∑ t ∈ exceptional N, contribution N t
def Endpoints (N : ℕ) := ∀ t ∈ splitSupport N, 312 ≤ threshold N (size t)

lemma split_sum (N : ℕ) (hN : 32 ≤ N) :
    signedError N = (∑ t ∈ crowded N, contribution N t) +
      (∑ t ∈ regular N, contribution N t) + residual N := by
  rw [signed_split hN,add_assoc,residual,regular,exceptional,sum_filter_add_sum_filter_not]
  unfold crowded sparse
  simp_rw [← not_lt]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma sparse_term {N : ℕ} (hN : 1 ≤ N) (he : Endpoints N)
    {t : Finset ℕ} (ht : t ∈ sparse N) {u : ℝ} (hu : maxAP N (size t) ≤ u)
    (hu' : threshold N (size t) ≤ u) :
    |contribution N t| ≤ (front N * (2*N)) * (scale N^1536 * (u / N)) := by
  obtain ⟨hl,ht⟩ := mem_filter.mp ht
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N from hN)
  have hu0 := (maxAP_nonneg _ _).trans hu
  have hx : |contribution N t| ≤ front N * (99^t.card * (2*u)) := by
    refine signed_term hl _ (by positivity) ?_
    intro h hh z hz
    exact (shifted_le (split_size_pos hl) hz hh).trans (by linarith only [hu,hu',he t hl])
  refine hx.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*u)) (front_nn N)).trans ?_)
  apply le_of_eq
  field_simp

lemma regular_total {N : ℕ} (hn : 1 ≤ N) (he : Endpoints N) :
    (∑ t ∈ regular N, |contribution N t|) * scale N ≤ constantLoss * budget N := by
  have hs := zero_lt_one.trans_le (scale_one hn)
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0<N from hn)
  have ha (t : Finset ℕ) (ht : t ∈ regular N) :
      |contribution N t| * scale N^2 ≤ constantLoss * budget N * (size t:ℝ)⁻¹ := by
    obtain ⟨ht',hh⟩ := mem_filter.mp ht
    have hu := sparse_term hn he ht' hh le_rfl
    have hq : (0:ℝ) < size t := by exact_mod_cast split_size_pos (mem_filter.mp ht').1
    unfold threshold at hu
    refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (front_bound hn)
      (by positivity : 0 ≤ scale N^1536 * (N / (size t:ℝ) / scale N^1608 / N))) (sq_nonneg _)).trans ?_
    apply le_of_eq
    field_simp
  have hb := sum_le_sum ha
  rw [← sum_mul,← mul_sum] at hb
  have hsub : regular N ⊆ (primesTo N).powerset :=
    (filter_subset _ _).trans ((filter_subset _ _).trans split_subset)
  have hu : (∑ t ∈ regular N, (size t:ℝ)⁻¹) ≤ scale N := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [Z_sum]
    exact Z_bound hn
  apply le_of_mul_le_mul_right _ hs
  rw [mul_assoc,← sq]
  exact hb.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg constantLoss_pos.le (budget_nn N)))

theorem residual_approx {N : ℕ} (hn : 32 ≤ N) (he : Endpoints N) :
    |signedError N - residual N| * scale N ≤ 2 * constantLoss * budget N := by
  rw [split_sum N hn,add_sub_cancel_right]
  have hs := scale_one (show 1 ≤ N by omega)
  have ha := (abs_add_le _ _).trans (add_le_add
    (abs_sum_le_sum_abs (contribution N) (crowded N)) (abs_sum_le_sum_abs (contribution N) (regular N)))
  have hb := mul_le_mul_of_nonneg_right ha (zero_le_one.trans hs)
  rw [add_mul] at hb
  exact hb.trans ((add_le_add (crowded_total hn) (regular_total (by omega) he)).trans
    (le_of_eq (by ring)))

theorem residual_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |signedError N - residual N| < ε * budget N := by
  filter_upwards [eventually_ge_atTop 32,endpoint_eventually,margin_eventually,
    scale_top.eventually (eventually_gt_atTop (2*constantLoss/ε))] with N hn he hm hs
  have hp := (div_lt_iff₀ hε).mp hs
  apply lt_of_mul_lt_mul_right _ (zero_le_one.trans (scale_one (by omega : 1 ≤ N)))
  refine (residual_approx hn he).trans_lt ?_
  linarith only [mul_lt_mul_of_pos_right hp hm.1]

theorem signed_of_residual
    (h : ∀ᶠ N in atTop, -(7/1000)*budget N ≤ residual N) :
    ∀ᶠ N in atTop, -(3/400)*budget N < signedError N := by
  filter_upwards [h,residual_small (by norm_num : (0:ℝ) < 1/2000)] with N hu hb
  linarith only [(abs_lt.mp hb).1,hu]

theorem gap_of_residual
    (h : ∀ᶠ N in atTop, -(7/1000)*budget N ≤ residual N) :
    primeGapLiminf ≤ (156 : EReal) := gap_of_signedError (signed_of_residual h)

end
#print axioms residual_small
#print axioms signed_of_residual
#print axioms gap_of_residual
end TwinPrimes.H1Record156.Selberg
