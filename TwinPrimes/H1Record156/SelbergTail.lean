import TwinPrimes.H1Record156.SelbergAP

/-! # The entire high-multiplicity tail is negligible, without a prime-distribution input -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def contribution (N : ℕ) (t : Finset ℕ) := B N t * classError N t
def constantLoss : ℝ := 68*cushion^2
def front (N : ℕ) := 34 * M N * amp (primesTo N)^2

lemma M_nn (N : ℕ) : 0 ≤ M N := (sq_nonneg _).trans (M_lower N)
lemma budget_nn (N : ℕ) : 0 ≤ budget N := mul_nonneg (Nat.cast_nonneg _) (M_nn N)
lemma front_nn (N : ℕ) : 0 ≤ front N :=
  mul_nonneg (mul_nonneg (by norm_num) (M_nn N)) (sq_nonneg _)
lemma constantLoss_pos : 0 < constantLoss :=
  mul_pos (by norm_num) (pow_pos cushion_pos 2)

lemma front_bound {N : ℕ} (hN : 1 ≤ N) :
    front N * (2*N) ≤ constantLoss * budget N * scale N^70 := by
  have ha : 0 ≤ amp (primesTo N) :=
    prod_nonneg fun p hp => add_nonneg zero_le_one (a_pos (primesTo_prime N p hp)).le
  have hb := pow_le_pow_left₀ ha (amp_bound hN) 2
  have hm := M_nn N
  unfold front constantLoss budget
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ 34*M N)) (by positivity : (0:ℝ) ≤ 2*N)).trans ?_
  exact le_of_eq (by ring)

lemma split_size_pos {N : ℕ} {t : Finset ℕ} (ht : t ∈ splitSupport N) :
    0 < size t :=
  prod_pos fun p hp => (primesTo_prime N p (mem_powerset.mp (split_subset ht) hp)).pos

lemma split_size_lt {N : ℕ} (hN : 32 ≤ N) {t : Finset ℕ} (ht : t ∈ splitSupport N) :
    size t < N := small_modulus hN (mem_filter.mp (split_sub ht)).1

lemma crowded_term {N : ℕ} (hN : 32 ≤ N) {t : Finset ℕ} (ht : t ∈ crowded N) :
    |contribution N t| * scale N^384 ≤ front N * (2*N) * major t := by
  have hn : 1 ≤ N := by omega
  have hl := (mem_filter.mp ht).1
  have h0 := split_size_pos hl
  have hh : |contribution N t| ≤ front N * (99^t.card * (2*N / ((size t).totient:ℝ))) :=
    signed_term hl _ (by positivity) (fun _ _ _ _ => ap_trivial h0 (split_size_lt hN hl).le)
  have hs := zero_lt_one.trans_le (scale_one hn)
  refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hs.le _)).trans ?_
  have h := mul_le_mul_of_nonneg_left (crowded_bound hn ht)
    (mul_nonneg (front_nn N) (show (0:ℝ) ≤ 2*N by positivity))
  exact le_trans (le_of_eq (by ring)) h

theorem crowded_total {N : ℕ} (hN : 32 ≤ N) :
    (∑ t ∈ crowded N, |contribution N t|) * scale N ≤ constantLoss * budget N := by
  have hn : 1 ≤ N := by omega
  have hs := zero_lt_one.trans_le (scale_one hn)
  have hh := sum_le_sum (fun t ht => crowded_term hN ht)
  rw [← sum_mul,← mul_sum] at hh
  have hu : (∑ t ∈ crowded N, major t) ≤ scale N^313 :=
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans split_subset)
      (fun t _ _ => by unfold major; positivity)).trans (major_sum hn)
  apply le_of_mul_le_mul_right _ (pow_pos hs 383)
  rw [mul_assoc, ← pow_succ' (scale N) 383]
  refine hh.trans ((mul_le_mul (front_bound hn) hu (sum_nonneg
    (fun t _ => by unfold major; positivity))
      (mul_nonneg (mul_nonneg constantLoss_pos.le (budget_nn N)) (pow_nonneg hs.le _))).trans ?_)
  rw [mul_assoc _ (scale N^70),← pow_add]

lemma endpoint_eventually :
    ∀ᶠ N in atTop, ∀ t ∈ splitSupport N,
      312 ≤ (N:ℝ) / size t / scale N^1608 := by
  have ht : Tendsto (fun n => scale n / 40) atTop atTop :=
    scale_top.atTop_div_const (by norm_num : (0:ℝ)<40)
  have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1608).comp ht
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let c : ℝ := 312 * 40^1608
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [hu.eventually (gt_mem_nhds (one_div_pos.mpr hc)),
    hlog.eventually (eventually_ge_atTop (100*(Real.log 2 + Real.log 4 + 5))),
    eventually_ge_atTop 1] with N he hl hn
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0<N from hn)
  have hs := zero_lt_one.trans_le (scale_one hn)
  have hb : (312:ℝ)*scale N^1608 ≤ Real.exp (scale N / 40) := by
    change (scale N / 40)^1608 * Real.exp (-(scale N / 40)) < 1 / c at he
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (Real.exp_pos _) hc,one_mul] at he
    have hh : (scale N / 40)^1608 * c = 312 * scale N^1608 := by
      unfold c
      rw [mul_left_comm,← mul_pow,div_mul_cancel₀ _ (by norm_num)]
    exact hh.symm.le.trans he.le
  have hd : scale N / 40 + 33/40 * Real.log (2*N) ≤ Real.log N := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    unfold scale
    linarith only [hl,Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num),
      Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  intro t ht'
  have hq : (0:ℝ) < size t := by exact_mod_cast split_size_pos ht'
  rw [le_div_iff₀ (pow_pos hs _),le_div_iff₀ hq]
  refine (mul_le_mul hb (modulus_bound (mem_filter.mp (split_sub ht')).1) hq.le
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr hd).trans (Real.exp_log hn0).le

end
#print axioms crowded_total
#print axioms endpoint_eventually
end TwinPrimes.H1Record156.Selberg
