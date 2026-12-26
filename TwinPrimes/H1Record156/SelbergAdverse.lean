import TwinPrimes.H1Record156.SelbergTransfer

/-! # A necessary concentration of one-sided prime biases -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

/-- Only harmful discrepancies, after summing all shifts and classes. -/
def classLoss (N : ℕ) (t : Finset ℕ) :=
  if B N t < 0 then classError N t else if B N t = 0 then 0 else -classError N t

def largeLoss (N : ℕ) (t : Finset ℕ) : Prop :=
  34 * 33^t.card * threshold N (size t) < classLoss N t

def harmful (N : ℕ) := (exceptional N).filter
  (fun t => 34 * 33^t.card * threshold N (size t) < classLoss N t)

def density (s : Finset (Finset ℕ)) : ℝ := ∑ t ∈ s, ((size t).totient:ℝ)⁻¹

lemma loss_identity (N : ℕ) (t : Finset ℕ) :
    -contribution N t = |B N t| * classLoss N t := by
  unfold classLoss contribution
  split
  · rename_i h
    rw [abs_of_neg h,neg_mul]
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h)]
    split
    · rename_i he
      simp [he]
    · rw [mul_neg]

lemma harmful_neg {N : ℕ} {t : Finset ℕ} (ht : t ∈ harmful N) :
    contribution N t < 0 := by
  have ha := (mem_filter.mp ht).2
  have hp : 0 ≤ threshold N (size t) := by
    exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Even.pow_nonneg (by decide : Even 1608) _)
  have hh : 0 < classLoss N t := lt_of_le_of_lt (by positivity) ha
  have hb : B N t ≠ 0 := by
    intro he
    simp [classLoss,he] at hh
  rw [← neg_pos,loss_identity]
  exact mul_pos (abs_pos.mpr hb) hh

lemma minor_loss {N : ℕ} (hn : 1 ≤ N) {t : Finset ℕ} (ht : t ∈ sparse N)
    (hu : ¬ largeLoss N t) :
    -contribution N t * scale N^2 ≤ constantLoss * budget N * (size t:ℝ)⁻¹ := by
  have hs := zero_lt_one.trans_le (scale_one hn)
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0<N from hn)
  obtain ⟨hl,ht⟩ := mem_filter.mp ht
  have hq : (0:ℝ) < size t := by exact_mod_cast split_size_pos hl
  have hp : 0 ≤ threshold N (size t) := by unfold threshold; positivity
  have hb : -contribution N t ≤ front N * (99^t.card * threshold N (size t)) := by
    rw [loss_identity]
    refine (mul_le_mul_of_nonneg_left (not_lt.mp hu) (abs_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (B_bound hl) (by positivity)).trans ?_
    rw [show (99:ℝ) = 3*33 by norm_num,mul_pow,front]
    exact le_of_eq (by ring)
  have hc := hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hp) (front_nn N))
  have hd : -contribution N t ≤ (front N * (2*N)) *
      (scale N^1536 * (threshold N (size t) / N)) := by
    refine hc.trans ?_
    have h := front_nn N
    field_simp
    linarith only [mul_nonneg h hp]
  unfold threshold at hd
  refine (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (front_bound hn)
    (by positivity : 0 ≤ scale N^1536 * (N / (size t:ℝ) / scale N^1608 / N))) (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

lemma sparse_loss {N : ℕ} (hn : 32 ≤ N) {t : Finset ℕ} (ht : t ∈ sparse N) :
    |contribution N t| ≤ constantLoss * budget N * scale N^1606 * ((size t).totient:ℝ)⁻¹ := by
  obtain ⟨hl,ht⟩ := mem_filter.mp ht
  have h0 := split_size_pos hl
  have hh : |contribution N t| ≤ front N * (99^t.card * (2*N / ((size t).totient:ℝ))) :=
    signed_term hl _ (by positivity) (fun _ _ _ _ => ap_trivial h0 (split_size_lt hn hl).le)
  have hs := zero_lt_one.trans_le (scale_one (show 1 ≤ N by omega))
  refine hh.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (by positivity : (0:ℝ) ≤ 2*N / ((size t).totient:ℝ))) (front_nn N)).trans ?_)
  have ha := mul_le_mul_of_nonneg_right (front_bound (show 1 ≤ N by omega))
    (show 0 ≤ scale N ^ 1536 * ((size t).totient:ℝ)⁻¹ by positivity)
  simp only [div_eq_mul_inv]
  convert ha using 1 <;> ring

theorem residual_lower {N : ℕ} (hn : 32 ≤ N) :
    -residual N * scale N ≤ constantLoss * budget N *
      (1 + scale N^1607 * density (harmful N)) := by
  have h1 : 1 ≤ N := by omega
  have hs := zero_lt_one.trans_le (scale_one h1)
  let s := (exceptional N).filter (fun t => ¬ 34 * 33^t.card * threshold N (size t) < classLoss N t)
  have hu : (∑ t ∈ s, (size t:ℝ)⁻¹) ≤ scale N := by
    refine (sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (exceptional_sub.trans split_subset)) (fun _ _ _ => by positivity)).trans ?_
    rw [Z_sum]
    exact Z_bound h1
  have ha : (∑ t ∈ s, -contribution N t) * scale N ≤ constantLoss * budget N := by
    have hh := sum_le_sum (s := s) fun t ht =>
      minor_loss h1 (mem_filter.mp (mem_filter.mp ht).1).1 (mem_filter.mp ht).2
    rw [← sum_mul,← mul_sum] at hh
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc,← sq]
    exact hh.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg constantLoss_pos.le (budget_nn N)))
  have hb : (∑ t ∈ harmful N, -contribution N t) ≤
      constantLoss * budget N * scale N^1606 * density (harmful N) := by
    rw [density,mul_sum]
    exact sum_le_sum fun t ht => (neg_le_abs _).trans
      (sparse_loss hn (mem_filter.mp (mem_filter.mp ht).1).1)
  have he : -residual N = (∑ t ∈ harmful N, -contribution N t) + ∑ t ∈ s, -contribution N t := by
    unfold harmful s residual
    rw [sum_filter_add_sum_filter_not,sum_neg_distrib]
  rw [he,add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right hb hs.le) ha).trans (le_of_eq (by ring))

theorem failure_density :
    ∀ᶠ N in atTop, signedError N ≤ -(3/400)*budget N →
      1 < scale N^1607 * density (harmful N) := by
  filter_upwards [residual_small (by norm_num : (0:ℝ) < 1/400),margin_eventually,
    eventually_ge_atTop 32,scale_top.eventually (eventually_gt_atTop (400*constantLoss))]
    with N he hm hn hs
  intro hf
  by_contra! h
  have ha := (residual_lower hn).trans (mul_le_mul_of_nonneg_left (add_le_add_right h 1)
    (mul_nonneg constantLoss_pos.le (budget_nn N)))
  have hb : (1/200)*budget N < -residual N := by linarith only [hf,(abs_lt.mp he).1]
  have hc := mul_lt_mul_of_pos_right hb (zero_lt_one.trans_le (scale_one (by omega : 1 ≤ N)))
  linarith only [ha,hc,mul_lt_mul_of_pos_right hs hm.1]

end
#print axioms harmful_neg
#print axioms minor_loss
#print axioms residual_lower
#print axioms failure_density
end TwinPrimes.H1Record156.Selberg
