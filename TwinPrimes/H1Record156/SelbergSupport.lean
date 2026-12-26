import TwinPrimes.H1Record156.SelbergCRT

/-! # Exact support of the folded coefficients and an Euler majorant -/
namespace TwinPrimes.H1Record156.Selberg
open Finset
noncomputable section

def splits (N : ℕ) (t : Finset ℕ) : Prop :=
  ∃ u ⊆ t, ell u < cutoff N ∧ ell (t \ u) < cutoff N

def splitSupport (N : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (oddSupport N).filter (splits N)

theorem B_zero {N : ℕ} {t : Finset ℕ} (ht : ¬ splits N t) : B N t = 0 := by
  unfold B quad
  refine sum_eq_zero fun d hd => sum_eq_zero fun e he => ?_
  have hP := primesTo_prime N
  have hd' := mem_powerset.mp hd
  have he' := mem_powerset.mp he
  by_cases hs : t ⊆ d ∪ e
  · have hh : cutoff N ≤ ell d ∨ cutoff N ≤ ell e := by
      by_contra! h
      have ht' : t \ (t ∩ d) ⊆ e := by
        intro p hp
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        exact (mem_union.mp (hs hp)).resolve_left (fun hm => hn (mem_inter.mpr ⟨hp,hm⟩))
      apply ht
      refine ⟨t ∩ d, inter_subset_left, lt_of_le_of_lt ?_ h.1, lt_of_le_of_lt ?_ h.2⟩
      · exact sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun p hp _ => log_nn (hP p (hd' hp)))
      · exact sum_le_sum_of_subset_of_nonneg ht' (fun p hp _ => log_nn (hP p (he' hp)))
    rcases hh with h|h <;> simp [coeff,ramp,max_eq_left (sub_nonpos.mpr h)]
  · simp [beta,hs]

theorem signed_split {N : ℕ} (hN : 32 ≤ N) :
    signedError N = ∑ t ∈ splitSupport N, B N t * classError N t := by
  classical
  rw [signed_classes hN]
  symm
  refine sum_subset (filter_subset _ _) fun t ht hn => ?_
  rw [B_zero (fun h => hn (mem_filter.mpr ⟨ht,h⟩)),zero_mul]

lemma split_sub {N : ℕ} {t : Finset ℕ} (ht : t ∈ splitSupport N) :
    t ∈ oddSupport N := by
  classical
  exact (mem_filter.mp ht).1

lemma split_small {N : ℕ} {t : Finset ℕ} (ht : t ∈ splitSupport N) :
    ∀ p ∈ t, Real.log p < cutoff N := by
  classical
  have hs : ∀ p ∈ t, Nat.Prime p := fun p hp => support_prime (mem_filter.mp (split_sub ht)).1 hp
  obtain ⟨u,hu,h1,h2⟩ := (mem_filter.mp ht).2
  intro p hp
  by_cases h : p ∈ u
  · exact lt_of_le_of_lt (single_le_sum (f := fun q : ℕ => Real.log q)
      (fun q hq => log_nn (hs q (hu hq))) h) h1
  · exact lt_of_le_of_lt (single_le_sum (f := fun q : ℕ => Real.log q)
      (fun q hq => log_nn (hs q (mem_sdiff.mp hq).1)) (mem_sdiff.mpr ⟨hp,h⟩)) h2

/-- Each prime has four states, according as it belongs to neither, either or both indices. -/
def entry (p : ℕ) (t d e : Finset ℕ) : ℝ :=
  if p ∈ t then
    if p ∈ d ∪ e then |jump (d ∩ e) p| else 0
  else if p ∈ d ∪ e then good (d ∩ e) p else 1

lemma beta_prod {d e t P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : d ⊆ P) (he : e ⊆ P) (ht : t ⊆ P) :
    |beta (d ∪ e) (d ∩ e) t| = ∏ p ∈ P, entry p t d e := by
  by_cases h : t ⊆ d ∪ e
  · rw [beta,ite_eq_left h,abs_mul,Finset.abs_prod,Finset.abs_prod]
    have hs := union_subset hd he
    have hu : (d ∪ e) \ t ⊆ P := (sdiff_subset).trans hs
    have hprod (s : Finset ℕ) (f : ℕ → ℝ) (hh : s ⊆ P) :
        (∏ p ∈ s, f p) = ∏ p ∈ P, if p ∈ s then f p else 1 := by
      rw [← prod_filter,show P.filter (fun p => p ∈ s) = s by
        ext p; rw [mem_filter]; exact ⟨And.right,fun a => ⟨hh a,a⟩⟩]
    rw [hprod t _ ht,hprod _ _ hu,← prod_mul_distrib]
    refine prod_congr rfl fun p hq => ?_
    have h0 : 0 ≤ good (d ∩ e) p := by
      unfold good
      split
      · exact sq_nonneg _
      · exact (a_pos (hp p hq)).le
    by_cases h1 : p ∈ t
    · simp [entry,h1,h h1]
    · simp [entry,h1,abs_of_nonneg h0]
  · obtain ⟨p,hp',hn⟩ := not_subset.mp h
    rw [prod_eq_zero (ht hp') (by simp [entry,hp',hn])]
    simp [beta,h]

lemma four_states (P : Finset ℕ) (f : ℕ → Prop → Prop → ℝ) :
    (∑ d ∈ P.powerset, ∑ e ∈ P.powerset, ∏ p ∈ P, f p (p ∈ d) (p ∈ e)) =
      ∏ p ∈ P, (f p False False + f p False True + (f p True False + f p True True)) := by
  classical
  have h2 (g : ℕ → Prop → ℝ) :
      (∑ d ∈ P.powerset, ∏ p ∈ P, g p (p ∈ d)) =
        ∏ p ∈ P, (g p False + g p True) := by
    conv_rhs => arg 2; ext p; rw [add_comm]
    rw [prod_add]
    refine sum_congr rfl fun d hd => ?_
    have hs := mem_powerset.mp hd
    rw [← prod_sdiff (f := fun p => g p (p ∈ d)) hs,mul_comm]
    congr 1
    · exact prod_congr rfl fun p hp => by simp [hp]
    · exact prod_congr rfl fun p hp => by simp [(mem_sdiff.mp hp).2]
  refine Eq.trans ?_ (h2 (fun p v => f p v False + f p v True))
  exact sum_congr rfl fun d _ => h2 (fun p v => f p (p ∈ d) v)

def amp (P : Finset ℕ) := ∏ p ∈ P, (1+a p)

theorem beta_bound {P t : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (ht : t ⊆ P) :
    (∑ d ∈ P.powerset, ∑ e ∈ P.powerset, |beta (d ∪ e) (d ∩ e) t|) ≤
      3^t.card * amp P ^2 := by
  classical
  let f (p : ℕ) (x y : Prop) : ℝ :=
    if p ∈ t then
      if x ∨ y then |(if x ∧ y then (1:ℝ) else -1) -
        (if x ∧ y then a p ^2 else a p)| else 0
    else if x ∨ y then (if x ∧ y then a p ^2 else a p) else 1
  have he : (∑ d ∈ P.powerset, ∑ e ∈ P.powerset, |beta (d ∪ e) (d ∩ e) t|) =
      ∑ d ∈ P.powerset, ∑ e ∈ P.powerset, ∏ p ∈ P, f p (p ∈ d) (p ∈ e) := by
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    rw [beta_prod hP (mem_powerset.mp hd) (mem_powerset.mp he) ht]
    exact prod_congr rfl fun p _ => by
      by_cases x : p ∈ d <;> by_cases y : p ∈ e <;> simp [f,entry,jump,good,x,y]
  have hc : (3:ℝ)^t.card = ∏ p ∈ P, if p ∈ t then (3:ℝ) else 1 := by
    rw [← prod_filter,show P.filter (fun p => p ∈ t) = t by
      ext p; rw [mem_filter]; exact ⟨And.right,fun a => ⟨ht a,a⟩⟩,prod_const]
  rw [he,four_states,hc,amp,← prod_pow,← prod_mul_distrib]
  refine prod_le_prod ?_ ?_
  · intro p hp
    have ha := a_pos (hP p hp)
    by_cases h : p ∈ t <;> simp [f,h] <;> positivity
  · intro p hp
    have ha := a_pos (hP p hp)
    by_cases h : p ∈ t
    · simp [f,h,abs_of_neg (show -1-a p < 0 by linarith)]
      have hh := abs_sub (1:ℝ) (a p ^ 2)
      rw [abs_one,abs_of_nonneg (sq_nonneg (a p))] at hh
      nlinarith
    · simp [f,h]
      exact le_of_eq (by ring)

theorem B_bound {N : ℕ} {t : Finset ℕ} (ht : t ∈ splitSupport N) :
    |B N t| ≤ M N * (3^t.card * amp (primesTo N)^2) := by
  have hp := primesTo_prime N
  have hs := mem_powerset.mp (mem_erase.mp (mem_filter.mp (mem_filter.mp (split_sub ht)).1).1).2
  have hm := M_lower N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (beta_bound hp hs) ((sq_nonneg _).trans hm))
  rw [mul_sum]
  unfold B quad
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  have ha (u : Finset ℕ) (hu : u ∈ (primesTo N).powerset) :
      0 ≤ coeff (cutoff N) u ∧ coeff (cutoff N) u ≤ ramp (cutoff N) :=
    ⟨le_max_left _ _,max_le_max le_rfl (sub_le_self _ (ell_nn hp (mem_powerset.mp hu)))⟩
  rw [abs_mul,abs_of_nonneg (mul_nonneg (ha d hd).1 (ha e he).1)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hm) (abs_nonneg _)
  rw [sq]
  exact mul_le_mul (ha d hd).2 (ha e he).2 (ha e he).1 ((ha d hd).1.trans (ha d hd).2)

end
#print axioms signed_split
#print axioms B_bound
end TwinPrimes.H1Record156.Selberg
