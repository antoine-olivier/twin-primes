import TwinPrimes.H1Record156.SelbergSquare

namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def size (d : Finset ℕ) := ∏ p ∈ d, p
def L : ℕ := ⌈Real.exp (20*Real.log 50000)⌉₊
def A := (L:ℝ) * Real.log 50000

theorem size_exp {d : Finset ℕ} (h : ∀ p ∈ d, Nat.Prime p) :
    (size d:ℝ) = Real.exp (ell d) := by
  rw [size,Nat.cast_prod,ell,Real.exp_sum]
  exact prod_congr rfl fun p hp => (Real.exp_log (by exact_mod_cast (h p hp).pos :
    (0:ℝ) < p)).symm

lemma power_cost {d : Finset ℕ} (h : ∀ p ∈ d, Nat.Prime p) :
    (50000:ℝ)^d.card ≤ Real.exp (A + ell d / 20) := by
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  let S := d.filter (fun p => p < L)
  have hc : S.card ≤ L := by
    simpa using card_le_card (show S ⊆ range L from fun _ hp =>
      mem_range.mpr (mem_filter.mp hp).2)
  have hsmall : (∑ p ∈ S, Real.log 50000) ≤ A := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (Real.log_nonneg (by norm_num))
  refine le_trans ?_ (add_le_add hsmall le_rfl)
  unfold S ell
  rw [sum_filter,sum_div,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  split
  · exact le_add_of_nonneg_right (div_nonneg (log_nn (h p hp)) (by norm_num))
  · rename_i hn
    have hu := (Nat.le_ceil (Real.exp (20*Real.log 50000))).trans
      (show (L:ℝ) ≤ p by exact_mod_cast not_lt.mp hn)
    linarith only [Real.log_le_log (Real.exp_pos _) hu,Real.log_exp (20*Real.log 50000)]

lemma support_card {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (T : ℝ) :
    (((P.powerset.filter (fun d => ell d ≤ T)).card):ℝ) ≤ Real.exp T := by
  let S := P.powerset.filter (fun d => ell d ≤ T)
  have hp (d : Finset ℕ) (hd : d ∈ S) : ∀ p ∈ d, Nat.Prime p :=
    fun p h => hP p (mem_powerset.mp (mem_filter.mp hd).1 h)
  have hc : S.card ≤ (Icc 1 ⌊Real.exp T⌋₊).card := by
    refine card_le_card_of_injOn size ?_ ?_
    · intro d hd
      exact mem_Icc.mpr ⟨prod_pos fun p h => (hp d hd p h).pos,
        Nat.le_floor (by rw [size_exp (hp d hd)]; exact Real.exp_le_exp.mpr (mem_filter.mp hd).2)⟩
    · intro d hd e he hh
      exact (Nat.primeFactors_prod (hp d hd)).symm.trans
        ((congrArg Nat.primeFactors hh).trans (Nat.primeFactors_prod (hp e he)))
  have ht : S.card ≤ ⌊Real.exp T⌋₊ := by simpa using hc
  exact le_trans (by exact_mod_cast ht : (S.card:ℝ) ≤ ⌊Real.exp T⌋₊)
    (Nat.floor_le (Real.exp_pos _).le)

def totalCost (P : Finset ℕ) (T : ℝ) :=
  ∑ d ∈ P.powerset, coeff T d * 50000^d.card

lemma totalCost_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {T : ℝ} (ht : 0 ≤ T) :
    totalCost P T ≤ T * Real.exp (A + 21/20*T) := by
  let S := P.powerset.filter (fun d => ell d ≤ T)
  have he : totalCost P T = ∑ d ∈ S, coeff T d * 50000^d.card := by
    symm
    refine sum_subset (filter_subset _ _) fun d hd h => ?_
    have hl : T ≤ ell d := le_of_not_ge (fun hh => h (mem_filter.mpr ⟨hd,hh⟩))
    simp [coeff,ramp,max_eq_left (sub_nonpos.mpr hl)]
  rw [he]
  calc
    _ ≤ ∑ _d ∈ S, T * Real.exp (A + T/20) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hs,hd⟩ := mem_filter.mp hd
      have h := mem_powerset.mp hs
      exact mul_le_mul (max_le ht (sub_le_self _ (ell_nn hP h)))
        ((power_cost (fun p hp => hP p (h hp))).trans
          (Real.exp_le_exp.mpr (by linarith))) (by positivity) ht
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hb : 0 ≤ T * Real.exp (A+T/20) := by positivity
      refine (mul_le_mul_of_nonneg_right (support_card hP T) hb).trans ?_
      rw [show A + 21/20*T = T + (A+T/20) by ring,Real.exp_add T (A+T/20)]
      exact le_of_eq (by ring)

theorem cost_eventually :
    ∀ᶠ N : ℕ in atTop, totalCost (primesTo N) (cutoff N) ^ 2 ≤ budget N / 400 := by
  have ht : Tendsto (fun N : ℕ => Real.log (2*N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [ht.eventually (eventually_ge_atTop (100*(Real.log 800 + 2*A))),
    ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hL hpos hn
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hc : 0 ≤ cutoff N := mul_nonneg (by norm_num : (0:ℝ) ≤ 33/80) hpos.le
  have he : Real.exp (A + 21/20*cutoff N)^2 ≤ (N:ℝ)/400 := by
    rw [sq,← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 400)]
    have h : Real.log 800 + (A + 21/20*cutoff N + (A + 21/20*cutoff N)) ≤
        Real.log (2*N) := by unfold cutoff; linarith only [hL,hpos]
    have hh := Real.exp_le_exp.mpr h
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 800),
      Real.exp_log (by positivity)] at hh
    linarith only [hh]
  have hm := M_lower N
  rw [ramp,max_eq_right hc] at hm
  have hh : 0 ≤ totalCost (primesTo N) (cutoff N) :=
    sum_nonneg fun d _ => mul_nonneg (le_max_left _ _) (by positivity)
  refine (pow_le_pow_left₀ hh (totalCost_le (primesTo_prime N) hc) 2).trans ?_
  rw [mul_pow,budget]
  refine (mul_le_mul hm he (sq_nonneg _) ((sq_nonneg _).trans hm)).trans ?_
  exact le_of_eq (by ring)

end
#print axioms cost_eventually
end TwinPrimes.H1Record156.Selberg
