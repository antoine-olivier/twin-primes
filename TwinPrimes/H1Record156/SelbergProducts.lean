import TwinPrimes.H1Record156.SelbergSupport
import TwinPrimes.H1Record156.SelbergEuler

namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def cushion : ℝ := 35^1190
lemma cushion_pos : 0 < cushion := by unfold cushion; positivity

theorem scale_one {N : ℕ} (hn : 1 ≤ N) : 1 ≤ scale N :=
  (Z_one _).trans (Z_bound hn)

lemma scale_top : Tendsto scale atTop atTop := by
  have h : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.eventually (eventually_ge_atTop ((b-2)/4-(Real.log 4+4)))] with n hn
  unfold scale
  linarith only [hn]

lemma a35 {p : ℕ} (hp : p.Prime) (hl : 1190 ≤ p) : a p ≤ 35 / (p:ℝ) := by
  have h : ((bad p).card:ℝ) ≤ 34 := by exact_mod_cast (sizes hp).2.2
  have h' : (1190:ℝ) ≤ p := by exact_mod_cast hl
  rw [a,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [h,h',mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) p)]

theorem amp_bound {N : ℕ} (hn : 1 ≤ N) :
    amp (primesTo N) ≤ cushion * scale N ^ 35 := by
  let P := primesTo N
  let g (p : ℕ) := if p < 1190 then (35:ℝ) else 1
  have hb : (∏ p ∈ P, g p) ≤ cushion := by
    unfold g cushion
    rw [← prod_filter,prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    simpa using card_le_card (show P.filter (fun p => p < 1190) ⊆ range 1190 from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
  have hz : 0 ≤ Z P := zero_le_one.trans (Z_one _)
  refine le_trans ?_ (mul_le_mul hb (pow_le_pow_left₀ hz (Z_bound hn) 35)
    (pow_nonneg hz _) cushion_pos.le)
  unfold Z amp
  rw [← prod_pow,← prod_mul_distrib]
  refine prod_le_prod (fun p hp => add_nonneg zero_le_one (a_pos (primesTo_prime N p hp)).le) ?_
  intro p h
  have hp := primesTo_prime N p h
  unfold g
  split
  · have hq : (1:ℝ) ≤ (p:ℝ)-(bad p).card := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show 1 + (bad p).card ≤ p by have := (sizes hp).2.1; omega)
    have hu : a p ≤ 34 := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hq)).mpr
      (by linarith [show ((bad p).card:ℝ) ≤ 34 by exact_mod_cast (sizes hp).2.2])
    have hh := one_le_pow₀ (show (1:ℝ) ≤ 1+(p:ℝ)⁻¹ by
      exact le_add_of_nonneg_right (by positivity)) (n := 35)
    linarith only [hu,hh]
  · rename_i h
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ (p:ℝ)⁻¹ by
      linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]) 35
    have hu := a35 hp (not_lt.mp h)
    rw [div_eq_mul_inv] at hu
    norm_num at hh
    linarith only [hu,hh]

private lemma fifth {x : ℝ} (h : 2 ≤ x) : 1+5/(x-1) ≤ (1+x⁻¹)^5 := by
  have hx : 0 < x := by linarith
  have ha : 0 < x-1 := by linarith
  have hi : 0 ≤ x⁻¹ := by positivity
  have hh : 1+5/(x-1) ≤ 1+5*x⁻¹+10*(x⁻¹)^2 := by
    field_simp
    linarith only [h]
  refine hh.trans ?_
  linarith only [pow_nonneg hi 3,pow_nonneg hi 4,pow_nonneg hi 5]

lemma factor313 {p : ℕ} (hp : p.Prime) :
    1+313/(p.totient:ℝ) ≤ (1+(p:ℝ)⁻¹)^313 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hx : 0 < (p:ℝ) := by linarith
  have ha : 0 < (p:ℝ)-1 := by linarith
  have hu : ∀ n : ℕ, 1 + ((n:ℝ)+5)/((p:ℝ)-1) ≤ (1+(p:ℝ)⁻¹)^(n+5) := by
    intro n
    induction n with
    | zero => simpa using fifth h
    | succ n ih =>
      rw [Nat.succ_add,pow_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
      field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) n]
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  simpa only [show (308:ℕ)+5 = 313 from rfl,show (↑(308:ℕ):ℝ)+5 = 313 by norm_num] using hu 308

def major (t : Finset ℕ) := (313:ℝ)^t.card / (size t).totient

theorem major_sum {N : ℕ} (hn : 1 ≤ N) :
    (∑ t ∈ (primesTo N).powerset, major t) ≤ scale N ^ 313 := by
  have hP := primesTo_prime N
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans (Z_one _)) (Z_bound hn) 313)
  have hp : (∏ p ∈ primesTo N, (313/(p.totient:ℝ)+1)) ≤ Z (primesTo N)^313 := by
    unfold Z
    rw [← prod_pow]
    refine prod_le_prod (fun p _ => by positivity) fun p hp => ?_
    rw [add_comm]
    exact factor313 (hP p hp)
  refine le_trans (le_of_eq ?_) hp
  rw [prod_add]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_const_one,mul_one,prod_div_distrib,prod_const,major,
    totient_size (fun p h => hP p (mem_powerset.mp ht h)),Nat.cast_prod]

lemma split_subset {N : ℕ} : splitSupport N ⊆ (primesTo N).powerset :=
  fun _ ht => (mem_erase.mp (mem_filter.mp (mem_filter.mp (split_sub ht)).1).1).2

def crowded (N : ℕ) := (splitSupport N).filter
  (fun t => scale N ^ 1536 < (99:ℝ)^t.card)

def sparse (N : ℕ) := (splitSupport N).filter
  (fun t => (99:ℝ)^t.card ≤ scale N ^ 1536)

lemma crowded_bound {N : ℕ} (hn : 1 ≤ N) {t : Finset ℕ} (ht : t ∈ crowded N) :
    (99:ℝ)^t.card / (size t).totient * scale N ^ 384 ≤ major t := by
  have hs : 0 < scale N := zero_lt_one.trans_le (scale_one hn)
  have hx : scale N ^ 384 ≤ (79/25:ℝ)^t.card := by
    by_contra! h
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 99)
      (by norm_num : (99:ℝ) ≤ (79/25:ℝ)^4) t.card
    rw [← pow_mul, Nat.mul_comm, pow_mul] at hu
    have hb := pow_le_pow_left₀ (by positivity) h.le 4
    rw [← pow_mul (scale N)] at hb
    exact (mem_filter.mp ht).2.not_ge (hu.trans hb)
  rw [major,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (99:ℝ)^t.card)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end
#print axioms amp_bound
#print axioms major_sum
#print axioms crowded_bound
end TwinPrimes.H1Record156.Selberg
