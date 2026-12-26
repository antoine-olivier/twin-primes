import TwinPrimes.H1Record156.SelbergKernel
import TwinPrimes.H1Record156.PrimeSupply

namespace TwinPrimes.H1Record156.Selberg
open Finset Chebyshev
noncomputable section

lemma prime_sum_le_psi {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    (∑ p ∈ S, if p ≤ m then Real.log p else 0) ≤ psi m := by
  rw [← sum_filter]
  refine le_trans ?_ (theta_le_psi _)
  rw [theta, Nat.floor_natCast]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
    Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le))
  intro p hp
  obtain ⟨hs,hm⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hS p hs).pos,hm⟩,hS p hs⟩

lemma prime_floor_le {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    (∑ p ∈ S, (↑(N/p):ℝ) * Real.log p) ≤ (N:ℝ) * Real.log N := by
  have he (p : ℕ) (hp : p ∈ S) :
      (↑(N/p):ℝ) * Real.log p =
        ∑ d ∈ Icc 1 N, if p ≤ N/d then Real.log p else 0 := by
    have hs : (Icc 1 N).filter (fun d => p ≤ N/d) = Icc 1 (N/p) := by
      ext d
      rw [mem_filter, mem_Icc, mem_Icc]
      constructor
      · rintro ⟨⟨hl,_⟩,hd⟩
        exact ⟨hl, (Nat.le_div_iff_mul_le (hS p hp).pos).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hl).mp hd)⟩
      · rintro ⟨hl,hd⟩
        exact ⟨⟨hl, hd.trans (Nat.div_le_self _ _)⟩,
          (Nat.le_div_iff_mul_le hl).mpr
            (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (hS p hp).pos).mp hd)⟩
    rw [← sum_filter,hs,sum_const,nsmul_eq_mul]
    simp
  rw [sum_congr rfl he, sum_comm]
  refine le_trans (sum_le_sum fun d _ => prime_sum_le_psi hS (N/d)) ?_
  rw [sum_psi_floor]
  by_cases hn : N = 0
  · simp [hn]
  have h := Real.log_le_log (show (0:ℝ) < N.factorial by exact_mod_cast Nat.factorial_pos N)
    (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
  rwa [Real.log_pow] at h

theorem mertens_upper {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {x : ℝ} (hx : 0 ≤ x)
    (hl : ∀ p ∈ S, Real.log (p:ℕ) ≤ x) :
    (∑ p ∈ S, Real.log p / p) ≤ x + (Real.log 4 + 4) := by
  let N := ⌊Real.exp x⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using Real.one_le_exp hx)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hu : Real.log N ≤ x := (Real.log_le_iff_le_exp hn).mpr (Nat.floor_le (Real.exp_pos _).le)
  have hs : (∑ p ∈ S, Real.log p) ≤ (Real.log 4+4)*N := by
    have hb (p : ℕ) (hp : p ∈ S) : p ≤ N := Nat.le_floor
      ((Real.log_le_iff_le_exp (by exact_mod_cast (hS p hp).pos : (0:ℝ)<p)).mp (hl p hp))
    have ht := prime_sum_le_psi hS N
    rw [sum_congr rfl (fun p hp => ite_eq_left (hb p hp))] at ht
    exact ht.trans (psi_le_const_mul_self hn.le)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, ((↑(N/p):ℝ) * Real.log p + Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      have hp0 : (0:ℝ) < p := by exact_mod_cast (hS p hp).pos
      have hh : (N:ℝ)/p < ↑(N/p) + (1:ℝ) := (div_lt_iff₀ hp0).mpr
        (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ N (hS p hp).pos)
      have hm := mul_le_mul_of_nonneg_right hh.le
        (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hS p hp).one_lt.le))
      rw [add_mul,one_mul,div_mul_eq_mul_div] at hm
      rwa [← mul_div_assoc]
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [hs,prime_floor_le hS N, mul_le_mul_of_nonneg_left hu hn.le]

def smallCost := ∑ p ∈ (range 115634).filter Nat.Prime, a p * Real.log p
def C := smallCost + (3401/100) * (Real.log 4+4)

theorem a_log_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ a p * Real.log p :=
  mul_nonneg (a_pos hp).le (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

lemma C_nonneg : 0 ≤ C := by
  have hc : 0 ≤ smallCost := sum_nonneg fun p hp => a_log_nonneg (mem_filter.mp hp).2
  unfold C
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

lemma large_a {p : ℕ} (hp : p.Prime) (hl : 115634 ≤ p) : a p ≤ (3401/100) / (p:ℝ) := by
  have h : ((bad p).card:ℝ) ≤ 34 := by exact_mod_cast (sizes hp).2.2
  have h' : (115634:ℝ) ≤ p := by exact_mod_cast hl
  rw [a,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [h,h',mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) p)]

theorem local_cdf {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {x : ℝ} (hx : 0 ≤ x) :
    (∑ p ∈ P with Real.log (p:ℕ) ≤ x, a p * Real.log p) ≤ (3401/100)*x + C := by
  let S := P.filter (fun p => Real.log (p:ℕ) ≤ x)
  have hs : ∀ p ∈ S, Nat.Prime p := fun p hp => hP p (mem_filter.mp hp).1
  rw [← sum_filter_add_sum_filter_not S (fun p => p < 115634)]
  have h1 : (∑ p ∈ S with p < 115634, a p * Real.log p) ≤ smallCost := by
    unfold smallCost
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hp).2, hs p (mem_filter.mp hp).1⟩
    · exact fun p hp _ => a_log_nonneg (mem_filter.mp hp).2
  let L := S.filter (fun p => ¬ p < 115634)
  have h2 := mertens_upper (S := L) (fun p hp => hs p (mem_filter.mp hp).1) hx
    (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
  have h3 : (∑ p ∈ L, a p * Real.log p) ≤ (3401/100) * (∑ p ∈ L, Real.log p / p) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h := hs p (mem_filter.mp hp).1
    rw [← mul_div_assoc, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (large_a h (not_lt.mp (mem_filter.mp hp).2))
      (Real.log_nonneg (by exact_mod_cast h.one_lt.le))
  unfold C
  change _ + (∑ p ∈ L, a p * Real.log p) ≤ _
  linarith only [h1,h2,h3]

end
#print axioms local_cdf
end TwinPrimes.H1Record156.Selberg
