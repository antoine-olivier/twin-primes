import TwinPrimes.H1Record156.SelbergBase
import TwinPrimes.H1Record156.SelbergMoments

/-! # Explicit positive main-term margin for the 34-shift square -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

def smallLoss := ∑ p ∈ (range 115634).filter Nat.Prime, Real.log p / (3401/100)
def loss := (136/3) * smallLoss + (136/9 - (136/3)/(3401/100)) * (3/(3701/100)) * K

lemma drift_lower {d : Finset ℕ} (hd : ∀ p ∈ d, Nat.Prime p) :
    ell d / (3401/100) ≤ drift d + smallLoss := by
  let S := d.filter (fun p => p < 115634)
  have he : (∑ p ∈ S, Real.log p / (3401/100)) ≤ smallLoss := by
    unfold smallLoss
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
      div_nonneg (log_nn (mem_filter.mp hp).2) (by norm_num))
    exact fun p hp => mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hp).2,
      hd p (mem_filter.mp hp).1⟩
  refine le_trans ?_ (add_le_add le_rfl he)
  unfold S drift ell
  rw [sum_div,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := hd p hp
  split
  · exact le_add_of_nonneg_left (mul_nonneg (delta_bounds h).1 (log_nn h))
  · rename_i hge
    have hu : ((bad p).card:ℝ) ≤ 34 := by exact_mod_cast (sizes h).2.2
    have hl : (0:ℝ) < (bad p).card := by exact_mod_cast (show 0 < (bad p).card from (sizes h).1)
    have hpp : (115634:ℝ) ≤ p := by exact_mod_cast not_lt.mp hge
    have ha : (1:ℝ)/(3401/100) ≤ delta p := by
      unfold delta
      linarith only [one_div_le_one_div_of_le hl hu,
        one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 115634) hpp]
    rw [add_zero, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using ha) (log_nn h)

def primeModel (P : Finset ℕ) (T : ℝ) :=
  ∑ d ∈ P.powerset, mass d * ramp (T - ell d) * row P d T

lemma primesTo_prime (N : ℕ) : ∀ p ∈ primesTo N, Nat.Prime p :=
  fun _ hp => (mem_filter.mp hp).2

theorem primeModel_lower {N : ℕ} {T : ℝ} (hT : T ≤ (harmonic N : ℝ)) :
    ((272/3)/(3701/100)*T-loss) * moment (primesTo N) T 2 ≤ 34 * primeModel (primesTo N) T := by
  let P := primesTo N
  have hP := primesTo_prime N
  have hrow (d : Finset ℕ) (hd : d ∈ P.powerset) :
      ((136/3)/(3401/100)*T - (136/3)*smallLoss) * (mass d * ramp (T-ell d)^2) +
      (136/9-(136/3)/(3401/100)) * (mass d * ramp (T-ell d)^3) ≤
      34 * (mass d * ramp (T-ell d) * row P d T) := by
    have hs := mem_powerset.mp hd
    have hm := mass_pos hP hs
    have hdr := drift_lower (fun p hp => hP p (hs hp))
    rcases le_total (T-ell d) 0 with h|h
    · simp [ramp,max_eq_left h]
    rw [show ramp (T-ell d) = T-ell d from max_eq_right h]
    have hz := mul_nonneg (by norm_num : (0:ℝ) ≤ 4/3) h
    have hr := row_tangent hP (fun _ hx => row_base hT hx hz) hs le_rfl
    have hh := mul_le_mul_of_nonneg_left hdr h
    have hv : ((136/3)/(3401/100)*T-(136/3)*smallLoss)*(T-ell d)^2 + (136/9-(136/3)/(3401/100))*(T-ell d)^3 ≤
        34 * ((T-ell d)*row P d T) := by
      have hh' : ((136/3)/(3401/100)*T-(136/3)*smallLoss)*(T-ell d) + (136/9-(136/3)/(3401/100))*(T-ell d)^2 ≤
          34 * row P d T := by
        change _ ≤ row P d T at hr
        linarith only [hr,hh]
      linarith only [mul_le_mul_of_nonneg_left hh' h]
    linarith only [mul_le_mul_of_nonneg_left hv hm.le]
  have hsum : ((136/3)/(3401/100)*T-(136/3)*smallLoss)*moment P T 2 + (136/9-(136/3)/(3401/100))*moment P T 3 ≤
      34 * primeModel P T := by
    rw [moment,moment,primeModel,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum hrow
  have hu : (T-K) * moment P T 2 ≤ (3701/100)/3 * moment P T 3 := moment_bound hP T
  unfold loss
  change _ * moment P T 2 ≤ 34 * primeModel P T
  linarith only [hu,hsum]

def cutoff (N : ℕ) := 33/80 * Real.log (2*N)
def M (N : ℕ) := moment (primesTo N) (cutoff N) 2
def J (N : ℕ) := primeModel (primesTo N) (cutoff N)
def budget (N : ℕ) := (N:ℝ) * M N

lemma cutoff_upper (N : ℕ) : cutoff N ≤ (harmonic N : ℝ) := by
  by_cases hn : N = 0
  · simp [hn,cutoff]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h0 : 0 < (N:ℝ) := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ (N:ℝ) + 1 by linarith)
  have h' := Real.log_le_log h0 (show (N:ℝ) ≤ N + 1 by linarith)
  have h'' := log_add_one_le_harmonic N
  push_cast at h''
  unfold cutoff
  rw [Real.log_mul (by norm_num) h0.ne']
  linarith only [h,h',h'',Real.log_nonneg (show (1:ℝ) ≤ N+1 by linarith)]

theorem M_lower (N : ℕ) : ramp (cutoff N)^2 ≤ M N := by
  have h := single_le_sum (s := (primesTo N).powerset)
    (f := fun d => mass d * ramp (cutoff N - ell d)^2)
    (fun d hd => mul_nonneg (mass_pos (primesTo_prime N) (mem_powerset.mp hd)).le
      (sq_nonneg _)) (empty_mem_powerset (primesTo N))
  simpa only [M,moment,mass,ell,prod_empty,sum_empty,sub_zero,one_mul] using h

theorem margin_eventually :
    ∀ᶠ N : ℕ in atTop, 0 < budget N ∧
      (101/100) * budget N ≤ 34 * ((9999/10000)*(N:ℝ) / Real.log (2*N)) * J N := by
  have ht : Tendsto (fun N : ℕ => Real.log (2*N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [ht.eventually (eventually_ge_atTop (10000*loss)), ht.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with N hL hpos hn
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hm : 0 < M N := lt_of_lt_of_le (pow_pos
    (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 33/80) hpos) (le_max_right _ _)) 2) (M_lower N)
  refine ⟨mul_pos hn0 hm,?_⟩
  have h := primeModel_lower (cutoff_upper N)
  change ((272/3)/(3701/100) * (33/80 * Real.log (2*N))-loss) * M N ≤ 34 * J N at h
  have ha : 101/100 * Real.log (2*N) ≤
      9999/10000 * ((272/3)/(3701/100) * (33/80 * Real.log (2*N))-loss) := by linarith only [hL,hpos]
  have hb : (101/100 * Real.log (2*N)) * M N ≤ 9999/10000 * (34 * J N) := by
    linarith only [mul_le_mul_of_nonneg_right ha hm.le,h]
  unfold budget
  rw [← mul_div_assoc,div_mul_eq_mul_div (34 * _) _ (J N),le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left hb hn0.le]

end
#print axioms primeModel_lower
#print axioms margin_eventually
end TwinPrimes.H1Record156.Selberg
