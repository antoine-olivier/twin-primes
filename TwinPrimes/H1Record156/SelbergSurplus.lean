import TwinPrimes.H1Record156.SelbergTransfer

/-! # The full asymptotic surplus for the fixed 34-shift square -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

theorem cost_arbitrary {K₀ : ℝ} (hK : 0 < K₀) :
    ∀ᶠ N : ℕ in atTop, totalCost (primesTo N) (cutoff N) ^ 2 ≤ budget N / K₀ := by
  have ht : Tendsto (fun N : ℕ => Real.log (2*N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [ht.eventually (eventually_ge_atTop (100*(Real.log (2*K₀) + 2*A))),
    ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N hL hpos hn
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  have hc : 0 ≤ cutoff N := mul_nonneg (by norm_num : (0:ℝ) ≤ 33/80) hpos.le
  have he : Real.exp (A + 21/20*cutoff N)^2 ≤ (N:ℝ)/K₀ := by
    rw [sq,← Real.exp_add,le_div_iff₀ hK]
    have h : Real.log (2*K₀) + (A + 21/20*cutoff N + (A + 21/20*cutoff N)) ≤
        Real.log (2*N) := by unfold cutoff; linarith only [hL,hpos]
    have hh := Real.exp_le_exp.mpr h
    rw [Real.exp_add,Real.exp_log (by positivity : (0:ℝ) < (2*K₀)),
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

theorem mass_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |(∑ n ∈ Ico N (2*N), weight N n) - budget N| ≤ ε * budget N := by
  filter_upwards [cost_arbitrary (inv_pos.mpr hε)] with N h
  exact (ordinary_error N).trans (by simpa only [div_inv_eq_mul,mul_comm] using h)

def primeMain (N : ℕ) := (∑ h ∈ h34Set, ((APWeight.primes N h).card:ℝ)) * J N

theorem model_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N in atTop, (3740/3701 - ε) * budget N ≤ primeMain N := by
  let c : ℝ := max 0 (1 - ε/4)
  have hc : 0 ≤ c := le_max_left _ _
  have hc' : c < 1 := max_lt (by norm_num) (by linarith)
  have hd : 1 - ε/4 ≤ c := le_max_right _ _
  have ht : Tendsto (fun N : ℕ => Real.log (2*N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  refine ((frequently_prime_supply hc hc').and_eventually
    ((ht.eventually (eventually_ge_atTop (2*c*loss/ε))).and
      ((ht.eventually (eventually_gt_atTop 0)).and margin_eventually))).mono ?_
  rintro N ⟨hp,hL,hpos,hb,hm⟩
  have hj : 0 ≤ J N := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos
      (show (0:ℝ) ≤ 34 * ((9999/10000)*(N:ℝ) / Real.log (2*N)) by positivity) h.le
    linarith only [hh,hb,hm]
  have ha : (3740/3701 - ε) * Real.log (2*N) ≤
      c * ((272/3)/(3701/100) * (33/80 * Real.log (2*N))-loss) := by
    linarith only [(div_le_iff₀ hε).mp hL,mul_le_mul_of_nonneg_right hd hpos.le,
      mul_pos hε hpos]
  have h := primeModel_lower (cutoff_upper N)
  change ((272/3)/(3701/100) * (33/80 * Real.log (2*N))-loss) * M N ≤ 34 * J N at h
  have hy : ((3740/3701 - ε) * Real.log (2*N)) * M N ≤ c * (34 * J N) := by
    linarith only [mul_le_mul_of_nonneg_right ha (M_nn N),mul_le_mul_of_nonneg_left h hc]
  refine le_trans (b := 34 * (c*N / Real.log (2*N)) * J N) ?_ ?_
  · unfold budget
    rw [← mul_div_assoc,div_mul_eq_mul_div (34 * _) _ (J N),le_div_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) N)]
  · apply mul_le_mul_of_nonneg_right _ hj
    simpa only [sum_const,nsmul_eq_mul,h34Set_card,Nat.cast_ofNat] using sum_le_sum hp

/-- This lower bound is unconditional. The retained sum still has its sign. -/
theorem gain_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N in atTop, 0 < budget N ∧
      (39/3701 - ε) * budget N + residual N < dyadicGain weight N := by
  have ht : 0 < ε/3 := by positivity
  refine ((model_sharp ht).and_eventually
    ((mass_small ht).and ((residual_small ht).and margin_eventually))).mono ?_
  rintro N ⟨hm,ho,hr,hb,_⟩
  refine ⟨hb,?_⟩
  unfold dyadicGain
  rw [windowGain_eq]
  simp only [weight,max_eq_right (sq_nonneg _)]
  change _ < (∑ h ∈ h34Set, ∑ n ∈ APWeight.primes N h, weight N n) -
    ∑ n ∈ Ico N (2*N), weight N n
  rw [prime_exact]
  unfold primeMain at hm
  linarith only [hm,(abs_le.mp ho).2,(abs_lt.mp hr).1]

theorem gap_sharp {δ : ℝ} (hd : δ < 39/3701)
    (h : ∀ᶠ N in atTop, -δ * budget N ≤ residual N) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_gain weight
  refine ((gain_sharp (sub_pos.mpr hd)).and_eventually h).mono ?_
  rintro N ⟨⟨_,hg⟩,hr⟩
  linarith only [hg,hr]

end
#print axioms mass_small
#print axioms model_sharp
#print axioms gain_sharp
#print axioms gap_sharp
end TwinPrimes.H1Record156.Selberg
