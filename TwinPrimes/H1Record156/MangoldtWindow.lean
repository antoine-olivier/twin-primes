import TwinPrimes.H1Record156.WindowCriterion
import Mathlib.NumberTheory.Chebyshev

/-!
# Reduction to a single weighted von Mangoldt sum

Only first moments of Λ are used. We bound all higher prime powers in
each translate by ψ(B) - θ(B). The loss for 34 translates is O(√B)
uniformly over weights bounded above by 1. No independence is assumed.
The remaining lower bound on the weighted sum is conditional.

@domain H1Record156
@role prime-power-removal
@status proved
@requires WindowCriterion, Mathlib.NumberTheory.Chebyshev
@provides mangoldtExcess, mangoldtExcess_le, primeGapLiminf_le_156_of_mangoldt
-/

namespace TwinPrimes.H1Record156
open Finset Filter ArithmeticFunction Chebyshev
noncomputable section

/-- Upper endpoint for every shifted argument. -/
def shiftBound (N : ℕ) : ℕ := 2 * N + 156

/-- A signed test function is capped above, with negative values retained
in the Λ sum. Only its positive part is charged in the ordinary sum. -/
def mangoldtExcess (w : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ h ∈ h34Set, ∑ n ∈ Ico N (2 * N), vonMangoldt (n + h) * min 1 (w N n)) -
    Real.log (shiftBound N) * ∑ n ∈ Ico N (2 * N), max 0 (min 1 (w N n))

/-- The nonprime terms inject into the complete sum of higher prime powers. -/
theorem shifted_prime_power_le (N h : ℕ) (hh : h ∈ h34Set) :
    (∑ n ∈ Ico N (2 * N) with ¬(n + h).Prime, vonMangoldt (n + h)) ≤
      psi (shiftBound N) - theta (shiftBound N) := by
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine sum_le_sum_of_injOn (fun n => n + h) (fun _ _ _ _ he => Nat.add_right_cancel he)
    ?_ (fun _ _ => le_rfl) (fun _ _ _ => vonMangoldt_nonneg)
  intro m hm
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
  obtain ⟨hn, hnp⟩ := mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
  have := h34Set_le_156 h hh
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by unfold shiftBound; omega), hnp⟩

theorem shift_mangoldt_le (N h : ℕ) (w : ℕ → ℝ) (hh : h ∈ h34Set) :
    (∑ n ∈ Ico N (2 * N), vonMangoldt (n + h) * min 1 (w n)) ≤
      Real.log (shiftBound N) *
        (∑ n ∈ Ico N (2 * N) with (n + h).Prime, max 0 (min 1 (w n))) +
      (psi (shiftBound N) - theta (shiftBound N)) := by
  refine le_trans ?_ (add_le_add le_rfl (shifted_prime_power_le N h hh))
  rw [sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  by_cases hp : (n + h).Prime
  · simp only [hp, not_true_eq_false, ite_true, ite_false, add_zero]
    have hn' := (mem_Ico.mp hn).2
    have hh' := h34Set_le_156 h hh
    have hlog : Real.log (n + h : ℕ) ≤ Real.log (shiftBound N) :=
      Real.log_le_log (by exact_mod_cast hp.pos)
        (Nat.cast_le.mpr (by unfold shiftBound; omega))
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) vonMangoldt_nonneg).trans
      (mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans hlog) (le_max_left _ _))
  · simp only [hp, not_false_eq_true, ite_false, ite_true, mul_zero, zero_add]
    exact mul_le_of_le_one_right vonMangoldt_nonneg (min_le_left _ _)

/-- Finite comparison retaining the exact prime-power correction. -/
theorem mangoldtExcess_le (w : ℕ → ℕ → ℝ) (N : ℕ) :
    mangoldtExcess w N ≤
      Real.log (shiftBound N) * dyadicGain (fun k n => min 1 (w k n)) N +
        34 * (psi (shiftBound N) - theta (shiftBound N)) := by
  have hs := sum_le_sum (s := h34Set) (fun h hh => shift_mangoldt_le N h (w N) hh)
  rw [sum_add_distrib, ← mul_sum, sum_const, h34Set_card, nsmul_eq_mul] at hs
  unfold mangoldtExcess dyadicGain
  rw [windowGain_eq, mul_sub, sub_add_eq_add_sub]
  exact sub_le_sub_right (by simpa using hs) _

/-- The finite correction can also be used directly, with no asymptotic
rate on the residual surplus. -/
theorem primeGapLiminf_le_156_of_corrected (w : ℕ → ℕ → ℝ)
    (h : ∃ᶠ N in atTop, 34 * (psi (shiftBound N) - theta (shiftBound N)) <
      mangoldtExcess w N) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_gain (fun k n => min 1 (w k n))
  refine h.mono fun N hN => ?_
  have hlog : 0 ≤ Real.log (shiftBound N) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ shiftBound N by unfold shiftBound; omega))
  by_contra! hbad
  exact hN.not_ge ((mangoldtExcess_le w N).trans
    (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hlog hbad)))

/-- A surplus unbounded on the square-root scale suffices. No prime-power
saving, distribution predicate or convergence of separate means is assumed. -/
theorem primeGapLiminf_le_156_of_mangoldt (w : ℕ → ℕ → ℝ)
    (h : ∀ C : ℝ, ∃ᶠ N in atTop,
      C * Real.sqrt (shiftBound N) < mangoldtExcess w N) :
    primeGapLiminf ≤ (156 : EReal) := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  apply primeGapLiminf_le_156_of_corrected w
  refine (h (34 * C)).mono fun N hN => ?_
  rw [mul_assoc] at hN
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC _) (by norm_num)) hN

end
#print axioms mangoldtExcess_le
#print axioms primeGapLiminf_le_156_of_corrected
#print axioms primeGapLiminf_le_156_of_mangoldt
end TwinPrimes.H1Record156
