import TwinPrimes.ShortGapFrequency.SieveEdge

/-!
# Average Sieve Cost Over Shift Tuples

Proves the averaged upper bound `average_cost` for `∑ H ∈ all49 h, cost Y H` in terms of `h^49`.

@domain ShortGapFrequency
@role sieve-pair-average-cost
@status proved
@requires SieveEdge
@provides average_cost
@combines-with UpperSieve47, SieveEdge, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 4096

theorem average_cost (Y h : ℕ) (hh : 1 ≤ h) :
    ∑ H ∈ all49 h, cost Y H ≤
      ((2:ℝ)^48 * Real.exp (envelope power)) * (h:ℝ)^49 := by
  have hex (H : NS) (hm : H ∈ all49 h) :=
    pair_max Y H (mem_powersetCard.mp hm).2
  choose! z hz hmax using hex
  let A := (range (h+1)).powersetCard 47
  let V := A ×ˢ (range (h+1) ×ˢ Icc 1 h)
  let v (H : NS) := pack H (z H)
  let f (u : NS × ℕ × ℕ) := spike (primesTo Y) u.2.2 ^ power
  have hv : (all49 h).image v ⊆ V := image_subset_iff.mpr fun H hm =>
    pack_range h hm (hz H hm)
  have hi : Set.InjOn v ↑(all49 h) := by
    intro H hH K hK e
    exact (packed (hz H hH)).symm.trans ((congrArg unpack e).trans (packed (hz K hK)))
  have ha : (A.card:ℝ) ≤ ((h:ℝ)+1)^47 := by
    unfold A
    rw [card_powersetCard,card_range]
    exact_mod_cast Nat.choose_le_pow (h+1) 47
  have ht : (h:ℝ)+1 ≤ 2*h := by
    have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  calc
    _ ≤ ∑ H ∈ all49 h, f (v H) := sum_le_sum hmax
    _ = ∑ u ∈ (all49 h).image v, f u := (sum_image hi).symm
    _ ≤ ∑ u ∈ V, f u := sum_le_sum_of_subset_of_nonneg hv
      (fun u _ _ => pow_nonneg (zero_le_one.trans (spike_ge _ (pt_prime Y) _)) _)
    _ = (A.card:ℝ) * (((h:ℝ)+1) * ∑ d ∈ Icc 1 h, spike (primesTo Y) d ^ power) := by
      unfold V f
      simp only [sum_product, sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ (2*(h:ℝ))^47 * (2*(h:ℝ) * ((h:ℝ) * Real.exp (envelope power))) := by
      have hsum : 0 ≤ ∑ d ∈ Icc 1 h, spike (primesTo Y) d ^ power :=
        sum_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (spike_ge _ (pt_prime Y) _)) _
      exact mul_le_mul (ha.trans (pow_le_pow_left₀ (by positivity) ht _))
        (mul_le_mul ht (average_spike Y power h) hsum (by positivity))
        (mul_nonneg (by positivity) hsum) (pow_nonneg (by positivity) 47)
    _ = _ := by
      have aux (x y : ℝ) : (2*x)^47 * (2*x * (x*y)) = (2^48*y)*x^49 := by ring
      exact aux _ _
end C47.Sieve

#print axioms C47.Sieve.average_cost
