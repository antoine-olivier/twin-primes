import TwinPrimes.ShortGapFrequency.SieveIndividual
import TwinPrimes.ShortGapFrequency.SievePairs

/-!
# Uniform Upper Sieve Majorant and Weight-to-Frequency Reduction

Packages the local sieve upper bounds (`SieveIndividual`, `SievePairs`) into
`UpperInput` and reduces uniform `WeightInput` to `Frequency 47 ∧ Frequency 48`.

@domain ShortGapFrequency
@role upper-sieve-majorant
@status conditional
@requires SieveIndividual, SievePairs
@provides upper_sieve, frequency_of_weights
@combines-with AnalyticBridge47, NecessaryGaps47, LowerBox, GapFromRows
-/

open Filter Finset
namespace C47
open Sieve
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem upper_sieve (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
      UpperInput X δ B h := by
  have hf := factor_pos hδ
  refine ⟨Sieve.bound δ, by
    unfold Sieve.bound
    exact mul_pos (by positivity) (mul_pos (by norm_num) (Real.exp_pos _)), ?_⟩
  filter_upwards [range_eventually hδ] with X hX
  intro h hh _
  let Y := cutoff X δ
  refine ⟨fun H => (3 * factor δ + 16) * cost Y H, ?_, ?_⟩
  · intro H hm
    exact single_bound hδ hX (mem_powersetCard.mp hm).2 h
  · rw [← mul_sum, Sieve.bound, mul_assoc]
    exact mul_le_mul_of_nonneg_left (average_cost Y h (by omega)) (by positivity)

theorem frequency_of_weights (δ A K : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hK : 0 < K)
    (weights : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
      WeightInput X δ A K h) : Frequency 47 ∧ Frequency 48 := by
  obtain ⟨B,hB,hu⟩ := upper_sieve δ hδ
  apply from_analytic_inputs δ A K B hδ hA hK hB
  filter_upwards [weights,hu] with X hw hb
  exact fun h hh hl => ⟨hw h hh hl, hb h hh hl⟩

end C47

#print axioms C47.upper_sieve
#print axioms C47.frequency_of_weights
