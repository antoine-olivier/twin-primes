import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Solving the finite Gram systems

Sections 5 and 6 use different norms on the coefficient space. The same
argument works for both, given the estimate on the deviation from identity.

@domain ParityBarriers
@role finite-gram-system-solver
@status proved
@requires none
@provides norm_le_twice_image, solve
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.GramLift

variable {K E : Type*} [Field K] [NormedAddCommGroup E] [Module K E]

theorem norm_le_twice_image (M : E →ₗ[K] E)
    (hM : ∀ x, ‖M x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖) (x : E) :
    ‖x‖ ≤ 2 * ‖M x‖ := by
  have h := norm_sub_le (M x) (M x - x)
  rw [sub_sub_cancel] at h
  linarith only [h, hM x]

/-- Every target moment vector has a preimage with controlled norm. -/
theorem solve [FiniteDimensional K E] (M : E →ₗ[K] E)
    (hM : ∀ x, ‖M x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖) (b : E) :
    ∃ v, M v = b ∧ ‖v‖ ≤ 2 * ‖b‖ := by
  have hinj : Function.Injective M := by
    intro x y hxy
    have h := norm_le_twice_image M hM (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hinj b
  exact ⟨v, hv, by rw [← hv]; exact norm_le_twice_image M hM v⟩

#print axioms solve

end TwinPrimes.ParityBarriers.GramLift
