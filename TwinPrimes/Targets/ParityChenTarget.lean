import TwinPrimes.Contracts.ParityChenContract
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Parity-Breaking and Chen Combination Target

Combines `ParityBarrierSpec` (`Ψ = P - 2 C₃`), `ThreeFamilyWeightSpec`, and `ChenLowerCert`
(`p + 2 ∈ P₂` with factors `≥ X^0.31002`) into conditional twin-prime / parity-breaking lower bounds.

@domain Targets
@role target
@status conditional
@requires TwinPrimes.Contracts.ParityChenContract, Mathlib.Data.Real.Basic, Mathlib.Tactic
@provides twin_lower_of_parity_and_chen, parity_energy_dominates_twin_loss, chen_and_three_family_compatible
@combines-with TwinPrimes.ParityBarriers.ParityObstruction, TwinPrimes.ParityBarriers.ThreeFamilyWeight, TwinPrimes.ParityBarriers.TwinRemovalPrice, TwinPrimes.ChenSemiprimes.PascadiReturn
-/

namespace TwinPrimes.Targets.ParityChen

open TwinPrimes.Contracts.ParityChen

/-- Conditional parity-breaking twin-prime lower bound combining `ParityBarrierSpec`
with a Chen shifted-semiprime certificate carrying a two-point credit exceeding erasure loss. -/
theorem twin_lower_of_parity_and_chen (p : ParityBarrierSpec) (c : ChenLowerCert)
    (h_psi_ge : c.chenMass ≤ p.psiEnergy)
    (h_c3_le : 4 * p.semiSquare ≤ c.chenMass + c.erasurePenalty - c.twoPointCredit)
    (h_break : c.erasurePenalty < c.twoPointCredit) :
    0 < p.twinCount ∧ c.twoPointCredit - c.erasurePenalty ≤ p.twinCount := by
  have h_id : p.psiEnergy = p.twinCount - 2 * p.crossPC3 - 2 * p.crossC3P + 4 * p.semiSquare :=
    p.h_psi_identity
  obtain ⟨hPC3, hC3P⟩ := p.h_cross_nonneg
  exact ⟨by linarith, by linarith⟩

#print axioms twin_lower_of_parity_and_chen

/-- Direct bilateral energy positivity implies positive twin-prime count. -/
theorem parity_energy_dominates_twin_loss (p : ParityBarrierSpec)
    (h_surplus : 4 * p.semiSquare < p.psiEnergy) :
    0 < p.twinCount := by
  have h_id : p.psiEnergy = p.twinCount - 2 * p.crossPC3 - 2 * p.crossC3P + 4 * p.semiSquare :=
    p.h_psi_identity
  obtain ⟨hPC3, hC3P⟩ := p.h_cross_nonneg
  linarith

#print axioms parity_energy_dominates_twin_loss

/-- Quantitative comparison between a Chen shifted-semiprime certificate (`factorExpLower ≥ 0.31002`)
and a three-family parity weight (`4 ≤ cost_coeff`): whenever the start-class exponent `w.Q_exp`
stays strictly below `0.31002`, the Chen factor exponent strictly exceeds `w.Q_exp`, and removing
`T ≥ 0` twin pairs incurs L1 variation at least `4 * T`.

Scope: proves the arithmetic exponent gap `0 < c.factorExpLower - w.Q_exp` and the L1 removal-cost
floor `4 * T ≤ L1_cost`; it does not assert existence of a weight breaking the parity barrier. -/
theorem chen_and_three_family_compatible (c : ChenLowerCert) (w : ThreeFamilyWeightSpec)
    (h_range : w.Q_exp < (31002 : ℝ) / 100000)
    (T L1_cost : ℝ) (hT : 0 ≤ T) (h_cost : w.cost_coeff * T ≤ L1_cost) :
    0 < c.factorExpLower - w.Q_exp ∧
      (31002 : ℝ) / 100000 - w.Q_exp ≤ c.factorExpLower - w.Q_exp ∧
      0 < c.chenMass ∧
      4 * T ≤ L1_cost := by
  have h1 : (31002 : ℝ) / 100000 ≤ c.factorExpLower := c.h_exp_ge
  have h2 : 4 ≤ w.cost_coeff := w.h_cost_ge_four
  refine ⟨by linarith, by linarith, c.h_chen_pos, ?_⟩
  nlinarith

#print axioms chen_and_three_family_compatible

end TwinPrimes.Targets.ParityChen
