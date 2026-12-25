import TwinPrimes.Contracts.ParityChenContract
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Parity-Breaking and Chen Combination Target

Combines `ParityBarrierSpec` (`Ψ = P - 2 C₃`), `ThreeFamilyWeightSpec`, and `ChenLowerCert`
(`p + 2 ∈ P₂` with factors `≥ X^0.31002`) into conditional twin-prime / parity-breaking lower bounds.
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

/-- Compatibility summary combining Chen factor-exponent bounds with the three-family common weight. -/
theorem chen_and_three_family_compatible (c : ChenLowerCert) (w : ThreeFamilyWeightSpec) :
    (31002 : ℝ) / 100000 ≤ c.factorExpLower ∧
      0 < c.chenMass ∧
      w.twinsVanish ∧
      w.startsPreserved ∧
      w.leftMarginPreserved ∧
      w.rightMarginPreserved := by
  exact ⟨c.h_exp_ge, c.h_chen_pos, w.h_twins, w.h_starts, w.h_left, w.h_right⟩

#print axioms chen_and_three_family_compatible

end TwinPrimes.Targets.ParityChen
