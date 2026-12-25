import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Parity Obstruction and Chen Semiprime Contracts

Canonical interface structures for parity obstructions and Chen shifted semiprimes:
- `ParityBarrierSpec`: bilateral operator `Ψ = P - 2 C₃` identity and parity threshold.
- `ThreeFamilyWeightSpec`: 3-family common weight preserving start and prime-margin families.
- `ChenLowerCert`: shifted-semiprime (`p + 2 ∈ P₂`) lower bound and parity-breaking credit.

No heavy proofs or domain-folder imports appear here.

@domain Contracts
@role contract
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Tactic
@provides ParityBarrierSpec, ThreeFamilyWeightSpec, ChenLowerCert
@combines-with TwinPrimes.Targets.ParityChenTarget, TwinPrimes.ParityBarriers.ParityObstruction, TwinPrimes.ParityBarriers.ThreeFamilyWeight, TwinPrimes.ChenSemiprimes.PascadiReturn
-/

namespace TwinPrimes.Contracts.ParityChen

/-- Bilateral linear operator `Ψ = P - 2 C₃` specification for the parity barrier. -/
structure ParityBarrierSpec where
  twinCount : ℝ
  psiEnergy : ℝ
  crossPC3 : ℝ
  crossC3P : ℝ
  semiSquare : ℝ
  rhoThreshold : ℝ
  h_cross_nonneg : 0 ≤ crossPC3 ∧ 0 ≤ crossC3P
  h_psi_identity : psiEnergy = twinCount - 2 * crossPC3 - 2 * crossC3P + 4 * semiSquare
  h_rho_pos : 0 < rhoThreshold

/-- Three-family common corrected weight specification (`starts`, left margin, right margin)
parameterized by modulus-range exponents `Q_exp`, `R_exp` and per-pair removal cost `cost_coeff ≥ 4`. -/
structure ThreeFamilyWeightSpec where
  Q : ℕ
  R : ℕ
  Q_exp : ℝ
  R_exp : ℝ
  cost_coeff : ℝ
  hQ_nonneg : 0 ≤ Q_exp
  hR_nonneg : 0 ≤ R_exp
  h_cost_ge_four : 4 ≤ cost_coeff

/-- Chen shifted-semiprime (`p + 2 ∈ P₂`, factors `≥ X^0.31002`) lower-bound certificate. -/
structure ChenLowerCert where
  factorExpLower : ℝ
  chenMass : ℝ
  erasurePenalty : ℝ
  twoPointCredit : ℝ
  h_exp_ge : (31002 : ℝ) / 100000 ≤ factorExpLower
  h_chen_pos : 0 < chenMass
  h_penalty_nonneg : 0 ≤ erasurePenalty

end TwinPrimes.Contracts.ParityChen
