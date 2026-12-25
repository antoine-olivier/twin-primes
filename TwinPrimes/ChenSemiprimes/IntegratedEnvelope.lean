import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

/-!
# Integrated Envelope Certification

Rational envelopes for an integrated exception estimate.
The analytic inequalities connecting the polynomials to the integrals,
and the analytic sieve estimates, are not asserted by this file.

@domain ChenSemiprimes
@role certificate
@status verified
@requires Mathlib.Tactic.Linarith, Mathlib.Tactic.NormNum, Mathlib.Data.Real.Basic
@provides Envelopes, Implication, Claim, envelopes_ok, implication_ok, certified
@combines-with TwinPrimes.ChenSemiprimes.PascadiReturn, TwinPrimes.ChenSemiprimes.ExponentPacking, TwinPrimes.Contracts.ParityChenContract
-/

namespace TwinPrimes.ChenSemiprimes.IntegratedEnvelope

noncomputable def L (x : ℝ) : ℝ :=
  2 * (x + x^3/3 + x^5/5 + x^7/7 + x^9/9 + x^11/11 +
       x^13/(13*(1-x^2)))

noncomputable def J (x : ℝ) : ℝ :=
  x^2 + 2*x^3/3 + 2*x^4/3 + 8*x^5/15 + 23*x^6/45 + 46*x^7/105 +
  44*x^8/105 + 352*x^9/945 + 563*x^10/1575 + 1126*x^11/3465

noncomputable def JT (x : ℝ) : ℝ := J x + 2*x^12/(1-x)
noncomputable def cost : ℝ := (614/100)*(529/50)^2*(96/10000)^3/(18*(253/2000))

def Envelopes : Prop :=
  L (1/7) < 288/1000 ∧
  (1 + (288:ℝ)/1000)/(21/100) < 614/100 ∧
  (5:ℝ)/4*(1000/225+1000/249) < 529/50 ∧
  cost < 268/1000000 ∧
  L (25/347) + JT (2/9) - J (7/69) < 191968/1000000 ∧
  L (5/26) < 389465/1000000 ∧
  JT (7/69) < 11065/1000000 ∧
  L (50/1069519) < 935/10000000

noncomputable def net (s q d j r h : ℝ) : ℝ :=
  s - (313401889225/100000000000)*q - 2*(20832267736/1000000000000)*d -
  h - (488182717267757/150000000000000)*(j+r)

def Implication : Prop :=
  ∀ s q d j r h : ℝ,
  65446960098298/100000000000000 ≤ s →
  q ≤ 191968/1000000 → d ≤ 389465/1000000 → j ≤ 11065/1000000 →
  r ≤ 935/10000000 → h ≤ 268/1000000 →
  33/100000 < net s q d j 0 h ∧ 25/1000000 < net s q d j r h

def Claim : Prop := Envelopes ∧ Implication

set_option maxHeartbeats 3200000 in
theorem envelopes_ok : Envelopes := by
  norm_num [Envelopes, L, JT, J, cost]

theorem implication_ok : Implication := by
  intro s q d j r h hs hq hd hj hr hh
  unfold net
  constructor <;> linarith

theorem certified : Claim := ⟨envelopes_ok, implication_ok⟩

#print axioms envelopes_ok
#print axioms implication_ok
#print axioms certified

end TwinPrimes.ChenSemiprimes.IntegratedEnvelope
