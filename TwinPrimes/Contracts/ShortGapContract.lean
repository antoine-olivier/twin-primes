import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Short Gap Frequency Contracts

Canonical interface structures for uniform short prime gap frequency:
- `UniformPreSieve`: uniform `W_H` pre-sieve and combinatorial transfer inputs.
- `ShortGapCert`: certified uniform short-gap frequency bound on `236 ≤ h ≤ log X`.
- `MultiPrimeExponentBound`: interface for multi-prime exponent bounds (`A(1) = 49`,
  bounded above by a general real parameter `expUpper`).

No heavy proofs or domain-folder imports appear here.

@domain Contracts
@role short-gap-interface
@status proved
@requires none
@provides UniformPreSieve, ShortGapCert, MultiPrimeExponentBound, preSieveMatchesCert, singleGapExponent, fixedTupleExponent, uniformCeilingExponent
@combines-with ShortGapTarget, WHCert48Bridge, SmallGapTransfer, MultiPrimeExponents
-/

namespace TwinPrimes.Contracts.ShortGap

/-- Uniform `W_H` pre-sieve data for the combinatorial exponent transfer `k ↦ k - 1`. -/
structure UniformPreSieve where
  k : ℕ
  hk_pos : 1 ≤ k
  a : ℝ
  b : ℝ
  N : ℝ
  L : ℝ
  y : ℝ
  lam : ℝ
  S_card : ℝ
  P_card : ℝ
  ha_pos : 0 < a
  hb_pos : 0 < b
  hN_nonneg : 0 ≤ N
  hL_pos : 0 < L
  hy_pos : 0 < y
  hlam_eq : lam = y / L
  hlam_hi : lam ≤ a / (2 * ((k : ℝ) + 1) * b)
  h_good_windows : (a / 2) * N * lam ^ k ≤ S_card
  h_fiber : S_card - y ≤ P_card * y

/-- Certified uniform short-gap frequency output for `236 ≤ h ≤ log X`. -/
structure ShortGapCert where
  h : ℕ
  exponent : ℕ
  coeff : ℝ
  N : ℝ
  L : ℝ
  y : ℝ
  P_card : ℝ
  hh_ge : 236 ≤ h
  h_exp_ge : 47 ≤ exponent
  hcoeff_pos : 0 < coeff
  hL_pos : 0 < L
  hy_pos : 0 < y
  hy_le_L : y ≤ L
  h_freq : coeff * (N / L) * (y / L) ^ exponent - 1 ≤ P_card

/-- Interface for a multi-prime exponent bound `exponentBound ≤ expUpper` with `m = 1 ↦ 49`.
Here `expUpper : ℝ` is a general upper-bound parameter (instantiated, for example,
to `49` at `m = 1` or to `6 * m^2 * exp(4m)` in `MultiPrimeExponents`). -/
structure MultiPrimeExponentBound where
  m : ℕ
  hm_pos : 1 ≤ m
  exponentBound : ℕ
  expUpper : ℝ
  h_bound_le : (exponentBound : ℝ) ≤ expUpper
  h_base_m1 : m = 1 → exponentBound = 49

/-- Matching condition linking a `UniformPreSieve` instance to a `ShortGapCert`. -/
def preSieveMatchesCert (u : UniformPreSieve) (c : ShortGapCert) : Prop :=
  c.exponent = u.k - 1 ∧
    c.coeff = u.a / 2 ∧
    c.N = u.N ∧
    c.L = u.L ∧
    c.y = u.y ∧
    c.P_card = u.P_card

/-- Song–Yue 48-site uniform short-gap exponent. -/
def singleGapExponent : ℕ := 47

/-- Multi-prime `m = 1` fixed-tuple exponent `A(1)`. -/
def fixedTupleExponent : ℕ := 49

/-- Explicit uniform ceiling exponent `1879`. -/
def uniformCeilingExponent : ℕ := 1879

end TwinPrimes.Contracts.ShortGap
