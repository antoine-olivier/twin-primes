import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

/-!
# Pascadi Return Exponents

Exponents for Proposition 4.4 (4.15) of Pascadi, arXiv:2505.00653v2.
`A`, `B` and `C` denote the three modulus exponents. The first includes
an allowance `delta / 100` for small factors. No distribution result
or estimate for an integral is part of these finite statements.

@domain ChenSemiprimes
@role certificate
@status verified
@requires Mathlib.Tactic.Linarith, Mathlib.Data.Real.Basic
@provides tests, Small, Pair, Cover, Lift, Balance, verified
@combines-with TwinPrimes.ChenSemiprimes.ExponentPacking, TwinPrimes.ChenSemiprimes.IntegratedEnvelope, TwinPrimes.Contracts.ParityChenContract, TwinPrimes.Targets.ParityChenTarget
-/

namespace TwinPrimes.ChenSemiprimes.PascadiReturn

def tests (t δ A B C : ℝ) : Prop :=
  A + δ/100 ≤ t - δ/1000 ∧
  2*t + B + 2*C ≤ 1 - 15*δ/1000 ∧
  2*t + 5*B + 2*C ≤ 2 - 40*δ/1000

def Small : Prop :=
  ∀ t r δ : ℝ, 28/100 ≤ t → t ≤ 31/100 → 16/100 ≤ r →
    0 < δ → δ < 1/10000 → r + δ ≤ 1 - 5*t/2 →
    0 ≤ r-δ ∧ 0 ≤ 1-5*t/2-r-δ ∧
    tests r δ (r-δ) t (1-5*t/2-r-δ)

def Pair : Prop :=
  ∀ t x y δ : ℝ, 30/100 ≤ t → t ≤ 31/100 → 0 ≤ x → x ≤ 249/1000 →
    0 ≤ y → y ≤ 249/1000 → 0 < δ → δ < 1/10000 →
    0 ≤ t-x-δ ∧ 0 ≤ (1-2*t-y)/2-δ ∧
    253/2000 - 2*δ ≤ t-x-δ + ((1-2*t-y)/2-δ) ∧
    tests t δ (x+(t-x-δ)) y ((1-2*t-y)/2-δ)

-- The unordered pair coverage, multiplied by twelve.
def Cover : Prop := ∀ k : ℕ, k ≤ 4 → 6*(k-2) ≤ k*(k-1)

def Lift : Prop :=
  ∀ x y z w s L u v : ℝ, 0 ≤ w → w ≤ z → z ≤ y → y ≤ x →
    2*x ≤ L → x+2*y ≤ L → w ≤ 2*(1-L) → 5*w ≤ 4-3*s-2*L →
    u = min (w/2) (1-3*(s+w)/2) → v ≤ u → 3*z ≤ 1-x-y+v →
    w+2*x ≤ 1+u ∧ w+x+2*y ≤ 1+u ∧ w+x+y+2*z ≤ 1+u ∧
    2*u ≤ x+y+z-w

-- Units of 10^-14. Debit at 0.31, then 0.31002, then adjacent signs.
def Credit : ℤ :=
  39960981485493 + 6053534559169 + 3499397670246 + 971067818294 +
  684336119762 + 11886189875497 + 2391452569837 + 558252561647 + 108244267439

def Balance : Prop :=
  Credit - 66077863894292 = 35593033092 ∧
  Credit - 66108293942293 = 5162985091 ∧
  Credit - 66113451728278 = 5199106 ∧
  Credit - 66113466942940 = -10015556

def Claim : Prop := Small ∧ Pair ∧ Cover ∧ Lift ∧ Balance

theorem small_ok : Small := by
  intro t r δ tl th rl dh dl h
  unfold tests
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem pair_ok : Pair := by
  intro t x y δ tl th xl xh yl yh dh dl
  unfold tests
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem cover_ok : Cover := by
  intro k hk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with h|h|h|h|h <;> subst k <;> decide

theorem lift_ok : Lift := by
  intro x y z w s L u v hw wz zy yx a b c d eq vu free
  rcases le_total (w/2) (1-3*(s+w)/2) with h|h
  · rw [min_eq_left h] at eq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [min_eq_right h] at eq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem balance_ok : Balance := by
  unfold Balance Credit
  decide

theorem verified : Claim :=
  ⟨small_ok, pair_ok, cover_ok, lift_ok, balance_ok⟩

#print axioms small_ok
#print axioms pair_ok
#print axioms cover_ok
#print axioms lift_ok
#print axioms balance_ok
#print axioms verified

end TwinPrimes.ChenSemiprimes.PascadiReturn
