import TwinPrimes.Contracts.ShortGapContract
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Uniform Short Gap Combination Target

Combines `UniformPreSieve`, `ShortGapCert`, and `MultiPrimeExponentBound` into:
1. Conditional uniform frequency reduction (`k ↦ k - 1`).
2. Constructing `ShortGapCert` from `UniformPreSieve` and transferring the frequency
   lower bound monotonically to any target exponent `exp' ≥ c.exponent`.
3. Explicit exponent monotonicity (`47 ≤ 49 ≤ 1879`) and power monotonicity on `0 < y / L ≤ 1`.

@domain Targets
@role short-gap-combination-target
@status conditional
@requires ShortGapContract
@provides uniform_frequency_reduction, combined_short_gap_frequency, explicit_exponent_monotonicity, exponent_hierarchy_from_contracts, frequency_power_monotonicity
@combines-with WHCert48Bridge, Freq47Core, SmallGapTransfer, MultiPrimeExponents
-/

namespace TwinPrimes.Targets.ShortGap

open TwinPrimes.Contracts.ShortGap

/-- Combinatorial transfer reducing good-window exponent `k` to prime-frequency exponent `k - 1`. -/
theorem uniform_frequency_reduction (u : UniformPreSieve) :
    (u.a / 2) * (u.N / u.L) * (u.y / u.L) ^ (u.k - 1) - 1 ≤ u.P_card := by
  have hk1 : u.k = (u.k - 1) + 1 := (Nat.sub_add_cancel u.hk_pos).symm
  have hpow : (u.y / u.L) ^ u.k = (u.y / u.L) ^ (u.k - 1) * (u.y / u.L) := by
    conv_lhs => rw [hk1]
    exact pow_succ (u.y / u.L) (u.k - 1)
  have hS : (u.a / 2) * u.N * ((u.y / u.L) ^ (u.k - 1) * (u.y / u.L)) ≤ u.S_card := by
    rw [← hpow, ← u.hlam_eq]
    exact u.h_good_windows
  have hy0 : u.y ≠ 0 := u.hy_pos.ne'
  have hL0 : u.L ≠ 0 := u.hL_pos.ne'
  have heq : ((u.a / 2) * (u.N / u.L) * (u.y / u.L) ^ (u.k - 1) - 1) * u.y =
      (u.a / 2) * u.N * ((u.y / u.L) ^ (u.k - 1) * (u.y / u.L)) - u.y := by
    field_simp
  have hmul : ((u.a / 2) * (u.N / u.L) * (u.y / u.L) ^ (u.k - 1) - 1) * u.y ≤ u.P_card * u.y := by
    rw [heq]
    exact le_trans (sub_le_sub_right hS u.y) u.h_fiber
  exact le_of_mul_le_mul_right hmul u.hy_pos

#print axioms uniform_frequency_reduction

/-- Construct a `ShortGapCert` from a `UniformPreSieve` witness via `uniform_frequency_reduction`
and monotonically transfer its frequency lower bound to any target exponent `exp' ≥ c.exponent`
using `0 < c.y / c.L ≤ 1`. -/
theorem combined_short_gap_frequency (u : UniformPreSieve) (h : ℕ)
    (hh : 236 ≤ h) (hk : 48 ≤ u.k) (hyL : u.y ≤ u.L) :
    ∃ c : ShortGapCert,
      preSieveMatchesCert u c ∧
      c.h = h ∧
      ∀ exp' : ℕ, c.exponent ≤ exp' →
        c.coeff * (c.N / c.L) * (c.y / c.L) ^ exp' - 1 ≤ c.P_card := by
  let c : ShortGapCert := {
    h := h
    exponent := u.k - 1
    coeff := u.a / 2
    N := u.N
    L := u.L
    y := u.y
    P_card := u.P_card
    hh_ge := hh
    h_exp_ge := by omega
    hcoeff_pos := by linarith [u.ha_pos]
    hL_pos := u.hL_pos
    hy_pos := u.hy_pos
    hy_le_L := hyL
    h_freq := uniform_frequency_reduction u
  }
  refine ⟨c, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  intro exp' hexp
  have hpos : 0 ≤ c.y / c.L := le_of_lt (div_pos c.hy_pos c.hL_pos)
  have hle1 : c.y / c.L ≤ 1 := (div_le_one c.hL_pos).mpr c.hy_le_L
  have hpow : (c.y / c.L) ^ exp' ≤ (c.y / c.L) ^ c.exponent :=
    pow_le_pow_of_le_one hpos hle1 hexp
  have hpref_nonneg : 0 ≤ c.coeff * (c.N / c.L) := by
    have hcoeff_nn : 0 ≤ c.coeff := le_of_lt c.hcoeff_pos
    have hNL_nn : 0 ≤ c.N / c.L := div_nonneg u.hN_nonneg (le_of_lt c.hL_pos)
    exact mul_nonneg hcoeff_nn hNL_nn
  have hmul : c.coeff * (c.N / c.L) * (c.y / c.L) ^ exp' ≤
      c.coeff * (c.N / c.L) * (c.y / c.L) ^ c.exponent :=
    mul_le_mul_of_nonneg_left hpow hpref_nonneg
  exact le_trans (sub_le_sub_right hmul 1) c.h_freq

#print axioms combined_short_gap_frequency

/-- Explicit monotonicity of the canonical short-gap exponents: `47 ≤ 49 ≤ 1879`. -/
theorem explicit_exponent_monotonicity :
    singleGapExponent ≤ fixedTupleExponent ∧ fixedTupleExponent ≤ uniformCeilingExponent := by
  unfold singleGapExponent fixedTupleExponent uniformCeilingExponent
  norm_num

#print axioms explicit_exponent_monotonicity

/-- Contract-level exponent hierarchy linking 48-site frequency (`47`), `A(1) = 49`, and `1879`. -/
theorem exponent_hierarchy_from_contracts (u : UniformPreSieve) (c : ShortGapCert)
    (m : MultiPrimeExponentBound)
    (h_match : preSieveMatchesCert u c) (hk : u.k = 48) (hm1 : m.m = 1)
    (h_ceil : m.exponentBound ≤ uniformCeilingExponent) :
    c.exponent = 47 ∧ m.exponentBound = 49 ∧
      c.exponent ≤ m.exponentBound ∧ m.exponentBound ≤ uniformCeilingExponent := by
  have he : c.exponent = u.k - 1 := h_match.1
  have hm : m.exponentBound = 49 := m.h_base_m1 hm1
  refine ⟨by omega, hm, by omega, h_ceil⟩

#print axioms exponent_hierarchy_from_contracts

/-- Power monotonicity across `47 ≤ 49 ≤ 1879` for normalized window ratio `0 < y / L ≤ 1`. -/
theorem frequency_power_monotonicity (c : ShortGapCert) (hc : c.exponent = 47) :
    (c.y / c.L) ^ uniformCeilingExponent ≤ (c.y / c.L) ^ fixedTupleExponent ∧
      (c.y / c.L) ^ fixedTupleExponent ≤ (c.y / c.L) ^ c.exponent := by
  have hpos : 0 ≤ c.y / c.L := le_of_lt (div_pos c.hy_pos c.hL_pos)
  have hle1 : c.y / c.L ≤ 1 := (div_le_one c.hL_pos).mpr c.hy_le_L
  constructor
  · exact pow_le_pow_of_le_one hpos hle1 (by unfold fixedTupleExponent uniformCeilingExponent; norm_num)
  · rw [hc]
    exact pow_le_pow_of_le_one hpos hle1 (by unfold fixedTupleExponent; norm_num)

#print axioms frequency_power_monotonicity

end TwinPrimes.Targets.ShortGap
