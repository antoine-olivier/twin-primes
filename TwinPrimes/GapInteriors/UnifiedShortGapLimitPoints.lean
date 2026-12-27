import Mathlib.Tactic
import TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge
import TwinPrimes.ShortGapFrequency.TiltedLinearExpExponents
import TwinPrimes.ShortGapFrequency.WHCert48Bridge
import TwinPrimes.GapInteriors.LimitPointsMultidim

/-!
# Unified Formal Bridge: Short Multi-Prime Gaps (Front 02) & Multidimensional Limit Points `L_d` (Front 06)

Connects the algebraic and combinatorial reductions of Front 02
(`MultiPrimeSieveBridge`, `TiltedLinearExpExponents`, `WHCert48Bridge`) and Front 06
(`LimitPointsMultidim`) into a single Lean 4 bridge theorem (`0 sorry`, standard axioms only).
Note on scope: this module verifies the algebraic inequalities and reduction steps under
explicit analytic/geometric hypotheses (`hint`, `u`, `hU`, `hP`); the analytic sieve estimates
and integral-geometry union bound are proved separately on paper.

1. `bv_asymmetric_block_count_suffices`: for EVERY dimension `d >= 1`, `m(d) = 8 * d^2 - 4 * d + 3`
   blocks strictly satisfy the asymmetric Bombieri–Vinogradov threshold `C = 4`
   (`2 / 4 + (m(d) - 2) / (8 * d) > d`).
2. `d2_density_bv_explicit` & `d2_density_merikoski_explicit`: algebraic conversion from the
   integral-geometry union-bound hypothesis `hint` to the explicit density ratios `1 / 8125`
   (`m = 27`) and `1 / 7200` (`m = 26`).
3. `unified_front02_front06_bv_theorem`: combines the elementary admissible `k`-tuple stock,
   the algebraic Front 02 frequency reduction (under explicit sieve inputs `u`, `hU`, `hP`),
   the quadratic block threshold at `m(d) = 8 d^2 - 4 d + 3`, and the algebraic density step
   (under explicit `hint`) in one statement.

@domain GapInteriors
@role unified-front02-front06-bridge
@status proved
@requires MultiPrimeSieveBridge, TiltedLinearExpExponents, WHCert48Bridge, LimitPointsMultidim
@provides bv_asymmetric_block_count_suffices, d2_density_bv_explicit, d2_density_merikoski_explicit, unified_front02_front06_bv_theorem
@combines-with MultiPrimeSieveBridge, LimitPointsMultidim, TiltedLinearExpExponents, WHCert48Bridge
-/

namespace TwinPrimes.GapInteriors.UnifiedShortGapLimitPoints

open Finset
open scoped Classical
open TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge
open TwinPrimes.ShortGapFrequency.TiltedLinearExpExponents
open TwinPrimes.GapInteriors.LimitPointsMultidim

set_option autoImplicit false

/-- Quadratic block count `m(d) = 8 d^2 - 4 d + 3` for pure Bombieri–Vinogradov (`C = 4`). -/
def bvBlockCount (d : ℕ) : ℕ := 8 * d ^ 2 - 4 * d + 3

/-- For every dimension `d >= 1`, `m(d) = 8 d^2 - 4 d + 3` strictly satisfies
the asymmetric block threshold of `LimitPointsMultidim` under pure BV (`C = 4`). -/
theorem bv_asymmetric_block_count_suffices (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) < 2 / 4 + ((bvBlockCount d : ℝ) - 2) / (2 * (d : ℝ) * 4) := by
  have hcast : (bvBlockCount d : ℝ) = 8 * (d : ℝ) ^ 2 - 4 * (d : ℝ) + 3 := by
    unfold bvBlockCount
    have hge : 4 * d ≤ 8 * d ^ 2 := by nlinarith
    have hsub : ((8 * d ^ 2 - 4 * d : ℕ) : ℝ) = (8 * d ^ 2 : ℕ) - (4 * d : ℕ) :=
      Nat.cast_sub hge
    push_cast [hsub]
    ring
  refine asymmetric_block_threshold d hd 4 (bvBlockCount d : ℝ) (by norm_num) ?_
  rw [hcast]
  linarith

/-- Explicit 2D Lebesgue density under pure BV (`m = 27`, `K_max = 26 * 25 * 25 = 16250`,
`2! / 16250 = 1 / 8125`). -/
theorem d2_density_bv_explicit (T_sq vol_L : ℝ) (hT : 0 < T_sq)
    (hint : 1 ≤ ((16250 : ℝ) / T_sq) * vol_L) :
    (1 : ℝ) / 8125 ≤ vol_L / (T_sq / 2) := by
  have h := integral_geometry_density_bound T_sq 2 16250 vol_L hT (by norm_num) (by norm_num) hint
  have heq : (2 : ℝ) / 16250 = 1 / 8125 := by norm_num
  linarith

/-- Explicit 2D Lebesgue density under Merikoski (`m = 26`, `K_max = 25 * 24 * 24 = 14400`,
`2! / 14400 = 1 / 7200`). -/
theorem d2_density_merikoski_explicit (T_sq vol_L : ℝ) (hT : 0 < T_sq)
    (hint : 1 ≤ ((14400 : ℝ) / T_sq) * vol_L) :
    (1 : ℝ) / 7200 ≤ vol_L / (T_sq / 2) := by
  have h := integral_geometry_density_bound T_sq 2 14400 vol_L hT (by norm_num) (by norm_num) hint
  have heq : (2 : ℝ) / 14400 = 1 / 7200 := by norm_num
  linarith

/-- Unified Front 02 + Front 06 algebraic reduction theorem (exact Lean 4 bridge under explicit
analytic and geometric hypotheses `u`, `hU`, `hP`, `hint`):
1. Admissible `k`-tuple stock density `∏_{p <= k} (1 - 1/p)` in `I_y`,
2. Cramér-tilted functional margin `M_k > 4m` and algebraic short-gap frequency reduction
   for any `m >= 2` and `k >= 5 exp(4m)` (conditioned on `u`, `hU`, `hP`),
3. Asymmetric block threshold at `m(d) = 8 d^2 - 4 d + 3` and algebraic density conversion
   `d_fact / K_max <= vol_L / (T_pow_d / d_fact)` (conditioned on `hint`). -/
theorem unified_front02_front06_bv_theorem {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {k m d : ℕ}
    {N L y c_H c_M eps1 eta eps_r K_cap b P_card T_pow_d d_fact K_max vol_L : ℝ}
    (I_y : Finset ℕ)
    (hm2 : 2 ≤ m) (hd1 : 1 ≤ d)
    (hk_tilt : 5 * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ))
    (u : MultiPrimeSieveInputs I ℋ k m N L y c_H c_M eps1 eta eps_r K_cap)
    (T : ι → ℕ)
    (hb : 0 < b)
    (hG_le : ∀ n ∈ I,
      (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card ≤ (T n).choose k)
    (hU : ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) ≤ b * N * (y / L) ^ (k + 1))
    (hlam_hi :
      y / L ≤
        (c_H * c_M * ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap))) /
          (2 * ((k : ℝ) + 1) * b))
    (hP :
      ((I.filter (fun n =>
        T n = k ∧ 1 ≤ (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card)).card : ℝ) - y ≤
        P_card * y)
    (hTd : 0 < T_pow_d) (hdf : 0 < d_fact) (hKmax : 0 < K_max)
    (hint : 1 ≤ (K_max / T_pow_d) * vol_L) :
    let a := c_H * c_M * ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap))
    (∃ A ⊆ I_y,
      (I_y.card : ℝ) * (∏ p ∈ (Finset.Icc 1 k).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ (A.card : ℝ) ∧
      ∀ H ∈ A.powersetCard k, ∀ p, Nat.Prime p → (H.image (fun h => h % p)).card < p) ∧
    (4 * (m : ℝ) < maynardTiltedLB (k : ℝ) 2 1 1 ∧
      0 < a ∧
      (a / 2) * (N / L) * (y / L) ^ (k - 1) - 1 ≤ P_card) ∧
    ((d : ℝ) < 2 / 4 + ((bvBlockCount d : ℝ) - 2) / (2 * (d : ℝ) * 4) ∧
      d_fact / K_max ≤ vol_L / (T_pow_d / d_fact)) := by
  intro a
  refine ⟨admissible_ktuples_card_ge I_y k,
    multi_prime_frequency_tilted_all_m hm2 hk_tilt u T hb hG_le hU hlam_hi hP,
    ⟨bv_asymmetric_block_count_suffices d hd1,
     integral_geometry_density_bound T_pow_d d_fact K_max vol_L hTd hdf hKmax hint⟩⟩

#print axioms bv_asymmetric_block_count_suffices
#print axioms d2_density_bv_explicit
#print axioms d2_density_merikoski_explicit
#print axioms unified_front02_front06_bv_theorem

end TwinPrimes.GapInteriors.UnifiedShortGapLimitPoints
