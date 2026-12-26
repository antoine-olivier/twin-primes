import TwinPrimes.H1Record156.Admissible34
import TwinPrimes.H1Record156.SieveMajorantPositivity
import TwinPrimes.H1Record156.ConsecutivePrimeLiminf
import TwinPrimes.H1Record156.DistributionInterfaces
import TwinPrimes.H1Record156.RestrictionCost
import TwinPrimes.H1Record156.ShellCorrectionBound
import TwinPrimes.H1Record156.MajorantLimitBound
import TwinPrimes.H1Record156.Verify156ExactCert
import TwinPrimes.H1Record156.SieveAsymptoticBridge

/-!
# End-to-End Assembly: `liminf (p_{n+1} - p_n) ≤ 156` (Jihao Liu, `liuxiv:2612.0029v6`, Theorem 1.1)

Given the input bounds, (16.1), (16.5) and (16.7) leave a surplus
of at least `71394337692673 / 10^18`. The two asymptotic hypotheses turn
this into a positive weighted sum arbitrarily far out. A positive summand
gives two primes in a translate of `h34Set`, hence a consecutive gap at most 156.

This implication is conditional. In particular, `dist` records distribution
inputs but does not derive the window identity or either asymptotic hypothesis.
Only the lower endpoint of the window and the tuple diameter enter the extraction.

@domain H1Record156
@role main-theorem-assembly
@status conditional
@requires Admissible34, SieveMajorantPositivity, ConsecutivePrimeLiminf, DistributionInterfaces, RestrictionCost, ShellCorrectionBound, MajorantLimitBound, Verify156ExactCert, SieveAsymptoticBridge
@provides h34PrimeCount, Liu156AnalyticInputs, liu156_final_margin_pos, liu156_infinitely_many_prime_pairs, primeGapLiminf_le_156
@combines-with TwinPrimes.H1Record156
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

open scoped BigOperators

/-- Number of primes in the translate `n + h34Set` of the admissible 34-tuple of diameter `156`. -/
def h34PrimeCount (n : ℕ) : ℕ :=
  (h34Set.filter (fun h => (n + h).Prime)).card

/-- Complete analytic and sieve-window input bundle for Liu's `H₁ ≤ 156` proof
(`liuxiv:2612.0029v6`, §2.3, §5.4, §11–16). -/
structure Liu156AnalyticInputs where
  /-- Modulus, factor, and smooth-factorization exponents `(tQ, tM, tD)`. -/
  tQ : ℝ
  tM : ℝ
  tD : ℝ
  /-- Hybrid large-sieve LHS and RHS factor for Lemma 2.8 (`[You24, Thm 1.1]`). -/
  hybridLHS : ℝ → ℝ → ℝ → ℝ
  rhsFactor : ℝ → ℝ → ℝ → ℝ
  /-- Discrepancy error functions for Theorems 2.9, 2.10, 5.16, 5.17 (`[Gla26]`). -/
  dBilinear : ℝ → ℝ
  dTrilinear : ℝ → ℝ
  dTypeII : ℝ → ℝ
  dTypeI : ℝ → ℝ
  /-- The five deep `[Gla26]`/`[You24]` analytic distribution inputs. -/
  dist : DeligneDistributionBundle tQ tM tD hybridLHS rhsFactor dBilinear dTrilinear dTypeII dTypeI
  /-- Normalized asymptotic prime-weighted functional `rH_mean` and majorant `D_mean`. -/
  rH_mean : ℝ → ℝ
  D_mean : ℝ → ℝ
  /-- Threshold above which the finite-window sieve realization holds on `(x, 2x)`. -/
  x0 : ℕ
  /-- Finite window `window x ⊆ (x, 2x) ∩ ℕ`, nonnegative weights `ω`, and sieve forms `H, D`. -/
  window : ℝ → Finset ℕ
  ω : ℝ → ℕ → ℝ
  H : ℝ → ℕ → ℝ
  D : ℝ → ℕ → ℝ
  hω_nonneg : ∀ x : ℝ, (x0 : ℝ) ≤ x → ∀ n ∈ window x, 0 ≤ ω x n
  hD_majorant : ∀ x : ℝ, (x0 : ℝ) ≤ x → ∀ n ∈ window x, max 0 (H x n) ≤ D x n
  hwindow_ge : ∀ x : ℝ, (x0 : ℝ) ≤ x → ∀ n ∈ window x, x ≤ (n : ℝ)
  hwindow_lt_double : ∀ x : ℝ, (x0 : ℝ) ≤ x → ∀ n ∈ window x, (n : ℝ) < 2 * x
  hwindow_sum :
    ∀ x : ℝ, (x0 : ℝ) ≤ x →
      ∑ n ∈ window x, ω x n * ((h34PrimeCount n : ℝ) * H x n - D x n) =
        rH_mean x - D_mean x
  /-- Section 16 analytic/numerical quantities. -/
  P_FU : ℝ
  P_GZ : ℝ
  dEZ_norm : ℝ
  dEU_norm : ℝ
  dEC_norm : ℝ
  D0 : ℝ
  cB : ℝ
  cC : ℝ
  cBC : ℝ
  mB : ℝ
  mC : ℝ
  mBC : ℝ
  SF : ℝ
  SU : ℝ
  /-- Proposition 12.6 unrestricted lower bound on `P(F, U)`. -/
  hP_FU : (955507995706169844 : ℝ) / 10 ^ 18 ≤ P_FU
  /-- Proposition 13.4 restriction cost bound from `(F, U)` to `(G, Z)`. -/
  hP_GZ_restr :
    P_FU - P_GZ ≤
      2 * Real.sqrt (34 * (2866 / 10000) * mB * SF) +
        2 * Real.sqrt (34 * (1523279 / 5795000) * mC * SU) +
        (1216 / 1000) * mB + (1466 / 1000) * mC + (105 / 100) * mBC
  /-- Section 16 Step 1 & Proposition 13.15 shell-correction and block-norm bounds. -/
  hdEZ_nonneg : 0 ≤ dEZ_norm
  hdEZ_tri : dEZ_norm ≤ dEU_norm + dEC_norm
  hdEU_sq : dEU_norm ^ 2 ≤ A_bound
  hdEC_sq : dEC_norm ^ 2 ≤ B_bound * mC
  hmB_nonneg : 0 ≤ mB
  hmB_le : mB ≤ 273207 / 10 ^ 11
  hmC_nonneg : 0 ≤ mC
  hmC_le : mC ≤ 97232 / 10 ^ 11
  hmBC_nonneg : 0 ≤ mBC
  hmBC_le : mBC ≤ 228444 / 10 ^ 11
  hSF_nonneg : 0 ≤ SF
  hSF_le : SF ≤ 110175 / 10 ^ 11
  hSU_nonneg : 0 ≤ SU
  hSU_le : SU ≤ 8331 / 10 ^ 11
  /-- Proposition 15.11 majorant main-term bound (`R = 192`) and Theorem 14.8 deletion bounds. -/
  hD0_le : D0 ≤ D0_upper_192
  hcB_nonneg : 0 ≤ cB
  hcB_le : cB ≤ cB_upper
  hcC_nonneg : 0 ≤ cC
  hcC_le : cC ≤ cC_upper
  hcBC_nonneg : 0 ≤ cBC
  hcBC_le : cBC ≤ cBC_upper
  /-- Corollary 11.8 asymptotic `liminf` lower bound for `rH_mean`. -/
  hrH_liminf :
    ((P_GZ - dEZ_norm ^ 2 : ℝ) : EReal) ≤
      Filter.liminf (fun x => (rH_mean x : EReal)) Filter.atTop
  /-- Theorem 14.8 + Proposition 4.9 asymptotic limit for `D_mean`. -/
  hD_tendsto :
    Filter.Tendsto D_mean Filter.atTop (nhds (D0 + cB * mB + cC * mC + cBC * mBC))

/-- Equation (16.8) at 192 frequencies. Combine the three losses directly in ℝ. -/
theorem liu156_final_margin_pos (inp : Liu156AnalyticInputs) :
    (71394337692673 : ℝ) / 10 ^ 18 ≤
      (inp.P_GZ - inp.dEZ_norm ^ 2) -
        (inp.D0 + inp.cB * inp.mB + inp.cC * inp.mC + inp.cBC * inp.mBC) := by
  have restriction := inp.hP_GZ_restr.trans (eq_16_5_bound _ _ _ _ _
    inp.hmB_nonneg inp.hmB_le inp.hmC_nonneg inp.hmC_le inp.hmBC_nonneg inp.hmBC_le
    inp.hSF_nonneg inp.hSF_le inp.hSU_nonneg inp.hSU_le)
  have shell := eq_16_1_bound _ _ _ _ inp.hdEZ_nonneg inp.hdEZ_tri
    inp.hdEU_sq inp.hdEC_sq inp.hmC_nonneg inp.hmC_le
  have majorant := eq_16_7_bound inp.D0 inp.cB inp.cC inp.cBC inp.mB inp.mC inp.mBC
    inp.hD0_le inp.hcB_nonneg inp.hcB_le inp.hcC_nonneg inp.hcC_le inp.hcBC_nonneg inp.hcBC_le
    inp.hmB_nonneg inp.hmB_le inp.hmC_nonneg inp.hmC_le inp.hmBC_nonneg inp.hmBC_le
  unfold loss16_1 at shell
  unfold D0_upper_192 deletion_16_6_upper at majorant
  linarith only [inp.hP_FU, restriction, shell, majorant]

/-- Every threshold admits a prime pair in a later translate of the 34-tuple. -/
theorem liu156_infinitely_many_prime_pairs (inp : Liu156AnalyticInputs) :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 156 := by
  intro N
  have hgap := sub_pos.mp (second_choice_192_real_pos.trans_le (liu156_final_margin_pos inp))
  obtain ⟨x, hx, hpos⟩ := exists_large_pos_of_liminf_gt_tendsto _ _ _ _
    inp.hrH_liminf inp.hD_tendsto hgap (max N inp.x0)
  have hx0 := (Nat.cast_le.mpr (le_max_right N inp.x0)).trans hx
  rw [← inp.hwindow_sum x hx0] at hpos
  obtain ⟨n, hn, hcard⟩ := exists_two_primes_of_weighted_sum_pos
    (inp.window x) (inp.ω x) (inp.H x) (inp.D x) h34PrimeCount
    (inp.hω_nonneg x hx0) (inp.hD_majorant x hx0) hpos
  obtain ⟨p, q, hnp, hpq⟩ := exists_prime_pair_of_two_in_tuple h34Set 156 n
    h34Set_pair_gap_le_156 hcard
  have hNn : max N inp.x0 ≤ n := Nat.cast_le.mp (hx.trans (inp.hwindow_ge x hx0 n hn))
  exact ⟨p, q, (le_max_left _ _).trans (hNn.trans hnp), hpq⟩

/-- **Theorem 1.1 of Jihao Liu (`liuxiv:2612.0029v6`)**:
`liminf_{n → ∞} (p_{n+1} - p_n) ≤ 156` conditional on `Liu156AnalyticInputs`. -/
theorem primeGapLiminf_le_156 (inp : Liu156AnalyticInputs) :
    primeGapLiminf ≤ (156 : EReal) :=
  primeGapLiminf_le_156_of_unbounded_pairs (liu156_infinitely_many_prime_pairs inp)

end TwinPrimes.H1Record156

#print axioms TwinPrimes.H1Record156.liu156_final_margin_pos
#print axioms TwinPrimes.H1Record156.liu156_infinitely_many_prime_pairs
#print axioms TwinPrimes.H1Record156.primeGapLiminf_le_156
