import TwinPrimes.H1Record156.WindowCriterion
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
The proof projects to a single weight on integer windows [N, 2N). See
`WindowCriterion` for the weaker sufficient condition and `MangoldtWindow`
for a separate reduction using the von Mangoldt function.

@domain H1Record156
@role main-theorem-assembly
@status conditional
@requires WindowCriterion, DistributionInterfaces, RestrictionCost, ShellCorrectionBound, MajorantLimitBound, Verify156ExactCert, SieveAsymptoticBridge
@provides Liu156AnalyticInputs, Liu156AnalyticInputs.weight, liu156_eventually_gain, liu156_final_margin_pos, liu156_infinitely_many_prime_pairs, primeGapLiminf_le_156
@combines-with TwinPrimes.H1Record156
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

open scoped BigOperators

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

/-- Extend the signed weight by zero to the whole integer window. -/
noncomputable def Liu156AnalyticInputs.weight (inp : Liu156AnalyticInputs) (N n : ℕ) : ℝ :=
  if n ∈ inp.window N then inp.ω N n * inp.H N n else 0

/-- Only a lower bound is needed. The original signed sum is dominated by
the clipped gain, with no error from zero extension. -/
theorem liu156_diff_le_gain (inp : Liu156AnalyticInputs) (N : ℕ) (hN : inp.x0 ≤ N) :
    inp.rH_mean N - inp.D_mean N ≤ dyadicGain inp.weight N := by
  have hx : (inp.x0 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hs : inp.window N ⊆ Finset.Ico N (2 * N) := by
    intro n hn
    refine Finset.mem_Ico.mpr ⟨Nat.cast_le.mp (inp.hwindow_ge N hx n hn), ?_⟩
    exact_mod_cast inp.hwindow_lt_double N hx n hn
  rw [← inp.hwindow_sum N hx]
  refine (signed_sum_le_gain _ _ _ _ (inp.hω_nonneg N hx) (inp.hD_majorant N hx)).trans ?_
  unfold dyadicGain windowGain
  rw [← Finset.sum_subset hs (f := fun n =>
    ((h34PrimeCount n : ℝ) - 1) * max 0 (inp.weight N n))
    (fun n _ hn => by simp [Liu156AnalyticInputs.weight, hn])]
  exact le_of_eq (Finset.sum_congr rfl fun n hn => by simp [Liu156AnalyticInputs.weight, hn])

/-- Every strict threshold below the certified margin is eventually beaten.
The two analytic estimates are used only for this quantitative strengthening. -/
theorem liu156_eventually_gain (inp : Liu156AnalyticInputs) {t : ℝ}
    (ht : t < (71394337692673 : ℝ) / 10 ^ 18) :
    ∀ᶠ N in Filter.atTop, t < dyadicGain inp.weight N := by
  have h := ht.trans_le (liu156_final_margin_pos inp)
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_sub_iff_add_lt.mp h)
  have hp := Filter.eventually_lt_of_lt_liminf
    ((EReal.coe_lt_coe_iff.mpr hc').trans_le inp.hrH_liminf)
  have hd := inp.hD_tendsto.eventually (Iio_mem_nhds (show _ < c - t by linarith only [hc]))
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop inp.x0, hcast.eventually hp, hcast.eventually hd]
    with N hN hP hD
  apply lt_of_lt_of_le _ (liu156_diff_le_gain inp N hN)
  have hP' : c < inp.rH_mean N := EReal.coe_lt_coe_iff.mp hP
  change inp.D_mean N < c - t at hD
  linarith only [hP', hD]

/-- Every threshold admits a prime pair in a later translate of the 34-tuple. -/
theorem liu156_infinitely_many_prime_pairs (inp : Liu156AnalyticInputs) :
    ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q - p ≤ 156 :=
  unbounded_pairs_of_gain inp.weight (liu156_eventually_gain inp second_choice_192_real_pos).frequently

/-- **Theorem 1.1 of Jihao Liu (`liuxiv:2612.0029v6`)**:
`liminf_{n → ∞} (p_{n+1} - p_n) ≤ 156` conditional on `Liu156AnalyticInputs`. -/
theorem primeGapLiminf_le_156 (inp : Liu156AnalyticInputs) :
    primeGapLiminf ≤ (156 : EReal) :=
  primeGapLiminf_le_156_of_unbounded_pairs (liu156_infinitely_many_prime_pairs inp)

end TwinPrimes.H1Record156

#print axioms TwinPrimes.H1Record156.liu156_final_margin_pos
#print axioms TwinPrimes.H1Record156.liu156_eventually_gain
#print axioms TwinPrimes.H1Record156.liu156_infinitely_many_prime_pairs
#print axioms TwinPrimes.H1Record156.primeGapLiminf_le_156
