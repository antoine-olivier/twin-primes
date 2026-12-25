import TwinPrimes.ShortGapFrequency.Cert48Signed
import TwinPrimes.ShortGapFrequency.LowerMoments
import TwinPrimes.ShortGapFrequency.GapFromRows
import TwinPrimes.ShortGapFrequency.SmallGapTransfer
import TwinPrimes.ShortGapFrequency.MultiPrimeExponents
import TwinPrimes.Contracts.ShortGapContract
import TwinPrimes.Targets.ShortGapTarget

/-!
# Uniform W_H Pre-Sieve to 48-Site C47 Pipeline Bridge

Formal algebraic bridge connecting:
1. The uniform `W_H = rad(W * Delta_H)` pre-sieve tail budget (`<= eps / 2`
   uniformly over shifts `H subset [1, c * log X]`),
2. The combinatorial transfer `SmallGapTransfer` (`k -> k - 1`) and
   `MultiPrimeExponents` (`A(1) = 49`, `m >= 9` margin `M_k > 4m`),
3. The 48-site `C47` pipeline (`Cert48Signed` with `2000 * num > 2001 * den`,
   `LowerMoments.MomentData`, `GapFromRows.AverageInput`), and
4. The canonical contract interface (`ShortGapContract` / `ShortGapTarget`)
   at exponent `47`, comparing `47 <= 49 <= 1879`.

No analytic prime distribution axiom is postulated; discharging `MomentData`
or `AverageInput` unconditionally remains the sole analytic input.

@domain ShortGapFrequency
@role presieve-contract-bridge
@status conditional
@requires Cert48Signed, LowerMoments, GapFromRows, SmallGapTransfer, MultiPrimeExponents, ShortGapContract, ShortGapTarget
@provides wh_tail_sum_le_half_eps, cert48_ratio_gt, momentData_of_wh_cert48, frequency47_of_wh_cert48, shortGapCert_of_wh_cert48, cert48_dominates_a1_and_1879, multiPrime_unified_bridge
@combines-with ShortGapContract, ShortGapTarget, Freq47Core
-/

namespace TwinPrimes.ShortGapFrequency.WHCert48Bridge

open Finset Filter
open scoped Classical
open TwinPrimes.Contracts.ShortGap
open TwinPrimes.Targets.ShortGap
open TwinPrimes.ShortGapFrequency.SmallGapTransfer
open TwinPrimes.ShortGapFrequency.MultiPrimeExponents

set_option autoImplicit false

/-- Uniform `W_H` tail-error bound: if every prime factor `p` of `Q_H` exceeds `w > 1`,
and `Q_H <= L ^ (k.choose 2)` with `(k.choose 2) * log L <= (eps / 2) * (w - 1)`,
then `sum_{p | Q_H} log p / (p - 1) <= eps / 2` uniformly over `H`. -/
theorem wh_tail_sum_le_half_eps (k Q_H : ℕ) (w L eps : ℝ)
    (hw : 1 < w) (hL : 1 ≤ L) (heps : 0 < eps)
    (hQ_pos : 0 < Q_H) (hQ_le : (Q_H : ℝ) ≤ L ^ (k.choose 2))
    (hp_gt : ∀ p ∈ Q_H.primeFactors, w < (p : ℝ))
    (hw_budget : ((k.choose 2 : ℕ) : ℝ) * Real.log L ≤ (eps / 2) * (w - 1)) :
    ∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ eps / 2 := by
  have hw1 : 0 < w - 1 := sub_pos.mpr hw
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hterm : ∀ p ∈ Q_H.primeFactors,
      Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ Real.log (p : ℝ) / (w - 1) := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
    have hden : w - 1 ≤ (p : ℝ) - 1 := sub_le_sub_right (le_of_lt (hp_gt p hp)) 1
    exact div_le_div_of_nonneg_left hlog_nn hw1 hden
  have hprod_le_Q : (∏ p ∈ Q_H.primeFactors, (p : ℝ)) ≤ (Q_H : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hQ_pos (Nat.prod_primeFactors_dvd Q_H)
  have hprod_pos : 0 < ∏ p ∈ Q_H.primeFactors, (p : ℝ) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hlog_sum : ∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ) ≤
      ((k.choose 2 : ℕ) : ℝ) * Real.log L := by
    have hne : ∀ p ∈ Q_H.primeFactors, (p : ℝ) ≠ 0 := by
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod hne]
    calc
      Real.log (∏ p ∈ Q_H.primeFactors, (p : ℝ))
          ≤ Real.log (L ^ (k.choose 2)) :=
            Real.log_le_log hprod_pos (hprod_le_Q.trans hQ_le)
      _ = ((k.choose 2 : ℕ) : ℝ) * Real.log L := Real.log_pow L (k.choose 2)
  have hsum_le :
      ∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1) ≤
        (∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ)) / (w - 1) := by
    calc
      ∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ) / (w - 1) := Finset.sum_le_sum hterm
      _ = (∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ)) / (w - 1) := by
          rw [← Finset.sum_div]
  have hdiv_le : (∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ)) / (w - 1) ≤ eps / 2 := by
    rw [div_le_iff₀ hw1]
    exact hlog_sum.trans hw_budget
  have _ := heps
  exact hsum_le.trans hdiv_le

/-- Certified 48-site margin from `Cert48Signed`: `0 < den` and `2001 / 2000 < num / den`. -/
theorem cert48_ratio_gt :
    0 < (C47Exact.den : ℝ) ∧
      (2001 : ℝ) / 2000 < (C47Exact.num : ℝ) / (C47Exact.den : ℝ) := by
  have hgain := C47Exact.strict_gain
  have hden : (0 : ℝ) < (C47Exact.den : ℝ) := by exact_mod_cast hgain.1
  have hnum : (2001 : ℝ) * (C47Exact.den : ℝ) < (2000 : ℝ) * (C47Exact.num : ℝ) := by
    exact_mod_cast hgain.2
  refine ⟨hden, ?_⟩
  rw [div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- Perturbed 48-site numerator and denominator preserve `2000 * N_eff > 2001 * D_eff`
whenever the uniform `W_H` error budget stays strictly inside `C47Exact.surplus`. -/
theorem cert48_margin_preserved_of_wh_budget
    (N_eff D_eff errN errD : ℝ)
    (hN : (1 - errN) * (C47Exact.num : ℝ) ≤ N_eff)
    (hD : D_eff ≤ (1 + errD) * (C47Exact.den : ℝ))
    (h_budget :
      (2000 : ℝ) * (C47Exact.num : ℝ) * errN +
        (2001 : ℝ) * (C47Exact.den : ℝ) * errD < (C47Exact.surplus : ℝ)) :
    (2001 : ℝ) * D_eff < (2000 : ℝ) * N_eff := by
  have hsur : (2000 : ℝ) * (C47Exact.num : ℝ) =
      (2001 : ℝ) * (C47Exact.den : ℝ) + (C47Exact.surplus : ℝ) := by
    exact_mod_cast C47Exact.exact_surplus
  have hlo : (2000 : ℝ) * (C47Exact.num : ℝ) - (2000 : ℝ) * (C47Exact.num : ℝ) * errN ≤
      (2000 : ℝ) * N_eff := by
    nlinarith
  have hhi : (2001 : ℝ) * D_eff ≤
      (2001 : ℝ) * (C47Exact.den : ℝ) + (2001 : ℝ) * (C47Exact.den : ℝ) * errD := by
    nlinarith
  linarith

/-- Under `errN, errD <= eps / 2`, a uniform `W_H` budget `eps` strictly smaller than
`2 * surplus / (2000 * num + 2001 * den)` preserves `2000 * N_eff > 2001 * D_eff`. -/
theorem cert48_margin_preserved_of_half_eps
    (N_eff D_eff errN errD eps : ℝ)
    (heps : 0 < eps)
    (herrN_nonneg : 0 ≤ errN) (herrD_nonneg : 0 ≤ errD)
    (herrN_le : errN ≤ eps / 2) (herrD_le : errD ≤ eps / 2)
    (hN : (1 - errN) * (C47Exact.num : ℝ) ≤ N_eff)
    (hD : D_eff ≤ (1 + errD) * (C47Exact.den : ℝ))
    (h_eps_budget :
      ((2000 : ℝ) * (C47Exact.num : ℝ) + (2001 : ℝ) * (C47Exact.den : ℝ)) * (eps / 2) <
        (C47Exact.surplus : ℝ)) :
    (2001 : ℝ) * D_eff < (2000 : ℝ) * N_eff := by
  have h_budget :
      (2000 : ℝ) * (C47Exact.num : ℝ) * errN +
        (2001 : ℝ) * (C47Exact.den : ℝ) * errD < (C47Exact.surplus : ℝ) := by
    have hnum_nn : (0 : ℝ) ≤ (2000 : ℝ) * (C47Exact.num : ℝ) := by positivity
    have hden_nn : (0 : ℝ) ≤ (2001 : ℝ) * (C47Exact.den : ℝ) := by positivity
    have _ := heps
    have _ := herrN_nonneg
    have _ := herrD_nonneg
    nlinarith
  exact cert48_margin_preserved_of_wh_budget N_eff D_eff errN errD hN hD h_budget

/-- Relative error slack bridging `Cert48Signed` (`2001 / 2000 = 1 + 8 / 16000`) to
`C47.Sieve.MomentData` (`1 + 3 / 16000`): any perturbation `eps_gain <= 1 / 3200`
retains `(1 + 3 / 16000) <= num / den - eps_gain`. -/
theorem cert48_gain_threshold_preserved (eps_gain : ℝ)
    (heps : eps_gain ≤ (1 : ℝ) / 3200) :
    (1 : ℝ) + 3 / 16000 ≤ (C47Exact.num : ℝ) / (C47Exact.den : ℝ) - eps_gain := by
  have hratio := cert48_ratio_gt.2
  linarith

/-- Uniform `W_H` pre-sieve moment inputs on a window `origins X h` for all 48-site
admissible patterns `H in C47.patterns h`, parameterized with the `Cert48Signed`
lower-bound ratio and uniform error budgets `eps_diag <= 1 / 32000`, `eps_gain <= 1 / 3200`. -/
structure UniformWHMomentInputs (X δ C J eps_diag eps_gain : ℝ) (h : ℕ) where
  heps_diag : eps_diag ≤ (1 : ℝ) / 32000
  heps_gain : eps_gain ≤ (1 : ℝ) / 3200
  perPattern : ∀ H ∈ C47.patterns h, ∃ (W_H : ℕ) (F : (↥H → ℝ) → ℝ) (T : ℕ → ℕ → ℝ) (M : ℝ),
    0 < W_H ∧
    C47.Sieve.Profile H F J ∧
    C * X / Real.log X ^ 48 ≤ M ∧
    0 ≤ M ∧
    let c := C47.Sieve.coeff X W_H H F
    (∑ n ∈ C47.origins X h, C47.Sieve.amplitude H c n ^ 2) ≤ (1 + eps_diag) * M ∧
    ((C47Exact.num : ℝ) / (C47Exact.den : ℝ) - eps_gain) * M ≤
      ∑ n ∈ C47.origins X h, C47.Sieve.gain H c T n ∧
    47 * (∑ n ∈ (C47.origins X h).filter (fun n => ¬ H ⊆ C47.sites X δ n h),
      C47.Sieve.amplitude H c n ^ 2) ≤ M / 16000

/-- Any `UniformWHMomentInputs` discharges `C47.Sieve.MomentData X δ C J h`. -/
theorem momentData_of_wh_cert48 {X δ C J eps_diag eps_gain : ℝ} {h : ℕ}
    (u : UniformWHMomentInputs X δ C J eps_diag eps_gain h) :
    C47.Sieve.MomentData X δ C J h := by
  intro H hH
  obtain ⟨W_H, F, T, M, hW_pos, hProf, hM_lo, hM_nn, hDiag, hGain, hRough⟩ :=
    u.perPattern H hH
  refine ⟨W_H, F, T, M, hW_pos, hProf, hM_lo, ?_, ?_, hRough⟩
  · have hstep : (1 + eps_diag) * M ≤ (1 + (1 : ℝ) / 32000) * M :=
      mul_le_mul_of_nonneg_right (by linarith [u.heps_diag]) hM_nn
    exact hDiag.trans hstep
  · have hthr := cert48_gain_threshold_preserved eps_gain u.heps_gain
    have hstep : ((1 : ℝ) + 3 / 16000) * M ≤
        ((C47Exact.num : ℝ) / (C47Exact.den : ℝ) - eps_gain) * M :=
      mul_le_mul_of_nonneg_right hthr hM_nn
    exact hstep.trans hGain

/-- Uniform `W_H` moment inputs across `236 <= h <= log X` imply `C47.Frequency 47`
and `C47.Frequency 48` via `C47.Sieve.frequency_of_moments`. -/
theorem frequency47_of_wh_cert48 (δ C J eps_diag eps_gain : ℝ)
    (hd : 0 < δ) (hc : 0 < C) (hj : 0 < J)
    (hwh : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      UniformWHMomentInputs X δ C J eps_diag eps_gain h) :
    C47.Frequency 47 ∧ C47.Frequency 48 := by
  apply C47.Sieve.frequency_of_moments δ C J hd hc hj
  filter_upwards [hwh] with X hX
  exact fun h hh hl => momentData_of_wh_cert48 (hX h hh hl)

/-- Any `C47.Frequency 47` statement produces certified `ShortGapCert` instances
at exponent `47` (`singleGapExponent`) uniformly for `236 <= h <= log X` and large `X`. -/
theorem shortGapCert_of_frequency47 (hf : C47.Frequency 47) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ∃ cert : ShortGapCert,
        cert.h = h ∧
        cert.exponent = singleGapExponent ∧
        cert.coeff = c ∧
        cert.N = X ∧
        cert.L = Real.log X ∧
        cert.y = (h : ℝ) ∧
        cert.P_card = ((C47.starts X h).card : ℝ) := by
  obtain ⟨c, hc, hfreq⟩ := hf
  refine ⟨c, hc, ?_⟩
  filter_upwards [hfreq, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (236 : ℝ))] with
    X hX hlog
  intro h hh hhl
  have hlog_pos : 0 < Real.log X := lt_of_lt_of_le (by norm_num) hlog
  have hy_pos : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hbd := hX h hh hhl
  refine ⟨{
    h := h
    exponent := singleGapExponent
    coeff := c
    N := X
    L := Real.log X
    y := (h : ℝ)
    P_card := ((C47.starts X h).card : ℝ)
    hh_ge := hh
    h_exp_ge := le_rfl
    hcoeff_pos := hc
    hL_pos := hlog_pos
    hy_pos := hy_pos
    hy_le_L := hhl
    h_freq := by
      unfold singleGapExponent
      linarith
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end bridge from `UniformWHMomentInputs` to `ShortGapCert` at exponent `47`. -/
theorem shortGapCert_of_wh_cert48 (δ C J eps_diag eps_gain : ℝ)
    (hd : 0 < δ) (hc : 0 < C) (hj : 0 < J)
    (hwh : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      UniformWHMomentInputs X δ C J eps_diag eps_gain h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ∃ cert : ShortGapCert,
        cert.h = h ∧
        cert.exponent = 47 ∧
        cert.coeff = c ∧
        cert.N = X ∧
        cert.L = Real.log X ∧
        cert.y = (h : ℝ) ∧
        cert.P_card = ((C47.starts X h).card : ℝ) := by
  exact shortGapCert_of_frequency47
    (frequency47_of_wh_cert48 δ C J eps_diag eps_gain hd hc hj hwh).1

/-- End-to-end bridge from `C47.Progression.AverageInput` (`GapFromRows.average_frequency`)
to `ShortGapCert` at exponent `47`. -/
theorem shortGapCert_of_averageInput (δ J c₀ : ℝ)
    (hd : 0 < δ) (hj : 0 < J) (hc₀ : 0 < c₀)
    (havg : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      C47.Progression.AverageInput X δ J c₀ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ∃ cert : ShortGapCert,
        cert.h = h ∧
        cert.exponent = 47 ∧
        cert.coeff = c ∧
        cert.N = X ∧
        cert.L = Real.log X ∧
        cert.y = (h : ℝ) ∧
        cert.P_card = ((C47.starts X h).card : ℝ) := by
  exact shortGapCert_of_frequency47
    (C47.Progression.average_frequency δ J c₀ hd hj hc₀ havg).1

/-- Build a `ShortGapCert` directly from `SmallGapTransfer`'s `(L) + (U)` + fiber hypotheses
at `k` sites (`48 <= k`, e.g. `k = 48` for exponent `47` or `k = 50` for `A(1) = 49`). -/
theorem shortGapCert_of_smallGapTransfer {ι : Type*} (I : Finset ι) (T G : ι → ℕ)
    (h k : ℕ) (hh : 236 ≤ h) (hk : 48 ≤ k)
    (a b N L y P_card : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 ≤ N) (hL : 0 < L) (hy : 0 < y) (hyL : y ≤ L)
    (hlam_hi : y / L ≤ a / (2 * ((k : ℝ) + 1) * b))
    (hG : ∀ n ∈ I, G n ≤ (T n).choose k)
    (hL_bound : a * N * (y / L) ^ k ≤ (∑ n ∈ I, G n : ℕ))
    (hU_bound : ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) ≤ b * N * (y / L) ^ (k + 1))
    (hfiber : ((I.filter (fun n => T n = k ∧ 1 ≤ G n)).card : ℝ) - y ≤ P_card * y) :
    ∃ cert : ShortGapCert,
      cert.h = h ∧
      cert.exponent = k - 1 ∧
      cert.coeff = a / 2 ∧
      cert.N = N ∧
      cert.L = L ∧
      cert.y = y ∧
      cert.P_card = P_card := by
  have hS := good_windows_lower_bound I T G k a b N (y / L) hb hN
    (div_pos hy hL) hlam_hi hG hL_bound hU_bound
  have hfreq := small_gap_frequency_transfer k (by omega) a N L y
    ((I.filter (fun n => T n = k ∧ 1 ≤ G n)).card : ℝ) P_card hL hy hS hfiber
  refine ⟨{
    h := h
    exponent := k - 1
    coeff := a / 2
    N := N
    L := L
    y := y
    P_card := P_card
    hh_ge := hh
    h_exp_ge := by omega
    hcoeff_pos := by positivity
    hL_pos := hL
    hy_pos := hy
    hy_le_L := hyL
    h_freq := hfreq
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canonical `m = 1` multi-prime exponent witness (`A(1) = 49 = fixedTupleExponent`). -/
def multiPrime_m1_witness : MultiPrimeExponentBound where
  m := 1
  hm_pos := le_rfl
  exponentBound := fixedTupleExponent
  expUpper := (fixedTupleExponent : ℝ)
  h_bound_le := le_rfl
  h_base_m1 := fun _ => rfl

/-- Monotonicity connecting the 48-site `C47` exponent (`47`) with `A(1) = 49`
(`MultiPrimeExponents` / `ShortGapContract`) and `1879` on `0 < y / L <= 1`. -/
theorem cert48_dominates_a1_and_1879 (cert : ShortGapCert) (hc : cert.exponent = 47) :
    multiPrime_m1_witness.exponentBound = 49 ∧
    singleGapExponent ≤ multiPrime_m1_witness.exponentBound ∧
    multiPrime_m1_witness.exponentBound ≤ uniformCeilingExponent ∧
    (cert.y / cert.L) ^ uniformCeilingExponent ≤ (cert.y / cert.L) ^ fixedTupleExponent ∧
    (cert.y / cert.L) ^ fixedTupleExponent ≤ (cert.y / cert.L) ^ cert.exponent := by
  have hmono := explicit_exponent_monotonicity
  have hpow := frequency_power_monotonicity cert hc
  refine ⟨rfl, hmono.1, hmono.2, hpow.1, hpow.2⟩

/-- Unified multi-prime regime bridge (`m = 1` at exponent `47 <= 49 <= 1879` and `m >= 9`
analytic sieve margin `M_k > 4m` from `MultiPrimeExponents`). -/
theorem multiPrime_unified_bridge (cert : ShortGapCert) (hc : cert.exponent = 47)
    (m M_main loss : ℝ) (hm : 9 ≤ m)
    (hmain : 4 * m + (93 : ℝ) / 100 < M_main)
    (hloss_nonneg : 0 ≤ loss) (hloss : loss < (46 : ℝ) / (100 * m ^ 2)) :
    (cert.y / cert.L) ^ uniformCeilingExponent ≤ (cert.y / cert.L) ^ fixedTupleExponent ∧
    (cert.y / cert.L) ^ fixedTupleExponent ≤ (cert.y / cert.L) ^ cert.exponent ∧
    4 * m < M_main * (1 - loss) := by
  have hpow := frequency_power_monotonicity cert hc
  have hm9 := step4_conclusion m M_main loss hm hmain hloss_nonneg hloss
  exact ⟨hpow.1, hpow.2, hm9⟩

#print axioms wh_tail_sum_le_half_eps
#print axioms cert48_ratio_gt
#print axioms cert48_margin_preserved_of_wh_budget
#print axioms cert48_margin_preserved_of_half_eps
#print axioms cert48_gain_threshold_preserved
#print axioms momentData_of_wh_cert48
#print axioms frequency47_of_wh_cert48
#print axioms shortGapCert_of_frequency47
#print axioms shortGapCert_of_wh_cert48
#print axioms shortGapCert_of_averageInput
#print axioms shortGapCert_of_smallGapTransfer
#print axioms cert48_dominates_a1_and_1879
#print axioms multiPrime_unified_bridge

end TwinPrimes.ShortGapFrequency.WHCert48Bridge
