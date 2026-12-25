import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import TwinPrimes.Contracts.ShortGapContract
import TwinPrimes.ShortGapFrequency.SmallGapTransfer
import TwinPrimes.ShortGapFrequency.WHCert48Bridge
import TwinPrimes.ShortGapFrequency.BernsteinExponents

/-!
# General `(m, k)` Uniform W_H Bridge

Generalizes `UniformWHMomentInputs` and `WHCert48Bridge` from `(m = 1, k = 48)` to
arbitrary `(m, k : ℕ)` with `1 ≤ m` and `m + 1 ≤ k`:

1. `MultiPrimeShortGapCert`: general `(m, k)` short-gap frequency certificate,
   together with `toShortGapCert` when `m = 1`, `236 ≤ h_min`, and `48 ≤ k`.
2. `MomentBudget`: uniform error budget (`eps_diag`, `margin_gain`, `eps_rough`
   with `0 < margin_gain - m * eps_diag - eps_rough`) and `wh_margin_preserved_gen`
   combining directly with `WHCert48Bridge.wh_tail_sum_le_half_eps`.
3. `UniformWHMomentInputsGen`, `good_windows_per_pattern_wh_gen`,
   `lower_bound_of_wh_gen`, and `multiPrimeShortGapCert_of_wh_gen`.
4. `multiPrimeShortGapCert_of_smallGapTransfer` and explicit instantiations for
   both `(m = 1, k = 50)` (`A(1) = 49`) and `(m ≥ 1, k = ceil(16 * exp(4m)))`
   (`A(m) ≤ ceil(16 * exp(4m)) - 1`), conditional on the analytic `UniformWHMomentInputsGen`
   and `UpperInputGen` hypotheses (Analytic-to-Lean Split).

@domain ShortGapFrequency
@role general-uniform-wh-bridge
@status conditional
@requires ShortGapContract, SmallGapTransfer, WHCert48Bridge, BernsteinExponents
@provides MultiPrimeShortGapCert, MomentBudget, wh_margin_preserved_gen, momentBudget_of_wh_tail, UniformWHMomentInputsGen, good_windows_per_pattern_wh_gen, lower_bound_of_wh_gen, multiPrimeShortGapCert_of_wh_gen, multiPrimeShortGapCert_of_smallGapTransfer, cert_m1_k50_eq_49, cert_exp16_all_m, multiPrime_exp16_witness
@combines-with DistinctGapLengths, MultiPrimeSieveBridge, ShortGapContract
-/

namespace TwinPrimes.ShortGapFrequency.UniformWHBridgeGen

open Finset
open scoped Classical
open TwinPrimes.Contracts.ShortGap
open TwinPrimes.ShortGapFrequency.SmallGapTransfer
open TwinPrimes.ShortGapFrequency.WHCert48Bridge

set_option autoImplicit false

/-- Certified uniform multi-prime short-gap frequency output for arbitrary `(m, k)`
with `1 ≤ m` and `m + 1 ≤ k`. -/
structure MultiPrimeShortGapCert where
  m : ℕ
  k : ℕ
  h_min : ℕ
  h : ℕ
  coeff : ℝ
  N : ℝ
  L : ℝ
  y : ℝ
  P_m_card : ℝ
  hm_pos : 1 ≤ m
  hk_ge : m + 1 ≤ k
  hh_ge : h_min ≤ h
  hcoeff_pos : 0 < coeff
  hN_nonneg : 0 ≤ N
  hL_pos : 0 < L
  hy_pos : 0 < y
  hy_le_L : y ≤ L
  h_freq : coeff * (N / L) * (y / L) ^ (k - 1) - 1 ≤ P_m_card

/-- Convert a `MultiPrimeShortGapCert` with `m = 1`, `236 ≤ h_min`, and `48 ≤ k`
into a canonical `ShortGapCert`. -/
def MultiPrimeShortGapCert.toShortGapCert (c : MultiPrimeShortGapCert)
    (_hm1 : c.m = 1) (hhmin : 236 ≤ c.h_min) (hk48 : 48 ≤ c.k) : ShortGapCert where
  h := c.h
  exponent := c.k - 1
  coeff := c.coeff
  N := c.N
  L := c.L
  y := c.y
  P_card := c.P_m_card
  hh_ge := hhmin.trans c.hh_ge
  h_exp_ge := by omega
  hcoeff_pos := c.hcoeff_pos
  hL_pos := c.hL_pos
  hy_pos := c.hy_pos
  hy_le_L := c.hy_le_L
  h_freq := c.h_freq

/-- Field preservation for `MultiPrimeShortGapCert.toShortGapCert`. -/
theorem toShortGapCert_spec (c : MultiPrimeShortGapCert)
    (hm1 : c.m = 1) (hhmin : 236 ≤ c.h_min) (hk48 : 48 ≤ c.k) :
    let s := c.toShortGapCert hm1 hhmin hk48
    s.h = c.h ∧
      s.exponent = c.k - 1 ∧
      s.coeff = c.coeff ∧
      s.N = c.N ∧
      s.L = c.L ∧
      s.y = c.y ∧
      s.P_card = c.P_m_card := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Relative error budget for general `(m, k)` uniform `W_H` moment bounds. -/
structure MomentBudget (m k : ℕ) where
  eps_diag : ℝ
  margin_gain : ℝ
  eps_rough : ℝ
  heps_diag_nonneg : 0 ≤ eps_diag
  heps_rough_nonneg : 0 ≤ eps_rough
  hmargin_net : 0 < margin_gain - (m : ℝ) * eps_diag - eps_rough

/-- Combining `WHCert48Bridge.wh_tail_sum_le_half_eps` with the diagonal and roughness
budgets preserves strict positivity of `margin_gain - m * eps_diag - eps_rough`. -/
theorem wh_margin_preserved_gen (m k Q_H : ℕ)
    (w L eps C_diag eps_diag margin_gain eps_rough : ℝ)
    (hw : 1 < w) (hL : 1 ≤ L) (heps : 0 < eps)
    (hQ_pos : 0 < Q_H) (hQ_le : (Q_H : ℝ) ≤ L ^ (k.choose 2))
    (hp_gt : ∀ p ∈ Q_H.primeFactors, w < (p : ℝ))
    (hw_budget : ((k.choose 2 : ℕ) : ℝ) * Real.log L ≤ (eps / 2) * (w - 1))
    (hC_diag : 0 ≤ C_diag)
    (heps_diag_le : eps_diag ≤
      C_diag * (∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)))
    (hbudget : ((m : ℝ) * C_diag) * (eps / 2) + eps_rough < margin_gain) :
    0 < margin_gain - (m : ℝ) * eps_diag - eps_rough := by
  have htail := wh_tail_sum_le_half_eps k Q_H w L eps hw hL heps hQ_pos hQ_le hp_gt hw_budget
  have hdiag_le : eps_diag ≤ C_diag * (eps / 2) :=
    heps_diag_le.trans (mul_le_mul_of_nonneg_left htail hC_diag)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmul : (m : ℝ) * eps_diag ≤ (m : ℝ) * (C_diag * (eps / 2)) :=
    mul_le_mul_of_nonneg_left hdiag_le hm_nn
  linarith

/-- Build a `MomentBudget m k` directly from `WHCert48Bridge.wh_tail_sum_le_half_eps`. -/
def momentBudget_of_wh_tail (m k Q_H : ℕ)
    (w L eps C_diag eps_diag margin_gain eps_rough : ℝ)
    (hw : 1 < w) (hL : 1 ≤ L) (heps : 0 < eps)
    (hQ_pos : 0 < Q_H) (hQ_le : (Q_H : ℝ) ≤ L ^ (k.choose 2))
    (hp_gt : ∀ p ∈ Q_H.primeFactors, w < (p : ℝ))
    (hw_budget : ((k.choose 2 : ℕ) : ℝ) * Real.log L ≤ (eps / 2) * (w - 1))
    (hC_diag : 0 ≤ C_diag)
    (heps_diag_nn : 0 ≤ eps_diag) (heps_rough_nn : 0 ≤ eps_rough)
    (heps_diag_le : eps_diag ≤
      C_diag * (∑ p ∈ Q_H.primeFactors, Real.log (p : ℝ) / ((p : ℝ) - 1)))
    (hbudget : ((m : ℝ) * C_diag) * (eps / 2) + eps_rough < margin_gain) :
    MomentBudget m k where
  eps_diag := eps_diag
  margin_gain := margin_gain
  eps_rough := eps_rough
  heps_diag_nonneg := heps_diag_nn
  heps_rough_nonneg := heps_rough_nn
  hmargin_net :=
    wh_margin_preserved_gen m k Q_H w L eps C_diag eps_diag margin_gain eps_rough
      hw hL heps hQ_pos hQ_le hp_gt hw_budget hC_diag heps_diag_le hbudget

/-- Generalized uniform `W_H` moment inputs for arbitrary `(m, k)` with `1 ≤ m` and `m + 1 ≤ k`
over any index finset `I` and admissible pattern family `ℋ`. -/
structure UniformWHMomentInputsGen {ι τ : Type*}
    (I : Finset ι) (ℋ : Finset τ) (m k : ℕ)
    (X L C K_cap : ℝ) (budget : MomentBudget m k) where
  hm_pos : 1 ≤ m
  hk_ge : m + 1 ≤ k
  hX_nonneg : 0 ≤ X
  hL_pos : 0 < L
  hC_pos : 0 < C
  hK_pos : 0 < K_cap
  w : τ → ι → ℝ
  M : τ → ℝ
  rough : τ → ι → Prop
  pc : τ → ι → ℕ
  perPattern : ∀ H ∈ ℋ,
    (∀ n ∈ I, 0 ≤ w H n) ∧
    (∀ n ∈ I, pc H n ≤ k) ∧
    C * X / L ^ k ≤ M H ∧
    0 ≤ M H ∧
    ∑ n ∈ I, w H n ≤ (1 + budget.eps_diag) * M H ∧
    ((m : ℝ) + budget.margin_gain) * M H ≤ ∑ n ∈ I, w H n * (pc H n : ℝ) ∧
    (k : ℝ) * (∑ n ∈ I.filter (fun n => ¬ rough H n), w H n) ≤ budget.eps_rough * M H ∧
    (∀ n ∈ I, rough H n → w H n ≤ K_cap)

/-- Per-pattern lower bound on rough windows with at least `m + 1` prime sites from
`UniformWHMomentInputsGen`. -/
theorem good_windows_per_pattern_wh_gen {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {m k : ℕ}
    {X L C K_cap : ℝ} {budget : MomentBudget m k}
    (u : UniformWHMomentInputsGen I ℋ m k X L C K_cap budget)
    {H : τ} (hH : H ∈ ℋ) :
    ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
      (((k : ℝ) - (m : ℝ)) * K_cap)) * u.M H ≤
      ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
  obtain ⟨hw_nn, hpc_le, _, _, hDiag, hGain, hRough, hCap⟩ := u.perPattern H hH
  have hkm_pos : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (k : ℝ) := by exact_mod_cast (by have := u.hk_ge; omega : m < k)
    linarith
  have hden_pos : (0 : ℝ) < ((k : ℝ) - (m : ℝ)) * K_cap := mul_pos hkm_pos u.hK_pos
  have hpoint : ∀ n ∈ I,
      u.w H n * ((u.pc H n : ℝ) - (m : ℝ)) ≤
        (if u.rough H n ∧ m + 1 ≤ u.pc H n then ((k : ℝ) - (m : ℝ)) * K_cap else 0) +
        (if ¬ u.rough H n then (k : ℝ) * u.w H n else 0) := by
    intro n hn
    have hwn := hw_nn n hn
    have hpck : (u.pc H n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpc_le n hn
    by_cases hr : u.rough H n
    · by_cases hpm : m + 1 ≤ u.pc H n
      · simp only [hr, hpm, and_self, ↓reduceIte, not_true_eq_false, add_zero]
        have hwcap := hCap n hn hr
        have hdiff : (u.pc H n : ℝ) - (m : ℝ) ≤ (k : ℝ) - (m : ℝ) := by linarith
        have hdiff_nn : 0 ≤ (u.pc H n : ℝ) - (m : ℝ) := by
          have : (m : ℝ) ≤ (u.pc H n : ℝ) := by exact_mod_cast (by omega : m ≤ u.pc H n)
          linarith
        calc
          u.w H n * ((u.pc H n : ℝ) - (m : ℝ))
              ≤ K_cap * ((k : ℝ) - (m : ℝ)) :=
                mul_le_mul hwcap hdiff hdiff_nn u.hK_pos.le
          _ = ((k : ℝ) - (m : ℝ)) * K_cap := mul_comm _ _
      · simp only [hr, hpm, and_false, ↓reduceIte, not_true_eq_false, add_zero]
        have hle_m : (u.pc H n : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by omega : u.pc H n ≤ m)
        exact mul_nonpos_of_nonneg_of_nonpos hwn (by linarith)
    · simp only [hr, false_and, ↓reduceIte, not_false_eq_true, zero_add]
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hdiff : (u.pc H n : ℝ) - (m : ℝ) ≤ (k : ℝ) := by linarith
      calc
        u.w H n * ((u.pc H n : ℝ) - (m : ℝ))
            ≤ u.w H n * (k : ℝ) := mul_le_mul_of_nonneg_left hdiff hwn
        _ = (k : ℝ) * u.w H n := mul_comm _ _
  have hsum_ub :
      ∑ n ∈ I, u.w H n * ((u.pc H n : ℝ) - (m : ℝ)) ≤
        (((k : ℝ) - (m : ℝ)) * K_cap) *
          ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) +
        (k : ℝ) * (∑ n ∈ I.filter (fun n => ¬ u.rough H n), u.w H n) := by
    calc
      ∑ n ∈ I, u.w H n * ((u.pc H n : ℝ) - (m : ℝ))
          ≤ ∑ n ∈ I,
              ((if u.rough H n ∧ m + 1 ≤ u.pc H n then ((k : ℝ) - (m : ℝ)) * K_cap else 0) +
               (if ¬ u.rough H n then (k : ℝ) * u.w H n else 0)) :=
            Finset.sum_le_sum hpoint
      _ = (∑ n ∈ I, if u.rough H n ∧ m + 1 ≤ u.pc H n then ((k : ℝ) - (m : ℝ)) * K_cap else 0) +
          (∑ n ∈ I, if ¬ u.rough H n then (k : ℝ) * u.w H n else 0) :=
            Finset.sum_add_distrib
      _ = (((k : ℝ) - (m : ℝ)) * K_cap) *
            ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) +
          (k : ℝ) * (∑ n ∈ I.filter (fun n => ¬ u.rough H n), u.w H n) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hsum_lb :
      (budget.margin_gain - (m : ℝ) * budget.eps_diag) * u.M H ≤
        ∑ n ∈ I, u.w H n * ((u.pc H n : ℝ) - (m : ℝ)) := by
    have hexp :
        ∑ n ∈ I, u.w H n * ((u.pc H n : ℝ) - (m : ℝ)) =
          (∑ n ∈ I, u.w H n * (u.pc H n : ℝ)) - (m : ℝ) * (∑ n ∈ I, u.w H n) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_comm _ (m : ℝ), ← Finset.mul_sum]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h2 := mul_le_mul_of_nonneg_left hDiag hm_nn
    linarith
  have hfinal :
      (budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) * u.M H ≤
        (((k : ℝ) - (m : ℝ)) * K_cap) *
          ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- Summing `good_windows_per_pattern_wh_gen` over `H ∈ ℋ` yields hypothesis `(L)` for
arbitrary `(m, k)`. -/
theorem lower_bound_of_wh_gen {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {m k : ℕ}
    {X L C K_cap c_H y : ℝ} {budget : MomentBudget m k}
    (u : UniformWHMomentInputsGen I ℋ m k X L C K_cap budget)
    (hcH_pos : 0 < c_H) (hy_pos : 0 < y)
    (hH_card : c_H * y ^ k ≤ (ℋ.card : ℝ)) :
    let a := c_H * C *
      ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
        (((k : ℝ) - (m : ℝ)) * K_cap))
    let G : ι → ℕ := fun n => (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card
    0 < a ∧ a * X * (y / L) ^ k ≤ ((∑ n ∈ I, G n : ℕ) : ℝ) := by
  intro a G
  have hkm_pos : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (k : ℝ) := by exact_mod_cast (by have := u.hk_ge; omega : m < k)
    linarith
  have hcoef_pos :
      0 < (budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
        (((k : ℝ) - (m : ℝ)) * K_cap) :=
    div_pos budget.hmargin_net (mul_pos hkm_pos u.hK_pos)
  have ha_pos : 0 < a := mul_pos (mul_pos hcH_pos u.hC_pos) hcoef_pos
  refine ⟨ha_pos, ?_⟩
  have hswap :
      (∑ n ∈ I, G n) =
        ∑ H ∈ ℋ, (I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card := by
    simp only [G, Finset.card_filter]
    exact Finset.sum_comm
  have hswap_r :
      ((∑ n ∈ I, G n : ℕ) : ℝ) =
        ∑ H ∈ ℋ, ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
    rw [hswap]
    exact_mod_cast rfl
  rw [hswap_r]
  have hterm : ∀ H ∈ ℋ,
      ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
        (((k : ℝ) - (m : ℝ)) * K_cap)) * (C * X / L ^ k) ≤
        ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
    intro H hH
    have hM_lo := (u.perPattern H hH).2.2.1
    calc
      ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
          (((k : ℝ) - (m : ℝ)) * K_cap)) * (C * X / L ^ k)
          ≤ ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
              (((k : ℝ) - (m : ℝ)) * K_cap)) * u.M H :=
            mul_le_mul_of_nonneg_left hM_lo hcoef_pos.le
      _ ≤ ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) :=
            good_windows_per_pattern_wh_gen u hH
  have hsum_ge :
      (ℋ.card : ℝ) *
        (((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
          (((k : ℝ) - (m : ℝ)) * K_cap)) * (C * X / L ^ k)) ≤
        ∑ H ∈ ℋ, ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
    calc
      (ℋ.card : ℝ) *
          (((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
            (((k : ℝ) - (m : ℝ)) * K_cap)) * (C * X / L ^ k))
          = ∑ _H ∈ ℋ,
              ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
                (((k : ℝ) - (m : ℝ)) * K_cap)) * (C * X / L ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ H ∈ ℋ, ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) :=
            Finset.sum_le_sum hterm
  have hfac_nn :
      0 ≤ ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
        (((k : ℝ) - (m : ℝ)) * K_cap)) * (C * X / L ^ k) := by
    have hXL : 0 ≤ C * X / L ^ k :=
      div_nonneg (mul_nonneg u.hC_pos.le u.hX_nonneg) (pow_nonneg u.hL_pos.le k)
    exact mul_nonneg hcoef_pos.le hXL
  have hH_mul := mul_le_mul_of_nonneg_right hH_card hfac_nn
  have halg :
      a * X * (y / L) ^ k =
        (c_H * y ^ k) *
          (((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
            (((k : ℝ) - (m : ℝ)) * K_cap)) * (C * X / L ^ k)) := by
    rw [div_pow]
    dsimp only [a]
    ring
  have _ := hy_pos
  linarith

/-- Generalize `WHCert48Bridge.shortGapCert_of_smallGapTransfer` to arbitrary `m ≥ 1`,
`k ≥ m + 1`, and `h_min ≤ h`. -/
theorem multiPrimeShortGapCert_of_smallGapTransfer {ι : Type*}
    (I : Finset ι) (T G : ι → ℕ)
    (m k h_min h : ℕ) (hm : 1 ≤ m) (hk : m + 1 ≤ k) (hh : h_min ≤ h)
    (a b N L y P_m_card : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 ≤ N) (hL : 0 < L) (hy : 0 < y) (hyL : y ≤ L)
    (hlam_hi : y / L ≤ a / (2 * ((k : ℝ) + 1) * b))
    (hG : ∀ n ∈ I, G n ≤ (T n).choose k)
    (hL_bound : a * N * (y / L) ^ k ≤ (∑ n ∈ I, G n : ℕ))
    (hU_bound : ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) ≤ b * N * (y / L) ^ (k + 1))
    (hfiber : ((I.filter (fun n => T n = k ∧ 1 ≤ G n)).card : ℝ) - y ≤ P_m_card * y) :
    ∃ cert : MultiPrimeShortGapCert,
      cert.m = m ∧
      cert.k = k ∧
      cert.h_min = h_min ∧
      cert.h = h ∧
      cert.coeff = a / 2 ∧
      cert.N = N ∧
      cert.L = L ∧
      cert.y = y ∧
      cert.P_m_card = P_m_card := by
  have hk1 : 1 ≤ k := by omega
  have hS := good_windows_lower_bound I T G k a b N (y / L) hb hN
    (div_pos hy hL) hlam_hi hG hL_bound hU_bound
  have hfreq := small_gap_frequency_transfer k hk1 a N L y
    ((I.filter (fun n => T n = k ∧ 1 ≤ G n)).card : ℝ) P_m_card hL hy hS hfiber
  refine ⟨{
    m := m
    k := k
    h_min := h_min
    h := h
    coeff := a / 2
    N := N
    L := L
    y := y
    P_m_card := P_m_card
    hm_pos := hm
    hk_ge := hk
    hh_ge := hh
    hcoeff_pos := by positivity
    hN_nonneg := hN
    hL_pos := hL
    hy_pos := hy
    hy_le_L := hyL
    h_freq := hfreq
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end `MultiPrimeShortGapCert` directly from `UniformWHMomentInputsGen` + `(U)` +
fiber counting for arbitrary `(m, k)`. -/
theorem multiPrimeShortGapCert_of_wh_gen {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {m k : ℕ}
    {X L C K_cap c_H b y P_m_card : ℝ} {budget : MomentBudget m k}
    (u : UniformWHMomentInputsGen I ℋ m k X L C K_cap budget)
    (T : ι → ℕ) (h_min h : ℕ) (hh : h_min ≤ h)
    (hcH_pos : 0 < c_H) (hb : 0 < b) (hy_pos : 0 < y) (hyL : y ≤ L)
    (hH_card : c_H * y ^ k ≤ (ℋ.card : ℝ))
    (hG_le : ∀ n ∈ I,
      (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card ≤ (T n).choose k)
    (hU : ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) ≤ b * X * (y / L) ^ (k + 1))
    (hlam_hi :
      y / L ≤
        (c_H * C *
          ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
            (((k : ℝ) - (m : ℝ)) * K_cap))) /
          (2 * ((k : ℝ) + 1) * b))
    (hfiber :
      ((I.filter (fun n =>
        T n = k ∧ 1 ≤ (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card)).card : ℝ) - y ≤
        P_m_card * y) :
    let a := c_H * C *
      ((budget.margin_gain - (m : ℝ) * budget.eps_diag - budget.eps_rough) /
        (((k : ℝ) - (m : ℝ)) * K_cap))
    ∃ cert : MultiPrimeShortGapCert,
      cert.m = m ∧
      cert.k = k ∧
      cert.h_min = h_min ∧
      cert.h = h ∧
      cert.coeff = a / 2 ∧
      cert.N = X ∧
      cert.L = L ∧
      cert.y = y ∧
      cert.P_m_card = P_m_card := by
  intro a
  obtain ⟨ha_pos, hL_bd⟩ := lower_bound_of_wh_gen u hcH_pos hy_pos hH_card
  exact multiPrimeShortGapCert_of_smallGapTransfer I T
    (fun n => (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card)
    m k h_min h u.hm_pos u.hk_ge hh a b X L y P_m_card
    ha_pos hb u.hX_nonneg u.hL_pos hy_pos hyL hlam_hi hG_le hL_bd hU hfiber

/-- Instantiation 1 (`m = 1`, `k = 50`): certified `MultiPrimeShortGapCert` with
`exponent = A(1) = 49 = fixedTupleExponent`, plus conversion to `ShortGapCert`. -/
theorem cert_m1_k50_eq_49 {ι : Type*}
    (I : Finset ι) (T G : ι → ℕ)
    (h : ℕ) (hh : 246 ≤ h)
    (a b N L y P_card : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 ≤ N) (hL : 0 < L) (hy : 0 < y) (hyL : y ≤ L)
    (hlam_hi : y / L ≤ a / (2 * ((50 : ℝ) + 1) * b))
    (hG : ∀ n ∈ I, G n ≤ (T n).choose 50)
    (hL_bound : a * N * (y / L) ^ 50 ≤ (∑ n ∈ I, G n : ℕ))
    (hU_bound : ((∑ n ∈ I, (T n).choose 51 : ℕ) : ℝ) ≤ b * N * (y / L) ^ 51)
    (hfiber : ((I.filter (fun n => T n = 50 ∧ 1 ≤ G n)).card : ℝ) - y ≤ P_card * y) :
    ∃ (cert : MultiPrimeShortGapCert) (sc : ShortGapCert),
      cert.m = 1 ∧
      cert.k = 50 ∧
      cert.k - 1 = fixedTupleExponent ∧
      sc.exponent = 49 ∧
      sc.h = h ∧
      sc.coeff = a / 2 ∧
      sc.P_card = P_card := by
  obtain ⟨cert, hm, hk, hhmin, hh_eq, hcoeff, _, _, _, hP⟩ :=
    multiPrimeShortGapCert_of_smallGapTransfer I T G 1 50 246 h le_rfl (by omega) hh
      a b N L y P_card ha hb hN hL hy hyL hlam_hi hG hL_bound hU_bound hfiber
  let sc := cert.toShortGapCert hm (by omega) (by omega)
  refine ⟨cert, sc, hm, hk, by unfold fixedTupleExponent; omega,
    by change cert.k - 1 = 49; omega, hh_eq, hcoeff, hP⟩

/-- For every `m ≥ 1`, `m + 1 ≤ Nat.ceil (16 * Real.exp (4 * m))`. -/
theorem m_add_one_le_ceil_16_exp (m : ℕ) (_hm : 1 ≤ m) :
    m + 1 ≤ Nat.ceil (16 * Real.exp (4 * (m : ℝ))) := by
  have h1 : 4 * (m : ℝ) + 1 ≤ Real.exp (4 * (m : ℝ)) := Real.add_one_le_exp (4 * (m : ℝ))
  have h2 : ((m + 1 : ℕ) : ℝ) ≤ 16 * Real.exp (4 * (m : ℝ)) := by
    push_cast
    linarith
  exact_mod_cast h2.trans (Nat.le_ceil _)

/-- `MultiPrimeExponentBound` witness matching `k = ceil(16 * exp(4m))` for all `m ≥ 1`
(with `A(1) = 49` at `m = 1` and `A(m) = ceil(16 * exp(4m)) - 1` for `m ≥ 2`). -/
noncomputable def multiPrime_exp16_witness (m : ℕ) (hm : 1 ≤ m) :
    MultiPrimeExponentBound :=
  if h1 : m = 1 then
    { m := 1
      hm_pos := le_rfl
      exponentBound := fixedTupleExponent
      expUpper := (fixedTupleExponent : ℝ)
      h_bound_le := le_rfl
      h_base_m1 := fun _ => rfl }
  else
    let k := Nat.ceil (16 * Real.exp (4 * (m : ℝ)))
    { m := m
      hm_pos := hm
      exponentBound := k - 1
      expUpper := 16 * Real.exp (4 * (m : ℝ))
      h_bound_le := by
        have hpos : 0 < 16 * Real.exp (4 * (m : ℝ)) := by positivity
        have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
        rw [hcast]
        have hlt := Nat.ceil_lt_add_one hpos.le
        linarith
      h_base_m1 := fun h => absurd h h1 }

/-- Instantiation 2 (`m ≥ 1`, `k = ceil(16 * exp(4m))`): certified `MultiPrimeShortGapCert`
with `A(m) = ceil(16 * exp(4m)) - 1 ≤ ceil(16 * exp(4m)) - 1` for every `m ≥ 1`. -/
theorem cert_exp16_all_m {ι : Type*}
    (I : Finset ι) (T G : ι → ℕ)
    (m h_min h : ℕ) (hm : 1 ≤ m) (hh : h_min ≤ h)
    (a b N L y P_m_card : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hN : 0 ≤ N) (hL : 0 < L) (hy : 0 < y) (hyL : y ≤ L)
    (hlam_hi :
      y / L ≤ a / (2 * ((Nat.ceil (16 * Real.exp (4 * (m : ℝ))) : ℝ) + 1) * b))
    (hG : ∀ n ∈ I, G n ≤ (T n).choose (Nat.ceil (16 * Real.exp (4 * (m : ℝ)))))
    (hL_bound :
      a * N * (y / L) ^ (Nat.ceil (16 * Real.exp (4 * (m : ℝ)))) ≤ (∑ n ∈ I, G n : ℕ))
    (hU_bound :
      ((∑ n ∈ I, (T n).choose (Nat.ceil (16 * Real.exp (4 * (m : ℝ))) + 1) : ℕ) : ℝ) ≤
        b * N * (y / L) ^ (Nat.ceil (16 * Real.exp (4 * (m : ℝ))) + 1))
    (hfiber :
      ((I.filter (fun n =>
        T n = Nat.ceil (16 * Real.exp (4 * (m : ℝ))) ∧ 1 ≤ G n)).card : ℝ) - y ≤
        P_m_card * y) :
    let k := Nat.ceil (16 * Real.exp (4 * (m : ℝ)))
    ∃ cert : MultiPrimeShortGapCert,
      cert.m = m ∧
      cert.k = k ∧
      cert.k - 1 = k - 1 ∧
      ((cert.k - 1 : ℕ) : ℝ) ≤ 16 * Real.exp (4 * (m : ℝ)) ∧
      cert.coeff = a / 2 ∧
      cert.P_m_card = P_m_card := by
  intro k
  have hk_ge : m + 1 ≤ k := m_add_one_le_ceil_16_exp m hm
  obtain ⟨cert, hm_eq, hk_eq, _, _, hcoeff, _, _, _, hP⟩ :=
    multiPrimeShortGapCert_of_smallGapTransfer I T G m k h_min h hm hk_ge hh
      a b N L y P_m_card ha hb hN hL hy hyL hlam_hi hG hL_bound hU_bound hfiber
  have hpos : 0 < 16 * Real.exp (4 * (m : ℝ)) := by positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hupper : ((cert.k - 1 : ℕ) : ℝ) ≤ 16 * Real.exp (4 * (m : ℝ)) := by
    rw [hk_eq]
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
    rw [hcast]
    have hlt := Nat.ceil_lt_add_one hpos.le
    linarith
  exact ⟨cert, hm_eq, hk_eq, congrArg (fun x => x - 1) hk_eq, hupper, hcoeff, hP⟩

#print axioms MultiPrimeShortGapCert.toShortGapCert
#print axioms toShortGapCert_spec
#print axioms wh_margin_preserved_gen
#print axioms momentBudget_of_wh_tail
#print axioms good_windows_per_pattern_wh_gen
#print axioms lower_bound_of_wh_gen
#print axioms multiPrimeShortGapCert_of_smallGapTransfer
#print axioms multiPrimeShortGapCert_of_wh_gen
#print axioms cert_m1_k50_eq_49
#print axioms m_add_one_le_ceil_16_exp
#print axioms multiPrime_exp16_witness
#print axioms cert_exp16_all_m

end TwinPrimes.ShortGapFrequency.UniformWHBridgeGen
