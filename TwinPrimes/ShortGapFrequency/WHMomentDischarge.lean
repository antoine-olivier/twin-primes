import TwinPrimes.ShortGapFrequency.WHCert48Bridge

/-!
# Finer Discharge of `UniformWHMomentInputs`: Gain Field from Mollification Atoms

This module refines the `W_H ↔ C47` bridge of `WHCert48Bridge` by decomposing the
single opaque analytic *gain* field of `UniformWHMomentInputs`

  `(C47Exact.num / C47Exact.den - eps_gain) * M ≤ ∑ n, C47.Sieve.gain H c T n`

into two strictly cleaner analytic atoms, matching the analytic-audit decomposition
(`02-short-gaps-analytic-audit.md` §1.2, §2.2):

1. an **ideal `L²` projection mass** lower bound
   `(num / den) * M ≤ ∑ n ∑ i∈primeSites, projection²`, and
2. a **mollification defect** budget
   `∑ n ∑ i∈primeSites, (projection − T)² ≤ eps_gain * M`.

The connection is exact and uses the *actual* definition of `C47.Sieve.gain`
(`∑ i∈primeSites, (2·projection·T − T²)`) through the pointwise quadratic identity
`2 u g − g² = u² − (u − g)²`, so no analytic prime-distribution axiom is added:
the two atoms remain the sole analytic inputs, but each is now an isolated,
quantitatively meaningful quantity rather than a black-box lower bound on `gain`.

The capstone `uniformWHMomentInputs_of_atoms` builds a full `UniformWHMomentInputs`
from per-pattern data in which the gain obligation is replaced by the two atoms
above, and `shortGapCert_47_of_atoms` carries this all the way to a `ShortGapCert`
at `exponent = 47` via `WHCert48Bridge.shortGapCert_of_wh_cert48`.

@domain ShortGapFrequency
@role wh-moment-gain-discharge
@status conditional
@requires WHCert48Bridge
@provides gain_quad_identity, gain_sum_lower, gain_field_of_mollification, WHMomentAtoms, uniformWHMomentInputs_of_atoms, shortGapCert_47_of_atoms
@combines-with Exp47AnalyticClosure, LowerMoments, Cert48Signed
-/

namespace TwinPrimes.ShortGapFrequency.WHMomentDischarge

open Finset Filter
open scoped Classical
open TwinPrimes.ShortGapFrequency.WHCert48Bridge

set_option autoImplicit false

/-! ## 1. Pointwise and aggregate mollification identity for `C47.Sieve.gain` -/

/-- The `C47.Sieve.gain` summand is the exact mollification quadratic form: for every
window `n`, `gain = ‖projection‖² − ‖projection − T‖²` over the prime sites, directly
from `2 u g − g² = u² − (u − g)²`. -/
theorem gain_quad_identity (H : C47.Sieve.NS) (c : ℕ → C47.Sieve.Choice H → ℝ)
    (T : ℕ → ℕ → ℝ) (n : ℕ) :
    C47.Sieve.gain H c T n =
      (∑ i ∈ C47.primeSites n H, C47.Sieve.projection H c n i ^ 2) -
      (∑ i ∈ C47.primeSites n H, (C47.Sieve.projection H c n i - T n i) ^ 2) := by
  unfold C47.Sieve.gain
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Aggregate mollification lower bound: if the ideal `L²` projection mass on
`origins X h` is at least `Gideal` and the total mollification defect is at most
`defect`, then `∑ n, gain ≥ Gideal − defect`. -/
theorem gain_sum_lower {X : ℝ} {H : C47.Sieve.NS} {c : ℕ → C47.Sieve.Choice H → ℝ}
    {T : ℕ → ℕ → ℝ} {h : ℕ} {Gideal defect : ℝ}
    (hideal : Gideal ≤
      ∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
        C47.Sieve.projection H c n i ^ 2)
    (hdefect :
      ∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
        (C47.Sieve.projection H c n i - T n i) ^ 2 ≤ defect) :
    Gideal - defect ≤ ∑ n ∈ C47.origins X h, C47.Sieve.gain H c T n := by
  have hrw : ∑ n ∈ C47.origins X h, C47.Sieve.gain H c T n =
      (∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
          C47.Sieve.projection H c n i ^ 2) -
      (∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
          (C47.Sieve.projection H c n i - T n i) ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => gain_quad_identity H c T n
  rw [hrw]; linarith

/-- Discharge of the `UniformWHMomentInputs` *gain* field from the two mollification
atoms: ideal projection mass `(num / den) * M` and defect `≤ eps_gain * M` give the
packaged gain lower bound `(num / den − eps_gain) * M ≤ ∑ n, gain`. -/
theorem gain_field_of_mollification {X : ℝ} {H : C47.Sieve.NS}
    {c : ℕ → C47.Sieve.Choice H → ℝ} {T : ℕ → ℕ → ℝ} {h : ℕ} {M eps_gain : ℝ}
    (hideal : (C47Exact.num : ℝ) / (C47Exact.den : ℝ) * M ≤
      ∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
        C47.Sieve.projection H c n i ^ 2)
    (hdefect :
      ∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
        (C47.Sieve.projection H c n i - T n i) ^ 2 ≤ eps_gain * M) :
    ((C47Exact.num : ℝ) / (C47Exact.den : ℝ) - eps_gain) * M ≤
      ∑ n ∈ C47.origins X h, C47.Sieve.gain H c T n := by
  have hb := gain_sum_lower
    (Gideal := (C47Exact.num : ℝ) / (C47Exact.den : ℝ) * M)
    (defect := eps_gain * M) hideal hdefect
  have hring : ((C47Exact.num : ℝ) / (C47Exact.den : ℝ) - eps_gain) * M =
      (C47Exact.num : ℝ) / (C47Exact.den : ℝ) * M - eps_gain * M := by ring
  rw [hring]; linarith

/-! ## 2. Capstone: build `UniformWHMomentInputs` from per-pattern mollification atoms -/

/-- Per-pattern mollification atoms discharging `UniformWHMomentInputs`. Identical to the
`perPattern` obligation of `WHCert48Bridge.UniformWHMomentInputs`, except that the single
gain lower bound is replaced by the two cleaner atoms of `gain_field_of_mollification`
(ideal projection `L²` mass and mollification defect). -/
def WHMomentAtoms (X δ C J eps_diag eps_gain : ℝ) (h : ℕ) : Prop :=
  ∀ H ∈ C47.patterns h, ∃ (W_H : ℕ) (F : (↥H → ℝ) → ℝ) (T : ℕ → ℕ → ℝ) (M : ℝ),
    0 < W_H ∧
    C47.Sieve.Profile H F J ∧
    C * X / Real.log X ^ 48 ≤ M ∧
    0 ≤ M ∧
    let c := C47.Sieve.coeff X W_H H F
    (∑ n ∈ C47.origins X h, C47.Sieve.amplitude H c n ^ 2) ≤ (1 + eps_diag) * M ∧
    (C47Exact.num : ℝ) / (C47Exact.den : ℝ) * M ≤
      ∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
        C47.Sieve.projection H c n i ^ 2 ∧
    ∑ n ∈ C47.origins X h, ∑ i ∈ C47.primeSites n H,
        (C47.Sieve.projection H c n i - T n i) ^ 2 ≤ eps_gain * M ∧
    47 * (∑ n ∈ (C47.origins X h).filter (fun n => ¬ H ⊆ C47.sites X δ n h),
      C47.Sieve.amplitude H c n ^ 2) ≤ M / 16000

/-- Capstone discharge: per-pattern mollification atoms with the uniform error budgets
`eps_diag ≤ 1/32000`, `eps_gain ≤ 1/3200` assemble a full `UniformWHMomentInputs`. -/
theorem uniformWHMomentInputs_of_atoms {X δ C J eps_diag eps_gain : ℝ} {h : ℕ}
    (heps_diag : eps_diag ≤ (1 : ℝ) / 32000)
    (heps_gain : eps_gain ≤ (1 : ℝ) / 3200)
    (ha : WHMomentAtoms X δ C J eps_diag eps_gain h) :
    UniformWHMomentInputs X δ C J eps_diag eps_gain h := by
  refine ⟨heps_diag, heps_gain, ?_⟩
  intro H hH
  obtain ⟨W_H, F, T, M, hW, hProf, hM_lo, hM_nn, hDiag, hIdeal, hDefect, hRough⟩ := ha H hH
  exact ⟨W_H, F, T, M, hW, hProf, hM_lo, hM_nn, hDiag,
    gain_field_of_mollification hIdeal hDefect, hRough⟩

/-- End-to-end: uniform per-pattern mollification atoms over `236 ≤ h ≤ log X` yield a
`ShortGapCert` at `exponent = 47` through `WHCert48Bridge.shortGapCert_of_wh_cert48`. -/
theorem shortGapCert_47_of_atoms (δ C J eps_diag eps_gain : ℝ)
    (hd : 0 < δ) (hc : 0 < C) (hj : 0 < J)
    (heps_diag : eps_diag ≤ (1 : ℝ) / 32000)
    (heps_gain : eps_gain ≤ (1 : ℝ) / 3200)
    (ha : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      WHMomentAtoms X δ C J eps_diag eps_gain h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h : ℝ) ≤ Real.log X →
      ∃ cert : TwinPrimes.Contracts.ShortGap.ShortGapCert,
        cert.h = h ∧
        cert.exponent = 47 ∧
        cert.coeff = c ∧
        cert.N = X ∧
        cert.L = Real.log X ∧
        cert.y = (h : ℝ) ∧
        cert.P_card = ((C47.starts X h).card : ℝ) := by
  refine shortGapCert_of_wh_cert48 δ C J eps_diag eps_gain hd hc hj ?_
  filter_upwards [ha] with X hX h hh hl
  exact uniformWHMomentInputs_of_atoms heps_diag heps_gain (hX h hh hl)

#print axioms gain_quad_identity
#print axioms gain_sum_lower
#print axioms gain_field_of_mollification
#print axioms uniformWHMomentInputs_of_atoms
#print axioms shortGapCert_47_of_atoms

end TwinPrimes.ShortGapFrequency.WHMomentDischarge
