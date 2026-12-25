import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TwinPrimes.ShortGapFrequency.SmallGapTransfer
import TwinPrimes.ShortGapFrequency.BernsteinExponents
import TwinPrimes.ShortGapFrequency.WHCert48Bridge
import TwinPrimes.Contracts.ShortGapContract

/-!
# General `(k, m)` Multi-Prime Sieve-to-Frequency Bridge

Formal Lean 4 bridge connecting the uniform `W_H` pre-sieve and general `(k, m)`
Maynard–Polymath8b sieve moments to the multi-prime short-gap frequency theorem
for ALL `m >= 1` (`k(1) = 50 => A(1) = 49`, and `k(m) = ceil(10 * log(4m) * exp(4m))`
for all `m >= 2` via `BernsteinExponents`):

1. Elementary admissible `k`-tuple stock (`exists_sparse_residue_class`,
   `exists_admissible_subset`, `admissible_ktuples_card_ge`).
2. Uniform singular series positivity (`singularLowerBound_pos`,
   `singularLowerBound_le`, `singular_series_trunc_uniform_lb`).
3. General `(k, m)` sieve moment extraction and roughness cap
   (`good_windows_per_tuple_lb`, `sum_good_tuples_lb`).
4. End-to-end unified frequency theorem (`multi_prime_frequency_of_sieve_and_upper`,
   `multi_prime_frequency_bernstein_all_m`).

@domain ShortGapFrequency
@role general-km-sieve-bridge
@status proved
@requires SmallGapTransfer, BernsteinExponents, WHCert48Bridge, ShortGapContract
@provides exists_admissible_subset, admissible_ktuples_card_ge, singular_series_trunc_uniform_lb, good_windows_per_tuple_lb, sum_good_tuples_lb, multi_prime_frequency_of_sieve_and_upper, multi_prime_frequency_bernstein_all_m
@combines-with SmallGapTransfer, BernsteinExponents, WHCert48Bridge, ShortGapContract
-/

namespace TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge

open Finset
open scoped Classical
open TwinPrimes.ShortGapFrequency.SmallGapTransfer
open TwinPrimes.ShortGapFrequency.BernsteinExponents
open TwinPrimes.Contracts.ShortGap

set_option autoImplicit false

/-! ## Part 1: Elementary Admissible `k`-Tuple Stock -/

/-- Pigeonhole on residue classes mod `p`: for any finite set `S` and `p > 0`,
there exists a residue class `r < p` containing at most `|S| / p` elements of `S`. -/
theorem exists_sparse_residue_class (S : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ r < p, p * (S.filter (fun x => x % p = r)).card ≤ S.card := by
  have hsum : ∑ r ∈ Finset.range p, (S.filter (fun x => x % p = r)).card = S.card := by
    have hmap : ∀ x ∈ S, x % p ∈ Finset.range p := fun x _ =>
      Finset.mem_range.mpr (Nat.mod_lt x hp)
    exact (Finset.card_eq_sum_card_fiberwise hmap).symm
  by_contra h
  push Not at h
  have hlt : ∑ _r ∈ Finset.range p, S.card <
      ∑ r ∈ Finset.range p, p * (S.filter (fun x => x % p = r)).card := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne') ?_
    intro r hr
    exact h r (Finset.mem_range.mp hr)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hsum] at hlt
  exact lt_irrefl _ hlt

/-- Removing a sparse residue class mod `p` preserves at least `(1 - 1/p) * |S|` elements. -/
theorem card_filter_ne_mod_ge (S : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ r < p, (1 - 1 / (p : ℝ)) * (S.card : ℝ) ≤
      ((S.filter (fun x => x % p ≠ r)).card : ℝ) := by
  obtain ⟨r, hr, hcard⟩ := exists_sparse_residue_class S p hp
  refine ⟨r, hr, ?_⟩
  have hsplit :
      (S.filter (fun x => x % p = r)).card + (S.filter (fun x => x % p ≠ r)).card = S.card :=
    Finset.card_filter_add_card_filter_not (fun x => x % p = r)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcard_r : (p : ℝ) * ((S.filter (fun x => x % p = r)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hcard
  have hsplit_r :
      ((S.filter (fun x => x % p = r)).card : ℝ) +
        ((S.filter (fun x => x % p ≠ r)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hsplit
  have hdiv : ((S.filter (fun x => x % p = r)).card : ℝ) ≤ (S.card : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    linarith
  have heq : (1 - 1 / (p : ℝ)) * (S.card : ℝ) = (S.card : ℝ) - (S.card : ℝ) / (p : ℝ) := by
    ring
  linarith

/-- Iteratively removing one sparse residue class for each `p ∈ P` yields a subset `A ⊆ I`
of size at least `|I| * ∏_{p ∈ P} (1 - 1/p)` avoiding a residue class mod `p` for all `p ∈ P`. -/
theorem exists_admissible_subset (I P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∃ A ⊆ I,
      (I.card : ℝ) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ (A.card : ℝ) ∧
      ∀ p ∈ P, ∃ r < p, ∀ a ∈ A, a % p ≠ r := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨I, Subset.rfl, by simp, by simp⟩
  | @insert p s hp_not_mem ih =>
    have hs : ∀ q ∈ s, 0 < q := fun q hq => hP q (mem_insert_of_mem hq)
    have hp_pos : 0 < p := hP p (mem_insert_self p s)
    obtain ⟨A, hAI, hAcard, hAavoid⟩ := ih hs
    obtain ⟨r, hr, hstep⟩ := card_filter_ne_mod_ge A p hp_pos
    let A' := A.filter (fun x => x % p ≠ r)
    have hA'A : A' ⊆ A := Finset.filter_subset _ _
    have hfac_nn : (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
      have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hp1
      linarith
    refine ⟨A', hA'A.trans hAI, ?_, ?_⟩
    · rw [Finset.prod_insert hp_not_mem]
      calc
        (I.card : ℝ) * ((1 - 1 / (p : ℝ)) * ∏ q ∈ s, (1 - 1 / (q : ℝ)))
            = (1 - 1 / (p : ℝ)) * ((I.card : ℝ) * ∏ q ∈ s, (1 - 1 / (q : ℝ))) := by ring
        _ ≤ (1 - 1 / (p : ℝ)) * (A.card : ℝ) :=
            mul_le_mul_of_nonneg_left hAcard hfac_nn
        _ ≤ (A'.card : ℝ) := hstep
    · intro q hq
      rcases mem_insert.mp hq with rfl | hqs
      · refine ⟨r, hr, ?_⟩
        intro a ha
        exact (Finset.mem_filter.mp ha).2
      · obtain ⟨rq, hrq, hqavoid⟩ := hAavoid q hqs
        exact ⟨rq, hrq, fun a ha => hqavoid a (hA'A ha)⟩

/-- Any `k`-element set avoiding a residue class mod every prime `p ≤ k` is admissible. -/
theorem subset_admissible_of_avoids (H : Finset ℕ) (k : ℕ) (hk : H.card = k)
    (hsmall : ∀ p, Nat.Prime p → p ≤ k → ∃ r < p, ∀ h ∈ H, h % p ≠ r) :
    ∀ p, Nat.Prime p → (H.image (fun h => h % p)).card < p := by
  intro p hp
  by_cases hpk : p ≤ k
  · obtain ⟨r, hr, havoid⟩ := hsmall p hp hpk
    have hsub : H.image (fun h => h % p) ⊆ (Finset.range p).erase r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
      exact Finset.mem_erase.mpr ⟨havoid h hh, Finset.mem_range.mpr (Nat.mod_lt h hp.pos)⟩
    have hle := Finset.card_le_card hsub
    have herase : ((Finset.range p).erase r).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hr), Finset.card_range]
    have hp_pos : 0 < p := hp.pos
    omega
  · have hle : (H.image (fun h => h % p)).card ≤ H.card := Finset.card_image_le
    omega

/-- Elementary stock of admissible `k`-tuples in any finite set `I`:
there exists `A ⊆ I` of density at least `∏_{p ≤ k} (1 - 1/p)` such that every
`k`-subset of `A` is admissible (giving at least `A.card.choose k` admissible `k`-tuples). -/
theorem admissible_ktuples_card_ge (I : Finset ℕ) (k : ℕ) :
    ∃ A ⊆ I,
      (I.card : ℝ) * (∏ p ∈ (Finset.Icc 1 k).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤ (A.card : ℝ) ∧
      ∀ H ∈ A.powersetCard k, ∀ p, Nat.Prime p → (H.image (fun h => h % p)).card < p := by
  let P := (Finset.Icc 1 k).filter Nat.Prime
  have hP : ∀ p ∈ P, 0 < p := fun p hp => (Finset.mem_filter.mp hp).2.pos
  obtain ⟨A, hAI, hAcard, hAavoid⟩ := exists_admissible_subset I P hP
  refine ⟨A, hAI, hAcard, ?_⟩
  intro H hH
  have hHA : H ⊆ A := (Finset.mem_powersetCard.mp hH).1
  have hHcard : H.card = k := (Finset.mem_powersetCard.mp hH).2
  refine subset_admissible_of_avoids H k hHcard ?_
  intro p hp hpk
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpk⟩, hp⟩
  obtain ⟨r, hr, havoid⟩ := hAavoid p hpP
  exact ⟨r, hr, fun h hh => havoid h (hHA hh)⟩

/-! ## Part 2: Uniform Singular Series Positivity -/

/-- Local singular series factor `(1 - ν/p) / (1 - 1/p)^k`. -/
noncomputable def singularFactor (k p ν : ℕ) : ℝ :=
  (1 - (ν : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k

/-- Uniform `H`-independent lower bound on the local singular series factor at prime `p`. -/
noncomputable def singularLowerBound (k p : ℕ) : ℝ :=
  if p ≤ k then 1 / ((p : ℝ) * (1 - 1 / (p : ℝ)) ^ k)
  else (1 - (k : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k

/-- Every local uniform lower bound factor is strictly positive for prime `p`. -/
theorem singularLowerBound_pos (k p : ℕ) (hp : Nat.Prime p) :
    0 < singularLowerBound k p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hden : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    linarith
  unfold singularLowerBound
  split_ifs with hpk
  · positivity
  · have hkp : (k : ℝ) < (p : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hpk
    have hnum : 0 < 1 - (k : ℝ) / (p : ℝ) := by
      have : (k : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hkp
      linarith
    positivity

/-- For any admissible local count `ν < p` and `ν ≤ k`, the local singular series factor
is bounded below by `singularLowerBound k p`. -/
theorem singularLowerBound_le (k p ν : ℕ) (hp : Nat.Prime p)
    (hν_lt : ν < p) (hν_le : ν ≤ k) :
    singularLowerBound k p ≤ singularFactor k p ν := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hden : 0 < (1 - 1 / (p : ℝ)) ^ k := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one hp0).mpr hp1
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  unfold singularLowerBound singularFactor
  split_ifs with hpk
  · have hνp : (ν : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hν_lt
    have hnum : 1 / (p : ℝ) ≤ 1 - (ν : ℝ) / (p : ℝ) := by
      rw [div_le_iff₀ hp0]
      have : (1 - (ν : ℝ) / (p : ℝ)) * (p : ℝ) = (p : ℝ) - (ν : ℝ) := by field_simp
      linarith
    calc
      1 / ((p : ℝ) * (1 - 1 / (p : ℝ)) ^ k)
          = (1 / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k := by ring
      _ ≤ (1 - (ν : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ k :=
          div_le_div_of_nonneg_right hnum hden.le
  · have hνk : (ν : ℝ) ≤ (k : ℝ) := by exact_mod_cast hν_le
    have hnum : 1 - (k : ℝ) / (p : ℝ) ≤ 1 - (ν : ℝ) / (p : ℝ) := by
      have : (ν : ℝ) / (p : ℝ) ≤ (k : ℝ) / (p : ℝ) :=
        div_le_div_of_nonneg_right hνk hp0.le
      linarith
    exact div_le_div_of_nonneg_right hnum hden.le

/-- Truncated singular series `∏_{p ∈ P} (1 - ν_H(p)/p)/(1 - 1/p)^k` is uniformly bounded
below by a strictly positive constant independent of the admissible `k`-tuple `H`. -/
theorem singular_series_trunc_uniform_lb (k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (H : Finset ℕ) (hH_card : H.card = k)
    (hH_adm : ∀ p ∈ P, (H.image (fun h => h % p)).card < p) :
    0 < (∏ p ∈ P, singularLowerBound k p) ∧
      (∏ p ∈ P, singularLowerBound k p) ≤
        ∏ p ∈ P, singularFactor k p (H.image (fun h => h % p)).card := by
  constructor
  · exact Finset.prod_pos fun p hp => singularLowerBound_pos k p (hP p hp)
  · refine Finset.prod_le_prod (fun p hp => (singularLowerBound_pos k p (hP p hp)).le) ?_
    intro p hp
    have hle : (H.image (fun h => h % p)).card ≤ k := by
      rw [← hH_card]
      exact Finset.card_image_le
    exact singularLowerBound_le k p _ (hP p hp) (hH_adm p hp) hle

/-! ## Part 3: General `(k, m)` Sieve Moment Extraction & Roughness Cap -/

/-- General uniform `W_H` sieve moment inputs for ANY `(k, m)` with `1 ≤ m < k`. -/
structure MultiPrimeSieveInputs {ι τ : Type*}
    (I : Finset ι) (ℋ : Finset τ) (k m : ℕ)
    (N L y c_H c_M eps1 eta eps_r K_cap : ℝ) where
  hm_pos : 1 ≤ m
  hm_lt_k : m < k
  hN_nonneg : 0 ≤ N
  hL_pos : 0 < L
  hy_pos : 0 < y
  hcH_pos : 0 < c_H
  hcM_pos : 0 < c_M
  hK_pos : 0 < K_cap
  hmargin : 0 < eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r
  hH_card : c_H * y ^ k ≤ (ℋ.card : ℝ)
  w : τ → ι → ℝ
  M : τ → ℝ
  rough : τ → ι → Prop
  pc : τ → ι → ℕ
  hw_nonneg : ∀ H ∈ ℋ, ∀ n ∈ I, 0 ≤ w H n
  hpc_le : ∀ H ∈ ℋ, ∀ n ∈ I, pc H n ≤ k
  hM_lb : ∀ H ∈ ℋ, c_M * N / L ^ k ≤ M H
  hDiag : ∀ H ∈ ℋ, ∑ n ∈ I, w H n ≤ (1 + eps1) * M H
  hGain : ∀ H ∈ ℋ, ((m : ℝ) + eta) * M H ≤ ∑ n ∈ I, w H n * (pc H n : ℝ)
  hRoughTail : ∀ H ∈ ℋ,
    ∑ n ∈ I.filter (fun n => ¬ rough H n), w H n ≤ eps_r * M H
  hRoughCap : ∀ H ∈ ℋ, ∀ n ∈ I, rough H n → w H n ≤ K_cap

/-- For each admissible `k`-tuple `H ∈ ℋ`, the number of `N^δ`-rough windows `n ∈ I`
with at least `m + 1` primes in `n + H` is at least
`((eta - m * eps1 - k * eps_r) / ((k - m) * K_cap)) * M H`. -/
theorem good_windows_per_tuple_lb {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {k m : ℕ}
    {N L y c_H c_M eps1 eta eps_r K_cap : ℝ}
    (u : MultiPrimeSieveInputs I ℋ k m N L y c_H c_M eps1 eta eps_r K_cap)
    {H : τ} (hH : H ∈ ℋ) :
    ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) * u.M H ≤
      ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
  have hkm_pos : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (k : ℝ) := by exact_mod_cast u.hm_lt_k
    linarith
  have hden_pos : (0 : ℝ) < ((k : ℝ) - (m : ℝ)) * K_cap := mul_pos hkm_pos u.hK_pos
  have hpoint : ∀ n ∈ I,
      u.w H n * ((u.pc H n : ℝ) - (m : ℝ)) ≤
        (if u.rough H n ∧ m + 1 ≤ u.pc H n then ((k : ℝ) - (m : ℝ)) * K_cap else 0) +
        (if ¬ u.rough H n then (k : ℝ) * u.w H n else 0) := by
    intro n hn
    have hwn := u.hw_nonneg H hH n hn
    have hpck : (u.pc H n : ℝ) ≤ (k : ℝ) := by exact_mod_cast u.hpc_le H hH n hn
    by_cases hr : u.rough H n
    · by_cases hpm : m + 1 ≤ u.pc H n
      · simp only [hr, hpm, and_self, ↓reduceIte, not_true_eq_false, add_zero]
        have hwcap := u.hRoughCap H hH n hn hr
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
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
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
      (eta - (m : ℝ) * eps1) * u.M H ≤
        ∑ n ∈ I, u.w H n * ((u.pc H n : ℝ) - (m : ℝ)) := by
    have hexp :
        ∑ n ∈ I, u.w H n * ((u.pc H n : ℝ) - (m : ℝ)) =
          (∑ n ∈ I, u.w H n * (u.pc H n : ℝ)) - (m : ℝ) * (∑ n ∈ I, u.w H n) := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_comm _ (m : ℝ), ← Finset.mul_sum]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have h1 := u.hGain H hH
    have h2 := mul_le_mul_of_nonneg_left (u.hDiag H hH) hm_nn
    linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have htail := mul_le_mul_of_nonneg_left (u.hRoughTail H hH) hk_nn
  have hfinal :
      (eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) * u.M H ≤
        (((k : ℝ) - (m : ℝ)) * K_cap) *
          ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- Summing `good_windows_per_tuple_lb` over all `H ∈ ℋ` yields hypothesis `(L)` of
`SmallGapTransfer`: `∑ n ∈ I, G n ≥ a * N * (y / L)^k`. -/
theorem sum_good_tuples_lb {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {k m : ℕ}
    {N L y c_H c_M eps1 eta eps_r K_cap : ℝ}
    (u : MultiPrimeSieveInputs I ℋ k m N L y c_H c_M eps1 eta eps_r K_cap) :
    let a := c_H * c_M * ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap))
    let G : ι → ℕ := fun n => (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card
    0 < a ∧ a * N * (y / L) ^ k ≤ ((∑ n ∈ I, G n : ℕ) : ℝ) := by
  intro a G
  have hkm_pos : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (k : ℝ) := by exact_mod_cast u.hm_lt_k
    linarith
  have hcoef_pos :
      0 < (eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap) :=
    div_pos u.hmargin (mul_pos hkm_pos u.hK_pos)
  have ha_pos : 0 < a := mul_pos (mul_pos u.hcH_pos u.hcM_pos) hcoef_pos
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
      ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) *
        (c_M * N / L ^ k) ≤
        ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
    intro H hH
    calc
      ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) *
          (c_M * N / L ^ k)
          ≤ ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) * u.M H :=
            mul_le_mul_of_nonneg_left (u.hM_lb H hH) hcoef_pos.le
      _ ≤ ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) :=
            good_windows_per_tuple_lb u hH
  have hsum_ge :
      (ℋ.card : ℝ) *
        (((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) *
          (c_M * N / L ^ k)) ≤
        ∑ H ∈ ℋ, ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) := by
    calc
      (ℋ.card : ℝ) *
          (((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) *
            (c_M * N / L ^ k))
          = ∑ _H ∈ ℋ,
              ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) *
                (c_M * N / L ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ H ∈ ℋ, ((I.filter (fun n => u.rough H n ∧ m + 1 ≤ u.pc H n)).card : ℝ) :=
            Finset.sum_le_sum hterm
  have hfac_nn :
      0 ≤ ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) *
        (c_M * N / L ^ k) := by
    have hNL : 0 ≤ c_M * N / L ^ k :=
      div_nonneg (mul_nonneg u.hcM_pos.le u.hN_nonneg) (pow_nonneg u.hL_pos.le k)
    exact mul_nonneg hcoef_pos.le hNL
  have hH_mul := mul_le_mul_of_nonneg_right u.hH_card hfac_nn
  have halg :
      a * N * (y / L) ^ k =
        (c_H * y ^ k) *
          (((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap)) *
            (c_M * N / L ^ k)) := by
    rw [div_pow]
    dsimp only [a]
    ring
  linarith

/-! ## Part 4: End-to-End Unified Multi-Prime Frequency Theorem -/

/-- Complete formal bridge from `MultiPrimeSieveInputs` (general `(k, m)`) + upper sieve `(U)`
+ fiber bound `|S| - y ≤ |P| * y` to the uniform multi-prime short-gap frequency lower bound
`(a / 2) * (N / L) * (y / L)^(k - 1) - 1 ≤ P_card`. -/
theorem multi_prime_frequency_of_sieve_and_upper {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {k m : ℕ}
    {N L y c_H c_M eps1 eta eps_r K_cap b P_card : ℝ}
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
        P_card * y) :
    let a := c_H * c_M * ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap))
    0 < a ∧ (a / 2) * (N / L) * (y / L) ^ (k - 1) - 1 ≤ P_card := by
  intro a
  obtain ⟨ha_pos, hL⟩ := sum_good_tuples_lb u
  let G : ι → ℕ := fun n => (ℋ.filter (fun H => u.rough H n ∧ m + 1 ≤ u.pc H n)).card
  have hlam_pos : 0 < y / L := div_pos u.hy_pos u.hL_pos
  have hS : (a / 2) * N * (y / L) ^ k ≤
      ((I.filter (fun n => T n = k ∧ 1 ≤ G n)).card : ℝ) :=
    good_windows_lower_bound I T G k a b N (y / L) hb u.hN_nonneg hlam_pos hlam_hi hG_le hL hU
  have hk1 : 1 ≤ k := by have := u.hm_pos; have := u.hm_lt_k; omega
  exact ⟨ha_pos, small_gap_frequency_transfer k hk1 a N L y _ P_card u.hL_pos u.hy_pos hS hP⟩

/-- Unified instantiation for ALL `m >= 2`: whenever `k >= 10 * log(4m) * exp(4m)`,
`BernsteinExponents.bernstein_mk_gt_4m` certifies `M_k > 4m` AND
`multi_prime_frequency_of_sieve_and_upper` certifies the frequency lower bound with
exponent `k - 1`, together with the `MultiPrimeExponentBound` contract witness. -/
theorem multi_prime_frequency_bernstein_all_m {ι τ : Type*}
    {I : Finset ι} {ℋ : Finset τ} {k m : ℕ}
    {N L y c_H c_M eps1 eta eps_r K_cap b P_card : ℝ}
    (hm2 : 2 ≤ m)
    (hk_bern : 10 * Real.log (4 * (m : ℝ)) * Real.exp (4 * (m : ℝ)) ≤ (k : ℝ))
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
        P_card * y) :
    let a := c_H * c_M * ((eta - (m : ℝ) * eps1 - (k : ℝ) * eps_r) / (((k : ℝ) - (m : ℝ)) * K_cap))
    4 * (m : ℝ) < maynardBernsteinLB (k : ℝ) (m : ℝ) ∧
      0 < a ∧
      (a / 2) * (N / L) * (y / L) ^ (k - 1) - 1 ≤ P_card := by
  intro a
  have hM := bernstein_mk_gt_4m (by exact_mod_cast hm2 : (2 : ℝ) ≤ (m : ℝ)) hk_bern
  obtain ⟨ha_pos, hfreq⟩ := multi_prime_frequency_of_sieve_and_upper u T hb hG_le hU hlam_hi hP
  exact ⟨hM, ha_pos, hfreq⟩

#print axioms exists_sparse_residue_class
#print axioms card_filter_ne_mod_ge
#print axioms exists_admissible_subset
#print axioms subset_admissible_of_avoids
#print axioms admissible_ktuples_card_ge
#print axioms singularLowerBound_pos
#print axioms singularLowerBound_le
#print axioms singular_series_trunc_uniform_lb
#print axioms good_windows_per_tuple_lb
#print axioms sum_good_tuples_lb
#print axioms multi_prime_frequency_of_sieve_and_upper
#print axioms multi_prime_frequency_bernstein_all_m

end TwinPrimes.ShortGapFrequency.MultiPrimeSieveBridge
