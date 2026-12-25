import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Combinatorial Transfer Lemma (L) + (U) -> Exponent k - 1

Formal Lean 4 proof of the combinatorial transfer from `research/gap-tuples.md`
(valid for every `k >= 2` and every `m >= 1`):
1. `choose_le_mul_choose_succ`: for `k + 1 <= t`, `Nat.choose t k <= (k + 1) * Nat.choose t (k + 1)`.
2. `good_windows_lower_bound`: under `(L)` and `(U)` with `lambda <= a / (2 * (k + 1) * b)`,
   the number of windows `n` with `T n = k` and `G n >= 1` is at least `(a / 2) * N * lambda ^ k`.
3. `card_le_mul_of_fiber_le`: fiber-counting bound `|S| <= y * |P|`.
4. `small_gap_frequency_transfer`: final frequency lower bound in `(N / log N) * (y / log N)^(k-1)`.

@domain ShortGapFrequency
@role combinatorial-exponent-transfer
@status proved
@requires none
@provides choose_le_mul_choose_succ, sum_G_le_exact_plus_overfull, good_windows_lower_bound, card_le_mul_of_fiber_le, small_gap_frequency_transfer
@combines-with WHCert48Bridge, MultiPrimeExponents, ShortGapContract, ShortGapTarget
-/

namespace TwinPrimes.ShortGapFrequency.SmallGapTransfer

open Finset

/-- For `k + 1 <= t`, `t.choose k <= (k + 1) * t.choose (k + 1)`. -/
theorem choose_le_mul_choose_succ (t k : ℕ) (h : k + 1 ≤ t) :
    t.choose k ≤ (k + 1) * t.choose (k + 1) := by
  have hmul : (k + 1) * t.choose (k + 1) = (t - k) * t.choose k := by
    have := Nat.choose_succ_right_eq t k
    linarith
  rw [hmul]
  have htk : 1 ≤ t - k := by omega
  calc t.choose k = 1 * t.choose k := (one_mul _).symm
    _ ≤ (t - k) * t.choose k := Nat.mul_le_mul_right _ htk

/-- Decomposition of `sum G(n)` into exact-`k` windows (`T n = k` and `1 <= G n`)
and overfull windows (`k + 1 <= T n`). -/
theorem sum_G_le_exact_plus_overfull {ι : Type*} (I : Finset ι) (T G : ι → ℕ) (k : ℕ)
    (hG : ∀ n ∈ I, G n ≤ (T n).choose k) :
    ∑ n ∈ I, G n ≤
      (I.filter (fun n => T n = k ∧ 1 ≤ G n)).card +
      (k + 1) * ∑ n ∈ I, (T n).choose (k + 1) := by
  have hpoint : ∀ n ∈ I, G n ≤
      (if T n = k ∧ 1 ≤ G n then 1 else 0) + (k + 1) * (T n).choose (k + 1) := by
    intro n hn
    have hgn := hG n hn
    by_cases hlt : T n < k
    · have h0 : (T n).choose k = 0 := Nat.choose_eq_zero_of_lt hlt
      omega
    · by_cases heq : T n = k
      · have h1 : (T n).choose k = 1 := by rw [heq, Nat.choose_self]
        by_cases hg1 : 1 ≤ G n
        · simp [heq, hg1]; omega
        · simp [heq, hg1]; omega
      · have hgt : k + 1 ≤ T n := by omega
        have hch := choose_le_mul_choose_succ (T n) k hgt
        split_ifs <;> omega
  calc ∑ n ∈ I, G n
      ≤ ∑ n ∈ I, ((if T n = k ∧ 1 ≤ G n then 1 else 0) + (k + 1) * (T n).choose (k + 1)) :=
        Finset.sum_le_sum hpoint
    _ = (∑ n ∈ I, if T n = k ∧ 1 ≤ G n then 1 else 0) +
        ∑ n ∈ I, (k + 1) * (T n).choose (k + 1) := Finset.sum_add_distrib
    _ = (I.filter (fun n => T n = k ∧ 1 ≤ G n)).card +
        (k + 1) * ∑ n ∈ I, (T n).choose (k + 1) := by
        rw [Finset.sum_boole, Nat.cast_id, ← Finset.mul_sum]

/-- Real-valued lower bound on exact-`k` good windows under `(L)` and `(U)`. -/
theorem good_windows_lower_bound {ι : Type*} (I : Finset ι) (T G : ι → ℕ) (k : ℕ)
    (a b N lam : ℝ)
    (hb : 0 < b) (hN : 0 ≤ N) (hlam_pos : 0 < lam)
    (hlam_hi : lam ≤ a / (2 * ((k : ℝ) + 1) * b))
    (hG : ∀ n ∈ I, G n ≤ (T n).choose k)
    (hL : a * N * lam ^ k ≤ (∑ n ∈ I, G n : ℕ))
    (hU : ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) ≤ b * N * lam ^ (k + 1)) :
    (a / 2) * N * lam ^ k ≤ ((I.filter (fun n => T n = k ∧ 1 ≤ G n)).card : ℝ) := by
  have hnat := sum_G_le_exact_plus_overfull I T G k hG
  have hreal : ((∑ n ∈ I, G n : ℕ) : ℝ) ≤
      ((I.filter (fun n => T n = k ∧ 1 ≤ G n)).card : ℝ) +
      ((k : ℝ) + 1) * ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hU_mul : ((k : ℝ) + 1) * ((∑ n ∈ I, (T n).choose (k + 1) : ℕ) : ℝ) ≤
      ((k : ℝ) + 1) * (b * N * lam ^ (k + 1)) := by
    exact mul_le_mul_of_nonneg_left hU (le_of_lt hk1_pos)
  have hpow : lam ^ (k + 1) = lam ^ k * lam := pow_succ lam k
  have hstep : ((k : ℝ) + 1) * (b * N * lam ^ (k + 1)) ≤ (a / 2) * N * lam ^ k := by
    rw [hpow]
    have hlam_mul : 2 * ((k : ℝ) + 1) * b * lam ≤ a := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at hlam_hi
    have hfac : 0 ≤ N * lam ^ k := by positivity
    nlinarith
  linarith

/-- Fiber counting: if `f : S -> P` has fibers of size at most `y`, then `|S| <= y * |P|`. -/
theorem card_le_mul_of_fiber_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (P : Finset β) (f : α → β) (y : ℕ)
    (hmap : ∀ s ∈ S, f s ∈ P)
    (hfiber : ∀ p ∈ P, (S.filter (fun s => f s = p)).card ≤ y) :
    S.card ≤ P.card * y := by
  calc S.card
      = ∑ p ∈ P, (S.filter (fun s => f s = p)).card :=
        Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _p ∈ P, y := Finset.sum_le_sum hfiber
    _ = P.card * y := by rw [Finset.sum_const, smul_eq_mul]

/-- Final frequency transfer: from `|S| >= (a/2) * N * (y/L)^k` and `|S| - y <= |P| * y`,
deduce `|P| >= (a/2) * (N / L) * (y / L)^(k - 1) - 1`. -/
theorem small_gap_frequency_transfer (k : ℕ) (hk : 1 ≤ k)
    (a N L y S_card P_card : ℝ)
    (hL : 0 < L) (hy : 0 < y)
    (hS : (a / 2) * N * (y / L) ^ k ≤ S_card)
    (hP : S_card - y ≤ P_card * y) :
    (a / 2) * (N / L) * (y / L) ^ (k - 1) - 1 ≤ P_card := by
  have hpow : (y / L) ^ k = (y / L) ^ (k - 1) * (y / L) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    exact pow_succ (y / L) (k - 1)
  have h1 : (a / 2) * N * ((y / L) ^ (k - 1) * (y / L)) - y ≤ P_card * y := by
    rw [← hpow]; linarith
  have h2 : ((a / 2) * (N / L) * (y / L) ^ (k - 1) - 1) * y ≤ P_card * y := by
    have heq : ((a / 2) * (N / L) * (y / L) ^ (k - 1) - 1) * y =
        (a / 2) * N * ((y / L) ^ (k - 1) * (y / L)) - y := by
      field_simp
    linarith
  exact le_of_mul_le_mul_right h2 hy

#print axioms choose_le_mul_choose_succ
#print axioms sum_G_le_exact_plus_overfull
#print axioms good_windows_lower_bound
#print axioms card_le_mul_of_fiber_le
#print axioms small_gap_frequency_transfer

end TwinPrimes.ShortGapFrequency.SmallGapTransfer
