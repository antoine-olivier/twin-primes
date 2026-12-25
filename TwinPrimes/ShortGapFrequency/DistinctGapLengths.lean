import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Distinct Even Multi-Prime Gap Lengths (`m >= 1`)

Formal Lean 4 verification of the combinatorial core extending `Lengths.md` to
arbitrary fixed `m >= 1` (`k >= m + 1`, `k >= 2`):

1. `DistinctGapLengthsCert`: certified simultaneous lower bound on the number of
   distinct even `m`-step gap lengths `d <= h` (`|D| >= c_len * h`) and their
   occurrence multiplicity (`occ d >= c_occ * (X / L^2) * (h / L)^(k - 2)`).
2. `pattern_length_multiplicity`: for `k >= 2`, `h >= 1`, `d >= 1`, at most
   `(k.choose 2) * h^(k - 2)` (hence `(k.choose 2) * (h + 1)^(k - 2)`) anchored
   `k`-element subsets `H ⊆ range (h + 1)` (`0 ∈ H`, `H.card = k`) contain a pair
   `a, b ∈ H` with `b - a = d`.
3. `distinct_lengths_pigeonhole`: exact `ℕ` and `ℝ` pigeonhole bounds showing
   `(total - Lset.card * thresh) ≤ D.card * cap_d`, plus specialization to
   `DistinctGapLengthsCert` with `(C_pat / (2 * k.choose 2)) * h ≤ D.card` and
   `(C_pat / 2) * h^(k - 2) * q0 ≤ occ d`.

@domain ShortGapFrequency
@role distinct-gap-lengths-combinatorics
@status proved
@requires none
@provides DistinctGapLengthsCert, anchoredPatternsWithDiff, pattern_length_multiplicity, pattern_length_multiplicity_succ, distinct_lengths_pigeonhole, distinct_lengths_pigeonhole_real, distinctGapLengthsCert_of_pigeonhole, distinctGapLengthsCert_of_pattern_counts
@combines-with MultiPrimeSieveBridge, SmallGapTransfer, UniformWHBridgeGen
-/

namespace TwinPrimes.ShortGapFrequency.DistinctGapLengths

open Finset
open scoped Classical

set_option autoImplicit false

/-- Certified simultaneous lower bound for distinct even `m`-prime gap lengths `d ≤ h`. -/
structure DistinctGapLengthsCert where
  m : ℕ
  k : ℕ
  h_min : ℕ
  h : ℕ
  c_len : ℝ
  c_occ : ℝ
  X : ℝ
  L : ℝ
  D : Finset ℕ
  occ : ℕ → ℕ
  hm_pos : 1 ≤ m
  hk_ge : m + 1 ≤ k
  hk2 : 2 ≤ k
  hh_min_pos : 1 ≤ h_min
  hh_ge : h_min ≤ h
  hc_len_pos : 0 < c_len
  hc_occ_pos : 0 < c_occ
  hX_nonneg : 0 ≤ X
  hL_pos : 0 < L
  hD_range : ∀ d ∈ D, 1 ≤ d ∧ d ≤ h
  hD_even : ∀ d ∈ D, Even d
  hD_card : c_len * (h : ℝ) ≤ (D.card : ℝ)
  hD_occ : ∀ d ∈ D, c_occ * (X / L ^ 2) * ((h : ℝ) / L) ^ (k - 2) ≤ (occ d : ℝ)

/-- Anchored `k`-element subsets `H ⊆ range (h + 1)` (`0 ∈ H`, `H.card = k`)
containing a pair `a, b ∈ H` with `b - a = d`. -/
def anchoredPatternsWithDiff (k h d : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (h + 1)).powersetCard k).filter fun H =>
    0 ∈ H ∧ ∃ a ∈ H, ∃ b ∈ H, b - a = d

private theorem choose_le_pow_nat (m r : ℕ) : m.choose r ≤ m ^ r := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ, pow_succ]
      have h1 := ih (r + 1)
      have h2 := ih r
      have hpow : m ^ r * m ≤ (m + 1) ^ r * m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_left (Nat.le_succ m) r)
      have hpow2 : m ^ r ≤ (m + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ m) r
      nlinarith [show m ^ (r + 1) = m ^ r * m from pow_succ m r,
                 show (m + 1) ^ r * (m + 1) = (m + 1) ^ r * m + (m + 1) ^ r from by ring]

private theorem sub_one_le_choose_two {k : ℕ} (hk : 2 ≤ k) : k - 1 ≤ k.choose 2 := by
  rw [Nat.choose_two_right]
  have h2 : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right (k - 1) hk
  omega

/-- For any `k ≥ 2`, `h ≥ 1`, and `d ≥ 1`, the number of anchored `k`-element subsets
`H ⊆ range (h + 1)` (`0 ∈ H`, `H.card = k`) containing `a, b ∈ H` with `b - a = d`
is at most `(k.choose 2) * h ^ (k - 2)`. -/
theorem pattern_length_multiplicity (k h d : ℕ) (hk : 2 ≤ k) (_hh : 1 ≤ h) (hd : 1 ≤ d) :
    (anchoredPatternsWithDiff k h d).card ≤ k.choose 2 * h ^ (k - 2) := by
  let P0 : Finset (Finset ℕ) := (Finset.Icc 1 h).powersetCard (k - 2)
  let C1 : Finset (Finset ℕ) := P0.image (fun S => insert 0 (insert d S))
  let C2 : Finset (Finset ℕ) :=
    P0.biUnion (fun S => S.image (fun a => insert 0 (insert (a + d) S)))
  have hsub : anchoredPatternsWithDiff k h d ⊆ C1 ∪ C2 := by
    intro H hH
    rcases Finset.mem_filter.mp hH with ⟨hHpow, h0, a, ha, b, hb, hba⟩
    rcases Finset.mem_powersetCard.mp hHpow with ⟨hHrange, hHcard⟩
    have hlt : a < b := by omega
    have hbeq : b = a + d := by omega
    subst hbeq
    have had_pos : 0 < a + d := by omega
    have had_ne0 : a + d ≠ 0 := had_pos.ne'
    by_cases ha0 : a = 0
    · subst ha0
      simp only [zero_add] at hb had_ne0
      let S := (H.erase 0).erase d
      have hS_sub : S ⊆ Finset.Icc 1 h := by
        intro x hx
        have hx1 : x ∈ H.erase 0 := (Finset.mem_erase.mp hx).2
        have hxne0 : x ≠ 0 := (Finset.mem_erase.mp hx1).1
        have hxH : x ∈ H := (Finset.mem_erase.mp hx1).2
        have hxlt : x < h + 1 := Finset.mem_range.mp (hHrange hxH)
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hxne0, by omega⟩
      have hd_mem : d ∈ H.erase 0 := Finset.mem_erase.mpr ⟨had_ne0, hb⟩
      have hS_card : S.card = k - 2 := by
        have h1 : (H.erase 0).card = k - 1 := by
          rw [Finset.card_erase_of_mem h0, hHcard]
        rw [Finset.card_erase_of_mem hd_mem, h1]
        omega
      have hS_P0 : S ∈ P0 := Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩
      have hHeq : insert 0 (insert d S) = H := by
        dsimp only [S]
        rw [Finset.insert_erase hd_mem, Finset.insert_erase h0]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨S, hS_P0, hHeq⟩)
    · let S := (H.erase 0).erase (a + d)
      have hS_sub : S ⊆ Finset.Icc 1 h := by
        intro x hx
        have hx1 : x ∈ H.erase 0 := (Finset.mem_erase.mp hx).2
        have hxne0 : x ≠ 0 := (Finset.mem_erase.mp hx1).1
        have hxH : x ∈ H := (Finset.mem_erase.mp hx1).2
        have hxlt : x < h + 1 := Finset.mem_range.mp (hHrange hxH)
        exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hxne0, by omega⟩
      have had_mem : a + d ∈ H.erase 0 := Finset.mem_erase.mpr ⟨had_ne0, hb⟩
      have hS_card : S.card = k - 2 := by
        have h1 : (H.erase 0).card = k - 1 := by
          rw [Finset.card_erase_of_mem h0, hHcard]
        rw [Finset.card_erase_of_mem had_mem, h1]
        omega
      have hS_P0 : S ∈ P0 := Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩
      have ha_ne_ad : a ≠ a + d := by omega
      have ha_mem_S : a ∈ S :=
        Finset.mem_erase.mpr ⟨ha_ne_ad, Finset.mem_erase.mpr ⟨ha0, ha⟩⟩
      have hHeq : insert 0 (insert (a + d) S) = H := by
        dsimp only [S]
        rw [Finset.insert_erase had_mem, Finset.insert_erase h0]
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨S, hS_P0, Finset.mem_image.mpr ⟨a, ha_mem_S, hHeq⟩⟩)
  have hP0_card : P0.card = h.choose (k - 2) := by
    dsimp only [P0]
    rw [Finset.card_powersetCard, Nat.card_Icc]
    congr 1
  have hC1_le : C1.card ≤ h.choose (k - 2) := by
    calc C1.card ≤ P0.card := Finset.card_image_le
      _ = h.choose (k - 2) := hP0_card
  have hC2_le : C2.card ≤ (k - 2) * h.choose (k - 2) := by
    calc C2.card
        ≤ ∑ S ∈ P0, (S.image (fun a => insert 0 (insert (a + d) S))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ S ∈ P0, S.card :=
          Finset.sum_le_sum fun S _ => Finset.card_image_le
      _ = ∑ _S ∈ P0, (k - 2) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          exact (Finset.mem_powersetCard.mp hS).2
      _ = P0.card * (k - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (k - 2) * h.choose (k - 2) := by rw [hP0_card, mul_comm]
  have hcard_le : (anchoredPatternsWithDiff k h d).card ≤ (k - 1) * h.choose (k - 2) := by
    calc (anchoredPatternsWithDiff k h d).card
        ≤ (C1 ∪ C2).card := Finset.card_le_card hsub
      _ ≤ C1.card + C2.card := Finset.card_union_le _ _
      _ ≤ h.choose (k - 2) + (k - 2) * h.choose (k - 2) := Nat.add_le_add hC1_le hC2_le
      _ = (1 + (k - 2)) * h.choose (k - 2) := by ring
      _ = (k - 1) * h.choose (k - 2) := by congr 1; omega
  exact hcard_le.trans (Nat.mul_le_mul (sub_one_le_choose_two hk) (choose_le_pow_nat h (k - 2)))

/-- Corollary with `(h + 1) ^ (k - 2)` on the right-hand side. -/
theorem pattern_length_multiplicity_succ (k h d : ℕ) (hk : 2 ≤ k) (hh : 1 ≤ h) (hd : 1 ≤ d) :
    (anchoredPatternsWithDiff k h d).card ≤ k.choose 2 * (h + 1) ^ (k - 2) := by
  have hpow : h ^ (k - 2) ≤ (h + 1) ^ (k - 2) := Nat.pow_le_pow_left (Nat.le_succ h) (k - 2)
  exact (pattern_length_multiplicity k h d hk hh hd).trans (Nat.mul_le_mul_left _ hpow)

/-- Exact `ℕ` pigeonhole bound on heavy lengths `D = Lset.filter (fun d => thresh ≤ occ d)`. -/
theorem distinct_lengths_pigeonhole
    (Lset : Finset ℕ) (occ : ℕ → ℕ) (total cap_d thresh : ℕ)
    (htotal : total ≤ ∑ d ∈ Lset, occ d)
    (hcap : ∀ d ∈ Lset, occ d ≤ cap_d) :
    total - Lset.card * thresh ≤
      (Lset.filter (fun d => thresh ≤ occ d)).card * cap_d := by
  let D := Lset.filter (fun d => thresh ≤ occ d)
  let L_lo := Lset.filter (fun d => ¬ thresh ≤ occ d)
  have hsplit :
      (∑ d ∈ D, occ d) + (∑ d ∈ L_lo, occ d) = ∑ d ∈ Lset, occ d :=
    Finset.sum_filter_add_sum_filter_not Lset (fun d => thresh ≤ occ d) occ
  have hD_ub : ∑ d ∈ D, occ d ≤ D.card * cap_d := by
    calc ∑ d ∈ D, occ d
        ≤ ∑ _d ∈ D, cap_d := Finset.sum_le_sum fun d hd => hcap d (Finset.filter_subset _ _ hd)
      _ = D.card * cap_d := by rw [Finset.sum_const, smul_eq_mul]
  have hlo_ub : ∑ d ∈ L_lo, occ d ≤ Lset.card * thresh := by
    calc ∑ d ∈ L_lo, occ d
        ≤ ∑ _d ∈ L_lo, thresh := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hnot : ¬ thresh ≤ occ d := (Finset.mem_filter.mp hd).2
          omega
      _ = L_lo.card * thresh := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Lset.card * thresh :=
          Nat.mul_le_mul_right thresh (Finset.card_filter_le Lset _)
  dsimp only [D] at hD_ub hsplit
  omega

/-- Real-valued pigeonhole bound on heavy lengths `D = Lset.filter (fun d => thresh ≤ occ d)`. -/
theorem distinct_lengths_pigeonhole_real
    (Lset : Finset ℕ) (occ : ℕ → ℕ) (total cap_d thresh : ℝ)
    (hcap_nonneg : 0 ≤ cap_d) (hthr_nonneg : 0 ≤ thresh)
    (htotal : total ≤ ((∑ d ∈ Lset, occ d : ℕ) : ℝ))
    (hcap : ∀ d ∈ Lset, (occ d : ℝ) ≤ cap_d) :
    total - (Lset.card : ℝ) * thresh ≤
      ((Lset.filter (fun d => thresh ≤ (occ d : ℝ))).card : ℝ) * cap_d := by
  let D := Lset.filter (fun d => thresh ≤ (occ d : ℝ))
  let L_lo := Lset.filter (fun d => ¬ thresh ≤ (occ d : ℝ))
  have hsplit :
      (∑ d ∈ D, (occ d : ℝ)) + (∑ d ∈ L_lo, (occ d : ℝ)) = ∑ d ∈ Lset, (occ d : ℝ) :=
    Finset.sum_filter_add_sum_filter_not Lset (fun d => thresh ≤ (occ d : ℝ)) (fun d => (occ d : ℝ))
  have hD_ub : ∑ d ∈ D, (occ d : ℝ) ≤ (D.card : ℝ) * cap_d := by
    calc ∑ d ∈ D, (occ d : ℝ)
        ≤ ∑ _d ∈ D, cap_d :=
          Finset.sum_le_sum fun d hd => hcap d (Finset.filter_subset _ _ hd)
      _ = (D.card : ℝ) * cap_d := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlo_ub : ∑ d ∈ L_lo, (occ d : ℝ) ≤ (Lset.card : ℝ) * thresh := by
    calc ∑ d ∈ L_lo, (occ d : ℝ)
        ≤ ∑ _d ∈ L_lo, thresh := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hnot : ¬ thresh ≤ (occ d : ℝ) := (Finset.mem_filter.mp hd).2
          exact le_of_not_ge hnot
      _ = (L_lo.card : ℝ) * thresh := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Lset.card : ℝ) * thresh := by
          have hcard : (L_lo.card : ℝ) ≤ (Lset.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le Lset _
          exact mul_le_mul_of_nonneg_right hcard hthr_nonneg
  have hsum_cast : ((∑ d ∈ Lset, occ d : ℕ) : ℝ) = ∑ d ∈ Lset, (occ d : ℝ) := by
    push_cast; rfl
  have _ := hcap_nonneg
  linarith

/-- Specialization of `distinct_lengths_pigeonhole_real` to `DistinctGapLengthsCert`
with `c_len = C_pat / (2 * k.choose 2)` and `occ d ≥ (C_pat / 2) * h^(k - 2) * q0`. -/
theorem distinctGapLengthsCert_of_pigeonhole
    (m k h_min h : ℕ) (Lset : Finset ℕ) (occ : ℕ → ℕ)
    (C_pat q0 c_q X L : ℝ)
    (hm_pos : 1 ≤ m) (hk_ge : m + 1 ≤ k) (hk2 : 2 ≤ k)
    (hh_min : 1 ≤ h_min) (hh : h_min ≤ h)
    (hC_pos : 0 < C_pat) (hq0_pos : 0 < q0) (hcq_pos : 0 < c_q)
    (hX_nonneg : 0 ≤ X) (hL_pos : 0 < L)
    (hq0_lb : c_q * (X / L ^ k) ≤ q0)
    (hLset_range : ∀ d ∈ Lset, 1 ≤ d ∧ d ≤ h)
    (hLset_even : ∀ d ∈ Lset, Even d)
    (htotal : C_pat * (h : ℝ) ^ (k - 1) * q0 ≤ ((∑ d ∈ Lset, occ d : ℕ) : ℝ))
    (hcap : ∀ d ∈ Lset, (occ d : ℝ) ≤ ((k.choose 2 : ℕ) : ℝ) * (h : ℝ) ^ (k - 2) * q0) :
    let thresh := (C_pat / 2) * (h : ℝ) ^ (k - 2) * q0
    let D := Lset.filter (fun d => thresh ≤ (occ d : ℝ))
    ∃ cert : DistinctGapLengthsCert,
      cert.m = m ∧
      cert.k = k ∧
      cert.h = h ∧
      cert.D = D ∧
      (C_pat / (2 * ((k.choose 2 : ℕ) : ℝ))) * (h : ℝ) ≤ (D.card : ℝ) ∧
      (∀ d ∈ D, (C_pat / 2) * (h : ℝ) ^ (k - 2) * q0 ≤ (occ d : ℝ)) := by
  intro thresh D
  have hh_pos : 0 < (h : ℝ) := by
    have : 1 ≤ h := hh_min.trans hh
    exact_mod_cast this
  have hLset_sub : Lset ⊆ Finset.Icc 1 h := fun d hd => Finset.mem_Icc.mpr (hLset_range d hd)
  have hLset_card : (Lset.card : ℝ) ≤ (h : ℝ) := by
    have hnat : Lset.card ≤ h := by
      calc Lset.card ≤ (Finset.Icc 1 h).card := Finset.card_le_card hLset_sub
        _ = h := by rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hch_pos : (0 : ℝ) < ((k.choose 2 : ℕ) : ℝ) := by
    have : 0 < k.choose 2 := Nat.choose_pos hk2
    exact_mod_cast this
  let cap_d : ℝ := ((k.choose 2 : ℕ) : ℝ) * (h : ℝ) ^ (k - 2) * q0
  have hcap_pos : 0 < cap_d := by positivity
  have hthr_nn : 0 ≤ thresh := by positivity
  have hpig := distinct_lengths_pigeonhole_real Lset occ
    (C_pat * (h : ℝ) ^ (k - 1) * q0) cap_d thresh hcap_pos.le hthr_nn htotal hcap
  have hpow_hk : (h : ℝ) ^ (k - 1) = (h : ℝ) * (h : ℝ) ^ (k - 2) := by
    have hk_eq : k - 1 = (k - 2) + 1 := by omega
    rw [hk_eq, pow_succ']
  have hLset_mul : (Lset.card : ℝ) * thresh ≤ (C_pat / 2) * (h : ℝ) ^ (k - 1) * q0 := by
    calc (Lset.card : ℝ) * thresh
        ≤ (h : ℝ) * thresh := mul_le_mul_of_nonneg_right hLset_card hthr_nn
      _ = (C_pat / 2) * ((h : ℝ) * (h : ℝ) ^ (k - 2)) * q0 := by dsimp only [thresh]; ring
      _ = (C_pat / 2) * (h : ℝ) ^ (k - 1) * q0 := by rw [hpow_hk]
  have hrem_lb : (C_pat / 2) * (h : ℝ) ^ (k - 1) * q0 ≤ (D.card : ℝ) * cap_d := by
    linarith
  have hD_card_lb : (C_pat / (2 * ((k.choose 2 : ℕ) : ℝ))) * (h : ℝ) ≤ (D.card : ℝ) := by
    have hfactor : 0 < ((k.choose 2 : ℕ) : ℝ) * (h : ℝ) ^ (k - 2) * q0 := hcap_pos
    dsimp only [cap_d] at hrem_lb
    rw [← div_le_iff₀ hfactor] at hrem_lb
    have heq : ((C_pat / 2) * (h : ℝ) ^ (k - 1) * q0) /
        (((k.choose 2 : ℕ) : ℝ) * (h : ℝ) ^ (k - 2) * q0) =
        (C_pat / (2 * ((k.choose 2 : ℕ) : ℝ))) * (h : ℝ) := by
      rw [hpow_hk]
      have hh0 : (h : ℝ) ^ (k - 2) ≠ 0 := pow_ne_zero _ hh_pos.ne'
      have hq0_ne : q0 ≠ 0 := hq0_pos.ne'
      have hch_ne : ((k.choose 2 : ℕ) : ℝ) ≠ 0 := hch_pos.ne'
      field_simp
    linarith
  have hD_occ_q0 : ∀ d ∈ D, thresh ≤ (occ d : ℝ) := fun d hd => (Finset.mem_filter.mp hd).2
  have hD_occ_X : ∀ d ∈ D,
      ((C_pat / 2) * c_q) * (X / L ^ 2) * ((h : ℝ) / L) ^ (k - 2) ≤ (occ d : ℝ) := by
    intro d hd
    have h1 := hD_occ_q0 d hd
    have hpref_nn : 0 ≤ (C_pat / 2) * (h : ℝ) ^ (k - 2) := by positivity
    have h2 : (C_pat / 2) * (h : ℝ) ^ (k - 2) * (c_q * (X / L ^ k)) ≤ thresh :=
      mul_le_mul_of_nonneg_left hq0_lb hpref_nn
    have hLk : L ^ k = L ^ 2 * L ^ (k - 2) := by
      have hk_eq : k = 2 + (k - 2) := by omega
      conv_lhs => rw [hk_eq, pow_add]
    have halg : (C_pat / 2) * (h : ℝ) ^ (k - 2) * (c_q * (X / L ^ k)) =
        ((C_pat / 2) * c_q) * (X / L ^ 2) * ((h : ℝ) / L) ^ (k - 2) := by
      rw [hLk, div_pow]
      have hL0 : L ≠ 0 := hL_pos.ne'
      have hL2 : L ^ (k - 2) ≠ 0 := pow_ne_zero _ hL0
      field_simp
    linarith
  refine ⟨{
    m := m
    k := k
    h_min := h_min
    h := h
    c_len := C_pat / (2 * ((k.choose 2 : ℕ) : ℝ))
    c_occ := (C_pat / 2) * c_q
    X := X
    L := L
    D := D
    occ := occ
    hm_pos := hm_pos
    hk_ge := hk_ge
    hk2 := hk2
    hh_min_pos := hh_min
    hh_ge := hh
    hc_len_pos := by positivity
    hc_occ_pos := by positivity
    hX_nonneg := hX_nonneg
    hL_pos := hL_pos
    hD_range := fun d hd => hLset_range d (Finset.filter_subset _ _ hd)
    hD_even := fun d hd => hLset_even d (Finset.filter_subset _ _ hd)
    hD_card := hD_card_lb
    hD_occ := hD_occ_X
  }, rfl, rfl, rfl, rfl, hD_card_lb, hD_occ_q0⟩

/-- End-to-end derivation from a family of anchored patterns `ℋ₀ ⊆ (range (h + 1)).powersetCard k`
with `q₀` retained translations per pattern (`c_q * (X / L^k) ≤ q₀`) and an assignment
`diffOf : (Finset ℕ × ℕ) → ℕ` mapping each `(H, i)` to a difference `b - a` inside `H`:
`pattern_length_multiplicity` supplies the upper cap `(k.choose 2) * h^(k-2) * q₀`, and
`distinctGapLengthsCert_of_pigeonhole` yields `DistinctGapLengthsCert`. -/
theorem distinctGapLengthsCert_of_pattern_counts
    (m k h_min h q0 : ℕ)
    (ℋ₀ : Finset (Finset ℕ)) (Lset : Finset ℕ)
    (diffOf : Finset ℕ × ℕ → ℕ)
    (C_pat c_q X L : ℝ)
    (hm_pos : 1 ≤ m) (hk_ge : m + 1 ≤ k) (hk2 : 2 ≤ k)
    (hh_min : 1 ≤ h_min) (hh : h_min ≤ h)
    (hq0_pos : 0 < q0) (hC_pos : 0 < C_pat) (hcq_pos : 0 < c_q)
    (hX_nonneg : 0 ≤ X) (hL_pos : 0 < L)
    (hq0_lb : c_q * (X / L ^ k) ≤ (q0 : ℝ))
    (hH_sub : ∀ H ∈ ℋ₀, H ⊆ Finset.range (h + 1) ∧ H.card = k ∧ 0 ∈ H)
    (hH_card : C_pat * (h : ℝ) ^ (k - 1) ≤ (ℋ₀.card : ℝ))
    (hLset_range : ∀ d ∈ Lset, 1 ≤ d ∧ d ≤ h)
    (hLset_even : ∀ d ∈ Lset, Even d)
    (hdiff_mem : ∀ H ∈ ℋ₀, ∀ i ∈ Finset.range q0, diffOf (H, i) ∈ Lset)
    (hdiff_in_H : ∀ H ∈ ℋ₀, ∀ i ∈ Finset.range q0,
      ∃ a ∈ H, ∃ b ∈ H, b - a = diffOf (H, i)) :
    let pairs := ℋ₀ ×ˢ Finset.range q0
    let occ : ℕ → ℕ := fun d => (pairs.filter (fun p => diffOf p = d)).card
    let thresh := (C_pat / 2) * (h : ℝ) ^ (k - 2) * (q0 : ℝ)
    let D := Lset.filter (fun d => thresh ≤ (occ d : ℝ))
    ∃ cert : DistinctGapLengthsCert,
      cert.m = m ∧
      cert.k = k ∧
      cert.h = h ∧
      cert.D = D ∧
      (C_pat / (2 * ((k.choose 2 : ℕ) : ℝ))) * (h : ℝ) ≤ (D.card : ℝ) ∧
      (∀ d ∈ D, (C_pat / 2) * (h : ℝ) ^ (k - 2) * (q0 : ℝ) ≤ (occ d : ℝ)) := by
  intro pairs occ thresh D
  have hsum_eq : ∑ d ∈ Lset, occ d = pairs.card := by
    have hmap : ∀ p ∈ pairs, diffOf p ∈ Lset := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hH, hi⟩
      exact hdiff_mem p.1 hH p.2 hi
    exact (Finset.card_eq_sum_card_fiberwise hmap).symm
  have htotal : C_pat * (h : ℝ) ^ (k - 1) * (q0 : ℝ) ≤ ((∑ d ∈ Lset, occ d : ℕ) : ℝ) := by
    rw [hsum_eq, Finset.card_product, Finset.card_range, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hH_card (Nat.cast_nonneg q0)
  have hcap : ∀ d ∈ Lset,
      (occ d : ℝ) ≤ ((k.choose 2 : ℕ) : ℝ) * (h : ℝ) ^ (k - 2) * (q0 : ℝ) := by
    intro d hd
    have hd_pos : 1 ≤ d := (hLset_range d hd).1
    have hsub_fiber :
        pairs.filter (fun p => diffOf p = d) ⊆
          anchoredPatternsWithDiff k h d ×ˢ Finset.range q0 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hp_eq⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hH, hi⟩
      have hHs := hH_sub p.1 hH
      have hdiff := hdiff_in_H p.1 hH p.2 hi
      rw [hp_eq] at hdiff
      refine Finset.mem_product.mpr ⟨?_, hi⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hHs.1, hHs.2.1⟩, ⟨hHs.2.2, hdiff⟩⟩
    have hcard_nat : occ d ≤ k.choose 2 * h ^ (k - 2) * q0 := by
      calc occ d
          ≤ (anchoredPatternsWithDiff k h d ×ˢ Finset.range q0).card :=
            Finset.card_le_card hsub_fiber
        _ = (anchoredPatternsWithDiff k h d).card * q0 := by
            rw [Finset.card_product, Finset.card_range]
        _ ≤ (k.choose 2 * h ^ (k - 2)) * q0 :=
            Nat.mul_le_mul_right q0
              (pattern_length_multiplicity k h d hk2 (hh_min.trans hh) hd_pos)
    exact_mod_cast hcard_nat
  exact distinctGapLengthsCert_of_pigeonhole m k h_min h Lset occ C_pat (q0 : ℝ) c_q X L
    hm_pos hk_ge hk2 hh_min hh hC_pos (by exact_mod_cast hq0_pos) hcq_pos
    hX_nonneg hL_pos hq0_lb hLset_range hLset_even htotal hcap

#print axioms pattern_length_multiplicity
#print axioms pattern_length_multiplicity_succ
#print axioms distinct_lengths_pigeonhole
#print axioms distinct_lengths_pigeonhole_real
#print axioms distinctGapLengthsCert_of_pigeonhole
#print axioms distinctGapLengthsCert_of_pattern_counts

end TwinPrimes.ShortGapFrequency.DistinctGapLengths
