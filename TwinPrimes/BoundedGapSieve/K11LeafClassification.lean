import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# K=11 Leaf No-Cut Classification and Line-3 Threshold Certificate

Formalizes the structural classification of normalized leaf weights `w : ι → ℝ`
(`w i ≥ 0`, `w i < 1/2 + a`, `∑ i, w i = 1`) satisfying the no-cut condition
`NoCut w a` (no subset sum lies in `[1/2 - a, 1/2 + a]`):

1. **Core structural bounds**: `a < 1/2`, `w i < 1/2 - a` (`leaf_lt_low`),
   small-leaf absorption (`add_small_lt_low`), and `3 ≤ (largeLeaves w a).card`.
2. **Regime `1/10 ≤ a`** (`no_cut_gt_one_tenth`): `(largeLeaves w a).card = 3 ∧ IsTypeIII w a`.
3. **Regime `1/14 < a < 1/10`** (`no_cut_between_one_fourteenth_one_tenth`):
   every no-cut configuration falls into `IsTypeIII w a ∨ IsTriangle4 w a ∨ IsAllLow5 w a`.
4. **Rational line-3 threshold certificate** (`line3_thresholds_cert`): exact check over `ℚ`
   for `a = 935 / 10000 + 1 / 10 ^ 7`.

Scope: pure finite-sum combinatorics and exact rational certificates; analytic sieve
weights and remainder terms are external.

@domain BoundedGapSieve
@role leaf-no-cut-classification
@status proved
@requires none
@provides largeLeaves, smallLeaves, smallMass, NoCut, IsTypeIII, IsTriangle4, IsAllLow5, a_lt_half_of_noCut, leaf_lt_low, add_small_lt_low, large_card_ge_three, no_cut_gt_one_tenth, no_cut_between_one_fourteenth_one_tenth, line3_thresholds_cert
@combines-with K11ClippingMargin, K11DoubleInversion, K11ProjectionCauchy, BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.K11LeafClassification

open scoped BigOperators Classical

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Leaves with weight strictly above `2 * a`. -/
noncomputable def largeLeaves (w : ι → ℝ) (a : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => 2 * a < w i)

/-- Leaves with weight at most `2 * a`. -/
noncomputable def smallLeaves (w : ι → ℝ) (a : ℝ) : Finset ι :=
  Finset.univ.filter (fun i => w i ≤ 2 * a)

/-- Total mass `T` of small leaves (`w i ≤ 2 * a`). -/
noncomputable def smallMass (w : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i ∈ smallLeaves w a, w i

/-- No subset of leaves has total weight inside `[1 / 2 - a, 1 / 2 + a]`. -/
def NoCut (w : ι → ℝ) (a : ℝ) : Prop :=
  ∀ S : Finset ι, ¬ (1 / 2 - a ≤ ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i ≤ 1 / 2 + a)

/-- Type III configuration: 3 distinct leaves in `(2 * a, 1 / 2 - a)` whose pairwise sums
all exceed `1 / 2 + a`. -/
def IsTypeIII (w : ι → ℝ) (a : ℝ) : Prop :=
  ∃ x₁ x₂ x₃ : ι, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
    2 * a < w x₁ ∧ w x₁ < 1 / 2 - a ∧
    2 * a < w x₂ ∧ w x₂ < 1 / 2 - a ∧
    2 * a < w x₃ ∧ w x₃ < 1 / 2 - a ∧
    1 / 2 + a < w x₁ + w x₂ ∧
    1 / 2 + a < w x₂ + w x₃ ∧
    1 / 2 + a < w x₃ + w x₁

/-- Triangle-4 configuration: 4 distinct large leaves `x₁, x₂, x₃, x₄` forming `largeLeaves w a`,
with low base pairs `(x₁, x₂)`, `(x₂, x₃)`, `(x₃, x₁)` (`< 1 / 2 - a`), high apex pairs
`(x₁, x₄)`, `(x₂, x₄)`, `(x₃, x₄)` (`> 1 / 2 + a`), `smallMass w a < (1 / 2 - 5 * a) / 3`,
and quantitative leaf bounds in terms of `T = smallMass w a`. -/
def IsTriangle4 (w : ι → ℝ) (a : ℝ) : Prop :=
  (largeLeaves w a).card = 4 ∧
  smallMass w a < (1 / 2 - 5 * a) / 3 ∧
  ∃ x₁ x₂ x₃ x₄ : ι,
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ ∧
    largeLeaves w a = {x₁, x₂, x₃, x₄} ∧
    w x₁ + w x₂ < 1 / 2 - a ∧
    w x₂ + w x₃ < 1 / 2 - a ∧
    w x₃ + w x₁ < 1 / 2 - a ∧
    1 / 2 + a < w x₁ + w x₄ ∧
    1 / 2 + a < w x₂ + w x₄ ∧
    1 / 2 + a < w x₃ + w x₄ ∧
    (∀ x ∈ largeLeaves w a, 2 * a + smallMass w a < w x) ∧
    (∀ x ∈ ({x₁, x₂, x₃} : Finset ι), w x + 2 * smallMass w a < 1 / 2 - 3 * a) ∧
    1 / 4 + 3 * a / 2 + smallMass w a / 2 < w x₄ ∧
    4 * a < w x₄

/-- All-low-5 configuration: 5 large leaves, `smallMass w a < (1 / 2 - 5 * a) / 3`,
every pair of distinct large leaves sums to `< 1 / 2 - a`, and every large leaf satisfies
`2 * a + T < w x ∧ w x + 2 * T < 1 / 2 - 3 * a`. -/
def IsAllLow5 (w : ι → ℝ) (a : ℝ) : Prop :=
  (largeLeaves w a).card = 5 ∧
  smallMass w a < (1 / 2 - 5 * a) / 3 ∧
  (∀ x ∈ largeLeaves w a, ∀ y ∈ largeLeaves w a, x ≠ y → w x + w y < 1 / 2 - a) ∧
  (∀ x ∈ largeLeaves w a,
    2 * a + smallMass w a < w x ∧ w x + 2 * smallMass w a < 1 / 2 - 3 * a)

/-! ## 1. Basic structural lemmas -/

private lemma mem_largeLeaves {w : ι → ℝ} {a : ℝ} {i : ι} :
    i ∈ largeLeaves w a ↔ 2 * a < w i := by
  simp [largeLeaves]

private lemma mem_smallLeaves {w : ι → ℝ} {a : ℝ} {i : ι} :
    i ∈ smallLeaves w a ↔ w i ≤ 2 * a := by
  simp [smallLeaves]

private lemma disjoint_large_small (w : ι → ℝ) (a : ℝ) :
    Disjoint (largeLeaves w a) (smallLeaves w a) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_largeLeaves] at hi1
  rw [mem_smallLeaves] at hi2
  linarith

private lemma large_union_small (w : ι → ℝ) (a : ℝ) :
    largeLeaves w a ∪ smallLeaves w a = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_largeLeaves, mem_smallLeaves, Finset.mem_univ, iff_true]
  by_cases h : 2 * a < w i
  · exact Or.inl h
  · exact Or.inr (not_lt.mp h)

private lemma sum_large_add_smallMass (w : ι → ℝ) (a : ℝ) :
    (∑ i ∈ largeLeaves w a, w i) + smallMass w a = ∑ i : ι, w i := by
  unfold smallMass
  rw [← Finset.sum_union (disjoint_large_small w a), large_union_small]

private lemma sum_lt_low_of_le_high {w : ι → ℝ} {a : ℝ} (hnc : NoCut w a) {S : Finset ι}
    (hS : ∑ i ∈ S, w i ≤ 1 / 2 + a) : ∑ i ∈ S, w i < 1 / 2 - a := by
  by_contra h
  push Not at h
  exact hnc S ⟨h, hS⟩

/-- Under `NoCut w a`, the empty subset forces `a < 1 / 2`. -/
theorem a_lt_half_of_noCut {w : ι → ℝ} {a : ℝ} (hnc : NoCut w a) : a < 1 / 2 := by
  by_contra ha
  push Not at ha
  have h := hnc ∅
  simp only [Finset.sum_empty, not_and] at h
  have h1 : 1 / 2 - a ≤ (0 : ℝ) := by linarith
  have h2 : (0 : ℝ) ≤ 1 / 2 + a := by linarith
  exact (h h1) h2

/-- Any single leaf below `1 / 2 + a` must in fact lie below `1 / 2 - a` under `NoCut`. -/
theorem leaf_lt_low {w : ι → ℝ} {a : ℝ} (hw_lt : ∀ i, w i < 1 / 2 + a)
    (hnc : NoCut w a) (i : ι) : w i < 1 / 2 - a := by
  have h := sum_lt_low_of_le_high hnc (S := {i}) (by simpa using le_of_lt (hw_lt i))
  simpa using h

/-- Adding a small leaf (`w i ≤ 2 * a`) to a subset of sum `< 1 / 2 - a` keeps the sum
strictly below `1 / 2 - a`. -/
theorem add_small_lt_low {w : ι → ℝ} {a : ℝ} (hnc : NoCut w a)
    {S : Finset ι} {i : ι} (hiS : i ∉ S) (hi : w i ≤ 2 * a)
    (hS : ∑ j ∈ S, w j < 1 / 2 - a) :
    ∑ j ∈ insert i S, w j < 1 / 2 - a := by
  apply sum_lt_low_of_le_high hnc
  rw [Finset.sum_insert hiS]
  linarith

private lemma sum_union_small_lt_low {w : ι → ℝ} {a : ℝ} (hnc : NoCut w a)
    {S U : Finset ι} (hdisj : Disjoint S U) (hU : U ⊆ smallLeaves w a)
    (hS : ∑ j ∈ S, w j < 1 / 2 - a) :
    (∑ j ∈ S, w j) + ∑ j ∈ U, w j < 1 / 2 - a := by
  rw [← Finset.sum_union hdisj]
  induction U using Finset.induction_on with
  | empty => simpa using hS
  | @insert x U' hx ih =>
    have hx_small : w x ≤ 2 * a :=
      mem_smallLeaves.mp (hU (Finset.mem_insert_self x U'))
    have hdisj' : Disjoint S U' :=
      Finset.disjoint_left.mpr fun y hyS hyU' =>
        Finset.disjoint_left.mp hdisj hyS (Finset.mem_insert_of_mem hyU')
    have hU' : U' ⊆ smallLeaves w a :=
      fun y hy => hU (Finset.mem_insert_of_mem hy)
    have hxS : x ∉ S := fun hmem =>
      Finset.disjoint_left.mp hdisj hmem (Finset.mem_insert_self x U')
    have hxSU' : x ∉ S ∪ U' := by simp [hxS, hx]
    have h_eq : S ∪ insert x U' = insert x (S ∪ U') := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [h_eq]
    exact add_small_lt_low hnc hxSU' hx_small (ih hdisj' hU')

private lemma sum_add_smallMass_lt_low {w : ι → ℝ} {a : ℝ} (hnc : NoCut w a)
    {S : Finset ι} (hS_sub : S ⊆ largeLeaves w a) (hS : ∑ j ∈ S, w j < 1 / 2 - a) :
    (∑ j ∈ S, w j) + smallMass w a < 1 / 2 - a := by
  have hdisj : Disjoint S (smallLeaves w a) :=
    Finset.disjoint_left.mpr fun x hxS =>
      Finset.disjoint_left.mp (disjoint_large_small w a) (hS_sub hxS)
  exact sum_union_small_lt_low hnc hdisj Finset.Subset.rfl hS

/-- Any normalized no-cut configuration has at least 3 large leaves. -/
theorem large_card_ge_three {w : ι → ℝ} {a : ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_lt : ∀ i, w i < 1 / 2 + a)
    (hw_sum : ∑ i : ι, w i = 1) (hnc : NoCut w a) :
    3 ≤ (largeLeaves w a).card := by
  by_contra hcard
  have hlt3 : (largeLeaves w a).card < 3 := Nat.lt_of_not_ge hcard
  by_cases ha : 0 ≤ a
  · have h_tot := sum_large_add_smallMass w a
    rw [hw_sum] at h_tot
    have ha_half : a < 1 / 2 := a_lt_half_of_noCut hnc
    have hcard_cases :
        (largeLeaves w a).card = 0 ∨
        (largeLeaves w a).card = 1 ∨
        (largeLeaves w a).card = 2 := by omega
    rcases hcard_cases with hcard_val | hcard_val | hcard_val
    · have hsm_lt : smallMass w a < 1 / 2 - a := by
        have h := sum_add_smallMass_lt_low hnc (S := ∅) (Finset.empty_subset _) (by simp; linarith)
        simpa using h
      rw [Finset.card_eq_zero.mp hcard_val, Finset.sum_empty, zero_add] at h_tot
      linarith
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_val
      have hx_mem : x ∈ largeLeaves w a := by rw [hx_eq]; exact Finset.mem_singleton_self x
      have hx_lt : w x < 1 / 2 - a := leaf_lt_low hw_lt hnc x
      have h1 : w x + smallMass w a < 1 / 2 - a := by
        have h := sum_add_smallMass_lt_low hnc (S := {x})
          (Finset.singleton_subset_iff.mpr hx_mem) (by simpa using hx_lt)
        simpa using h
      rw [hx_eq, Finset.sum_singleton] at h_tot
      linarith
    · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp hcard_val
      have hy_mem : y ∈ largeLeaves w a := by rw [hxy_eq]; simp
      have hx_lt : w x < 1 / 2 - a := leaf_lt_low hw_lt hnc x
      have hy_lt : w y < 1 / 2 - a := leaf_lt_low hw_lt hnc y
      have hys : w y + smallMass w a < 1 / 2 - a := by
        have h := sum_add_smallMass_lt_low hnc (S := {y})
          (Finset.singleton_subset_iff.mpr hy_mem) (by simpa using hy_lt)
        simpa using h
      rw [hxy_eq, Finset.sum_pair hxy] at h_tot
      linarith
  · push Not at ha
    have hsm_empty : smallLeaves w a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [mem_smallLeaves] at hi
      have := hw_nonneg i
      linarith
    have h_univ : largeLeaves w a = Finset.univ := by
      rw [← large_union_small w a, hsm_empty, Finset.union_empty]
    have h_sum_large : ∑ i ∈ largeLeaves w a, w i = 1 := by
      rw [h_univ]; exact hw_sum
    have h_bound : ∑ i ∈ largeLeaves w a, w i ≤ ((largeLeaves w a).card : ℝ) * (1 / 2 + a) := by
      calc ∑ i ∈ largeLeaves w a, w i
          ≤ ∑ _i ∈ largeLeaves w a, (1 / 2 + a) :=
            Finset.sum_le_sum fun i _ => le_of_lt (hw_lt i)
        _ = ((largeLeaves w a).card : ℝ) * (1 / 2 + a) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hpos_half : 0 ≤ 1 / 2 + a := by
      have hne : (largeLeaves w a).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.sum_empty] at h_sum_large
        norm_num at h_sum_large
      obtain ⟨i, _⟩ := hne
      have := hw_nonneg i
      have := hw_lt i
      linarith
    have hcard_le : ((largeLeaves w a).card : ℝ) ≤ 2 := by
      have : (largeLeaves w a).card ≤ 2 := Nat.le_of_lt_succ hlt3
      exact_mod_cast this
    nlinarith

/-! ## 2. Classification for `1 / 10 ≤ a` -/

/-- For `1 / 10 ≤ a`, every no-cut configuration has exactly 3 large leaves and is Type III. -/
theorem no_cut_gt_one_tenth {w : ι → ℝ} {a : ℝ} (ha : 1 / 10 ≤ a)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_lt : ∀ i, w i < 1 / 2 + a)
    (hw_sum : ∑ i : ι, w i = 1) (hnc : NoCut w a) :
    (largeLeaves w a).card = 3 ∧ IsTypeIII w a := by
  have hge3 : 3 ≤ (largeLeaves w a).card := large_card_ge_three hw_nonneg hw_lt hw_sum hnc
  have hpair_high : ∀ {x y : ι}, x ∈ largeLeaves w a → y ∈ largeLeaves w a → x ≠ y →
      1 / 2 + a < w x + w y := by
    intro x y hx hy hxy
    rw [mem_largeLeaves] at hx hy
    by_contra hle
    push Not at hle
    apply hnc {x, y}
    rw [Finset.sum_pair hxy]
    exact ⟨by linarith, hle⟩
  have hcard3 : (largeLeaves w a).card = 3 := by
    by_contra hne
    have hgt3 : 3 < (largeLeaves w a).card := by omega
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, h12, h13, h14, h23, h24, h34⟩ :=
      Finset.three_lt_card.mp hgt3
    have hp12 := hpair_high hx₁ hx₂ h12
    have hp34 := hpair_high hx₃ hx₄ h34
    have hsum_le : ∑ i ∈ ({x₁, x₂, x₃, x₄} : Finset ι), w i ≤ ∑ i : ι, w i :=
      Finset.sum_le_univ_sum_of_nonneg hw_nonneg
    have hx1_not : x₁ ∉ ({x₂, x₃, x₄} : Finset ι) := by simp [h12, h13, h14]
    have hx2_not : x₂ ∉ ({x₃, x₄} : Finset ι) := by simp [h23, h24]
    rw [Finset.sum_insert hx1_not, Finset.sum_insert hx2_not, Finset.sum_pair h34, hw_sum] at hsum_le
    linarith
  refine ⟨hcard3, ?_⟩
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp hcard3
  have hx₁ : x₁ ∈ largeLeaves w a := by rw [heq]; simp
  have hx₂ : x₂ ∈ largeLeaves w a := by rw [heq]; simp
  have hx₃ : x₃ ∈ largeLeaves w a := by rw [heq]; simp
  exact ⟨x₁, x₂, x₃, h12, h13, h23,
    mem_largeLeaves.mp hx₁, leaf_lt_low hw_lt hnc x₁,
    mem_largeLeaves.mp hx₂, leaf_lt_low hw_lt hnc x₂,
    mem_largeLeaves.mp hx₃, leaf_lt_low hw_lt hnc x₃,
    hpair_high hx₁ hx₂ h12, hpair_high hx₂ hx₃ h23, hpair_high hx₃ hx₁ h13.symm⟩

/-! ## 3. Classification for `1 / 14 < a < 1 / 10` -/

private lemma large_card_le_five_of_gt_one_fourteenth {w : ι → ℝ} {a : ℝ}
    (ha_lo : 1 / 14 < a) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1) (hnc : NoCut w a) :
    (largeLeaves w a).card ≤ 5 := by
  have hle6 : (largeLeaves w a).card ≤ 6 := by
    by_contra hgt6
    have hge7 : 7 ≤ (largeLeaves w a).card := by omega
    have hsum_le : ∑ i ∈ largeLeaves w a, w i ≤ 1 := by
      calc ∑ i ∈ largeLeaves w a, w i
          ≤ ∑ i : ι, w i := Finset.sum_le_univ_sum_of_nonneg hw_nonneg
        _ = 1 := hw_sum
    have hsum_ge : ((largeLeaves w a).card : ℝ) * (2 * a) ≤ ∑ i ∈ largeLeaves w a, w i := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum (largeLeaves w a) w (2 * a) fun i hi =>
        le_of_lt (mem_largeLeaves.mp hi)
    have h7 : (7 : ℝ) ≤ ((largeLeaves w a).card : ℝ) := by exact_mod_cast hge7
    have h2a : 0 ≤ 2 * a := by linarith
    have h14 : 14 * a ≤ ((largeLeaves w a).card : ℝ) * (2 * a) := by nlinarith
    linarith
  by_contra hgt5
  have h6 : (largeLeaves w a).card = 6 := by omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ :=
    Finset.exists_subset_card_eq (by omega : 3 ≤ (largeLeaves w a).card)
  let S₂ := largeLeaves w a \ S₁
  have hS₂_sub : S₂ ⊆ largeLeaves w a := fun _ hz => (Finset.mem_sdiff.mp hz).1
  have hS₂_card : S₂.card = 3 := by
    rw [Finset.card_sdiff_of_subset hS₁_sub, h6, hS₁_card]
  have h_gt_six_a : ∀ S : Finset ι, S ⊆ largeLeaves w a → S.card = 3 → 6 * a < ∑ z ∈ S, w z := by
    intro S hS_sub hS_card
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    calc 6 * a
        = ∑ _z ∈ S, (2 * a) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS_card]
          push_cast
          ring
      _ < ∑ z ∈ S, w z :=
          Finset.sum_lt_sum_of_nonempty hS_ne fun z hz => mem_largeLeaves.mp (hS_sub hz)
  have hS₁_gt : 6 * a < ∑ z ∈ S₁, w z := h_gt_six_a S₁ hS₁_sub hS₁_card
  have hS₂_gt : 6 * a < ∑ z ∈ S₂, w z := h_gt_six_a S₂ hS₂_sub hS₂_card
  have h_split : ∑ z ∈ largeLeaves w a, w z = (∑ z ∈ S₂, w z) + ∑ z ∈ S₁, w z := by
    have hunion : S₂ ∪ S₁ = largeLeaves w a := Finset.sdiff_union_of_subset hS₁_sub
    rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
  have hsum_le : ∑ z ∈ largeLeaves w a, w z ≤ 1 := by
    calc ∑ z ∈ largeLeaves w a, w z
        ≤ ∑ z : ι, w z := Finset.sum_le_univ_sum_of_nonneg hw_nonneg
      _ = 1 := hw_sum
  have h_low : ∀ {S U : Finset ι}, S ⊆ largeLeaves w a →
      ∑ z ∈ largeLeaves w a, w z = (∑ z ∈ U, w z) + ∑ z ∈ S, w z →
      6 * a < ∑ z ∈ U, w z → ∑ z ∈ S, w z < 1 / 2 - a := by
    intro S U _ hsp hU
    apply sum_lt_low_of_le_high hnc
    by_contra hhigh
    push Not at hhigh
    linarith
  have hS₁_lt : ∑ z ∈ S₁, w z < 1 / 2 - a := h_low hS₁_sub h_split hS₂_gt
  have hS₂_lt : ∑ z ∈ S₂, w z < 1 / 2 - a :=
    h_low (U := S₁) hS₂_sub (by rw [h_split, add_comm]) hS₁_gt
  have hS₁_T : (∑ z ∈ S₁, w z) + smallMass w a < 1 / 2 - a :=
    sum_add_smallMass_lt_low hnc hS₁_sub hS₁_lt
  have h_tot := sum_large_add_smallMass w a
  rw [hw_sum, h_split] at h_tot
  linarith

private lemma card_three_isTypeIII {w : ι → ℝ} {a : ℝ}
    (ha_pos : 0 < a) (hw_lt : ∀ i, w i < 1 / 2 + a)
    (hw_sum : ∑ i : ι, w i = 1) (hnc : NoCut w a)
    (hcard : (largeLeaves w a).card = 3) : IsTypeIII w a := by
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp hcard
  have hpair : ∀ {p q r : ι}, p ≠ q → p ≠ r → q ≠ r →
      largeLeaves w a = {p, q, r} → 1 / 2 + a < w p + w q := by
    intro p q r hpq hpr hqr h_eq
    by_contra hle
    push Not at hle
    have hlt : w p + w q < 1 / 2 - a := by
      have h := sum_lt_low_of_le_high hnc (S := {p, q}) (by rw [Finset.sum_pair hpq]; exact hle)
      rwa [Finset.sum_pair hpq] at h
    have hsub : ({p, q} : Finset ι) ⊆ largeLeaves w a := by
      rw [h_eq]
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    have hT := sum_add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair hpq]; exact hlt)
    rw [Finset.sum_pair hpq] at hT
    have hr_lt : w r < 1 / 2 - a := leaf_lt_low hw_lt hnc r
    have htot := sum_large_add_smallMass w a
    rw [hw_sum, h_eq] at htot
    have hp_not : p ∉ ({q, r} : Finset ι) := by simp [hpq, hpr]
    rw [Finset.sum_insert hp_not, Finset.sum_pair hqr] at htot
    linarith
  have heq231 : largeLeaves w a = {x₂, x₃, x₁} := by
    ext z; simp only [heq, Finset.mem_insert, Finset.mem_singleton]; tauto
  have heq312 : largeLeaves w a = {x₃, x₁, x₂} := by
    ext z; simp only [heq, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hx₁ : x₁ ∈ largeLeaves w a := by rw [heq]; simp
  have hx₂ : x₂ ∈ largeLeaves w a := by rw [heq]; simp
  have hx₃ : x₃ ∈ largeLeaves w a := by rw [heq]; simp
  exact ⟨x₁, x₂, x₃, h12, h13, h23,
    mem_largeLeaves.mp hx₁, leaf_lt_low hw_lt hnc x₁,
    mem_largeLeaves.mp hx₂, leaf_lt_low hw_lt hnc x₂,
    mem_largeLeaves.mp hx₃, leaf_lt_low hw_lt hnc x₃,
    hpair h12 h13 h23 heq,
    hpair h23 h12.symm h13.symm heq231,
    hpair h13.symm h23.symm h12 heq312⟩

private lemma card_four_isTypeIII_or_triangle4 {w : ι → ℝ} {a : ℝ}
    (ha_lo : 1 / 14 < a) (ha_hi : a < 1 / 10)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_lt : ∀ i, w i < 1 / 2 + a)
    (hw_sum : ∑ i : ι, w i = 1) (hnc : NoCut w a)
    (hcard : (largeLeaves w a).card = 4) :
    IsTypeIII w a ∨ IsTriangle4 w a := by
  have ha_pos : 0 < a := by linarith
  have hpartition : ∀ {p q r s : ι},
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      largeLeaves w a = {p, q, r, s} →
      (w p + w q < 1 / 2 - a ∧ 1 / 2 + a < w r + w s) ∨
      (w r + w s < 1 / 2 - a ∧ 1 / 2 + a < w p + w q) := by
    intro p q r s hpq hpr hps hqr hqs hrs h_eq
    have hsplit : ∀ {u v : ι}, u ≠ v →
        w u + w v < 1 / 2 - a ∨ 1 / 2 + a < w u + w v := by
      intro u v huv
      by_cases hle : w u + w v ≤ 1 / 2 + a
      · left
        have h := sum_lt_low_of_le_high hnc (S := {u, v}) (by rw [Finset.sum_pair huv]; exact hle)
        rwa [Finset.sum_pair huv] at h
      · right
        exact lt_of_not_ge hle
    have htot := sum_large_add_smallMass w a
    rw [hw_sum, h_eq] at htot
    have hp_not : p ∉ ({q, r, s} : Finset ι) := by simp [hpq, hpr, hps]
    have hq_not : q ∉ ({r, s} : Finset ι) := by simp [hqr, hqs]
    rw [Finset.sum_insert hp_not, Finset.sum_insert hq_not, Finset.sum_pair hrs] at htot
    have hT_nn : 0 ≤ smallMass w a := Finset.sum_nonneg fun i _ => hw_nonneg i
    rcases hsplit hpq with hpq_lo | hpq_hi <;> rcases hsplit hrs with hrs_lo | hrs_hi
    · exfalso
      have hsub : ({p, q} : Finset ι) ⊆ largeLeaves w a := by
        rw [h_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hpq_T := sum_add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair hpq]; exact hpq_lo)
      rw [Finset.sum_pair hpq] at hpq_T
      linarith
    · exact Or.inl ⟨hpq_lo, hrs_hi⟩
    · exact Or.inr ⟨hrs_lo, hpq_hi⟩
    · exfalso
      linarith
  have mk_typeIII : ∀ {y₁ y₂ y₃ : ι},
      y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      y₁ ∈ largeLeaves w a → y₂ ∈ largeLeaves w a → y₃ ∈ largeLeaves w a →
      1 / 2 + a < w y₁ + w y₂ →
      1 / 2 + a < w y₂ + w y₃ →
      1 / 2 + a < w y₃ + w y₁ →
      IsTypeIII w a := by
    intro y₁ y₂ y₃ h12 h13 h23 hy₁ hy₂ hy₃ hp12 hp23 hp31
    exact ⟨y₁, y₂, y₃, h12, h13, h23,
      mem_largeLeaves.mp hy₁, leaf_lt_low hw_lt hnc y₁,
      mem_largeLeaves.mp hy₂, leaf_lt_low hw_lt hnc y₂,
      mem_largeLeaves.mp hy₃, leaf_lt_low hw_lt hnc y₃,
      hp12, hp23, hp31⟩
  have mk_triangle4 : ∀ {x₁ x₂ x₃ x₄ : ι},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      largeLeaves w a = {x₁, x₂, x₃, x₄} →
      w x₁ + w x₂ < 1 / 2 - a →
      w x₂ + w x₃ < 1 / 2 - a →
      w x₃ + w x₁ < 1 / 2 - a →
      1 / 2 + a < w x₁ + w x₄ →
      1 / 2 + a < w x₂ + w x₄ →
      1 / 2 + a < w x₃ + w x₄ →
      IsTriangle4 w a := by
    intro x₁ x₂ x₃ x₄ h12 h13 h14 h23 h24 h34 h_eq h12_lo h23_lo h31_lo h14_hi h24_hi h34_hi
    have hT_nn : 0 ≤ smallMass w a := Finset.sum_nonneg fun i _ => hw_nonneg i
    have htot := sum_large_add_smallMass w a
    rw [hw_sum, h_eq] at htot
    have hx1_not : x₁ ∉ ({x₂, x₃, x₄} : Finset ι) := by simp [h12, h13, h14]
    have hx2_not : x₂ ∉ ({x₃, x₄} : Finset ι) := by simp [h23, h24]
    rw [Finset.sum_insert hx1_not, Finset.sum_insert hx2_not, Finset.sum_pair h34] at htot
    have hx₄_mem : x₄ ∈ largeLeaves w a := by rw [h_eq]; simp
    have hx₄_lt : w x₄ < 1 / 2 - a := leaf_lt_low hw_lt hnc x₄
    have hx₄_T : w x₄ + smallMass w a < 1 / 2 - a := by
      have h := sum_add_smallMass_lt_low hnc (S := {x₄})
        (Finset.singleton_subset_iff.mpr hx₄_mem) (by simpa using hx₄_lt)
      simpa using h
    have hx₄_lb : 1 / 4 + 3 * a / 2 + smallMass w a / 2 < w x₄ := by linarith
    have hT_ub : smallMass w a < (1 / 2 - 5 * a) / 3 := by linarith
    have hx₁_lb : 2 * a + smallMass w a < w x₁ := by linarith
    have hx₂_lb : 2 * a + smallMass w a < w x₂ := by linarith
    have hx₃_lb : 2 * a + smallMass w a < w x₃ := by linarith
    have hx₄_lb2 : 2 * a + smallMass w a < w x₄ := by linarith
    have h_all_lb : ∀ x ∈ largeLeaves w a, 2 * a + smallMass w a < w x := by
      intro x hx
      rw [h_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
    have hsub12 : ({x₁, x₂} : Finset ι) ⊆ largeLeaves w a := by
      rw [h_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hsub23 : ({x₂, x₃} : Finset ι) ⊆ largeLeaves w a := by
      rw [h_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hsub31 : ({x₃, x₁} : Finset ι) ⊆ largeLeaves w a := by
      rw [h_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hx12_T := sum_add_smallMass_lt_low hnc hsub12 (by rw [Finset.sum_pair h12]; exact h12_lo)
    rw [Finset.sum_pair h12] at hx12_T
    have hx23_T := sum_add_smallMass_lt_low hnc hsub23 (by rw [Finset.sum_pair h23]; exact h23_lo)
    rw [Finset.sum_pair h23] at hx23_T
    have hx31_T := sum_add_smallMass_lt_low hnc hsub31 (by rw [Finset.sum_pair h13.symm]; exact h31_lo)
    rw [Finset.sum_pair h13.symm] at hx31_T
    have h_base_ub : ∀ x ∈ ({x₁, x₂, x₃} : Finset ι), w x + 2 * smallMass w a < 1 / 2 - 3 * a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    have hx₄_gt_4a : 4 * a < w x₄ := by linarith
    exact ⟨hcard, hT_ub, x₁, x₂, x₃, x₄, h12, h13, h14, h23, h24, h34, h_eq,
      h12_lo, h23_lo, h31_lo, h14_hi, h24_hi, h34_hi, h_all_lb, h_base_ub, hx₄_lb, hx₄_gt_4a⟩
  obtain ⟨a₁, a₂, a₃, a₄, h12, h13, h14, h23, h24, h34, heq⟩ := Finset.card_eq_four.mp hcard
  have heq2 : largeLeaves w a = {a₁, a₃, a₂, a₄} := by
    ext z; simp only [heq, Finset.mem_insert, Finset.mem_singleton]; tauto
  have heq3 : largeLeaves w a = {a₁, a₄, a₂, a₃} := by
    ext z; simp only [heq, Finset.mem_insert, Finset.mem_singleton]; tauto
  have ha₁ : a₁ ∈ largeLeaves w a := by rw [heq]; simp
  have ha₂ : a₂ ∈ largeLeaves w a := by rw [heq]; simp
  have ha₃ : a₃ ∈ largeLeaves w a := by rw [heq]; simp
  have ha₄ : a₄ ∈ largeLeaves w a := by rw [heq]; simp
  have hp1 := hpartition h12 h13 h14 h23 h24 h34 heq
  have hp2 := hpartition h13 h12 h14 h23.symm h34 h24 heq2
  have hp3 := hpartition h14 h12 h13 h24.symm h34.symm h23 heq3
  rcases hp1 with ⟨h12_lo, h34_hi⟩ | ⟨h34_lo, h12_hi⟩ <;>
  rcases hp2 with ⟨h13_lo, h24_hi⟩ | ⟨h24_lo, h13_hi⟩ <;>
  rcases hp3 with ⟨h14_lo, h23_hi⟩ | ⟨h23_lo, h14_hi⟩
  · exact Or.inl (mk_typeIII h23 h24 h34 ha₂ ha₃ ha₄ h23_hi h34_hi (by linarith))
  · exact Or.inr (mk_triangle4 h12 h13 h14 h23 h24 h34 heq
      h12_lo h23_lo (by linarith) h14_hi h24_hi h34_hi)
  · have h_eq' : largeLeaves w a = {a₁, a₂, a₄, a₃} := by
      ext z; simp only [heq, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact Or.inr (mk_triangle4 h12 h14 h13 h24 h23 h34.symm h_eq'
      h12_lo h24_lo (by linarith) h13_hi h23_hi (by linarith))
  · exact Or.inl (mk_typeIII h13 h14 h34 ha₁ ha₃ ha₄ h13_hi h34_hi (by linarith))
  · have h_eq' : largeLeaves w a = {a₁, a₃, a₄, a₂} := by
      ext z; simp only [heq, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact Or.inr (mk_triangle4 h13 h14 h12 h34 h23.symm h24.symm h_eq'
      h13_lo h34_lo (by linarith) h12_hi (by linarith) (by linarith))
  · exact Or.inl (mk_typeIII h12 h14 h24 ha₁ ha₂ ha₄ h12_hi h24_hi (by linarith))
  · exact Or.inl (mk_typeIII h12 h13 h23 ha₁ ha₂ ha₃ h12_hi h23_hi (by linarith))
  · have h_eq' : largeLeaves w a = {a₂, a₃, a₄, a₁} := by
      ext z; simp only [heq, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact Or.inr (mk_triangle4 h23 h24 h12.symm h34 h13.symm h14.symm h_eq'
      h23_lo h34_lo (by linarith) (by linarith) (by linarith) (by linarith))

private lemma card_five_isAllLow5 {w : ι → ℝ} {a : ℝ}
    (ha_lo : 1 / 14 < a) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : ι, w i = 1) (hnc : NoCut w a)
    (hcard : (largeLeaves w a).card = 5) : IsAllLow5 w a := by
  have hpairs : ∀ x ∈ largeLeaves w a, ∀ y ∈ largeLeaves w a, x ≠ y → w x + w y < 1 / 2 - a := by
    intro x hx y hy hxy
    by_contra hle
    have hhigh : 1 / 2 + a < w x + w y := by
      by_contra hle'
      push Not at hle'
      have h := sum_lt_low_of_le_high hnc (S := {x, y}) (by rw [Finset.sum_pair hxy]; exact hle')
      rw [Finset.sum_pair hxy] at h
      exact hle h
    let R := largeLeaves w a \ {x, y}
    have hsub : ({x, y} : Finset ι) ⊆ largeLeaves w a :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hR_sub : R ⊆ largeLeaves w a := fun _ hz => (Finset.mem_sdiff.mp hz).1
    have hR_card : R.card = 3 := by
      rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair hxy]
    have hR_ne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hR_sum : 6 * a < ∑ z ∈ R, w z := by
      calc 6 * a
          = ∑ _z ∈ R, (2 * a) := by
            rw [Finset.sum_const, nsmul_eq_mul, hR_card]
            push_cast
            ring
        _ < ∑ z ∈ R, w z :=
            Finset.sum_lt_sum_of_nonempty hR_ne fun z hz => mem_largeLeaves.mp (hR_sub hz)
    have hsum_large : ∑ z ∈ largeLeaves w a, w z = (∑ z ∈ R, w z) + (w x + w y) := by
      have hunion : R ∪ {x, y} = largeLeaves w a := Finset.sdiff_union_of_subset hsub
      rw [← hunion, Finset.sum_union Finset.sdiff_disjoint, Finset.sum_pair hxy]
    have hsum_le : ∑ z ∈ largeLeaves w a, w z ≤ 1 := by
      calc ∑ z ∈ largeLeaves w a, w z
          ≤ ∑ z : ι, w z := Finset.sum_le_univ_sum_of_nonneg hw_nonneg
        _ = 1 := hw_sum
    linarith
  have hlb : ∀ x ∈ largeLeaves w a, 2 * a + smallMass w a < w x := by
    intro x hx
    let S := (largeLeaves w a).erase x
    have hS_sub : S ⊆ largeLeaves w a := Finset.erase_subset x (largeLeaves w a)
    have hS_card : S.card = 4 := by rw [Finset.card_erase_of_mem hx, hcard]
    obtain ⟨y₁, y₂, y₃, y₄, h12, h13, h14, h23, h24, h34, hS_eq⟩ := Finset.card_eq_four.mp hS_card
    have hy₁ : y₁ ∈ largeLeaves w a := hS_sub (by rw [hS_eq]; simp)
    have hy₂ : y₂ ∈ largeLeaves w a := hS_sub (by rw [hS_eq]; simp)
    have hy₃ : y₃ ∈ largeLeaves w a := hS_sub (by rw [hS_eq]; simp)
    have hy₄ : y₄ ∈ largeLeaves w a := hS_sub (by rw [hS_eq]; simp)
    have hp12_lo : w y₁ + w y₂ < 1 / 2 - a := hpairs y₁ hy₁ y₂ hy₂ h12
    have hp34_lo : w y₃ + w y₄ < 1 / 2 - a := hpairs y₃ hy₃ y₄ hy₄ h34
    have hsub12 : ({y₁, y₂} : Finset ι) ⊆ largeLeaves w a :=
      Finset.insert_subset_iff.mpr ⟨hy₁, Finset.singleton_subset_iff.mpr hy₂⟩
    have hsub34 : ({y₃, y₄} : Finset ι) ⊆ largeLeaves w a :=
      Finset.insert_subset_iff.mpr ⟨hy₃, Finset.singleton_subset_iff.mpr hy₄⟩
    have hp12_T := sum_add_smallMass_lt_low hnc hsub12 (by rw [Finset.sum_pair h12]; exact hp12_lo)
    rw [Finset.sum_pair h12] at hp12_T
    have hp34_T := sum_add_smallMass_lt_low hnc hsub34 (by rw [Finset.sum_pair h34]; exact hp34_lo)
    rw [Finset.sum_pair h34] at hp34_T
    have htot := sum_large_add_smallMass w a
    rw [hw_sum] at htot
    have hlarge_eq : largeLeaves w a = insert x S := (Finset.insert_erase hx).symm
    have hxS : x ∉ S := Finset.notMem_erase x (largeLeaves w a)
    have hy1_not : y₁ ∉ ({y₂, y₃, y₄} : Finset ι) := by simp [h12, h13, h14]
    have hy2_not : y₂ ∉ ({y₃, y₄} : Finset ι) := by simp [h23, h24]
    rw [hlarge_eq, Finset.sum_insert hxS, hS_eq,
      Finset.sum_insert hy1_not, Finset.sum_insert hy2_not, Finset.sum_pair h34] at htot
    linarith
  have hT_ub : smallMass w a < (1 / 2 - 5 * a) / 3 := by
    have hne : (largeLeaves w a).Nonempty := Finset.card_pos.mp (by omega)
    have hsum_gt : 5 * (2 * a + smallMass w a) < ∑ x ∈ largeLeaves w a, w x := by
      calc 5 * (2 * a + smallMass w a)
          = ∑ _x ∈ largeLeaves w a, (2 * a + smallMass w a) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
            push_cast
            ring
        _ < ∑ x ∈ largeLeaves w a, w x := Finset.sum_lt_sum_of_nonempty hne hlb
    have htot := sum_large_add_smallMass w a
    rw [hw_sum] at htot
    linarith
  have hub : ∀ x ∈ largeLeaves w a, w x + 2 * smallMass w a < 1 / 2 - 3 * a := by
    intro x hx
    have hS_pos : 0 < ((largeLeaves w a).erase x).card := by
      rw [Finset.card_erase_of_mem hx, hcard]
      norm_num
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hS_pos
    have hy_ne : y ≠ x := (Finset.mem_erase.mp hy).1
    have hy_mem : y ∈ largeLeaves w a := (Finset.mem_erase.mp hy).2
    have hxy_lt : w x + w y < 1 / 2 - a := hpairs x hx y hy_mem hy_ne.symm
    have hxy_sub : ({x, y} : Finset ι) ⊆ largeLeaves w a :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy_mem⟩
    have hxy_T := sum_add_smallMass_lt_low hnc hxy_sub
      (by rw [Finset.sum_pair hy_ne.symm]; exact hxy_lt)
    rw [Finset.sum_pair hy_ne.symm] at hxy_T
    have hy_lb := hlb y hy_mem
    linarith
  exact ⟨hcard, hT_ub, hpairs, fun x hx => ⟨hlb x hx, hub x hx⟩⟩

/-- For `1 / 14 < a < 1 / 10`, every normalized no-cut configuration is one of
`IsTypeIII`, `IsTriangle4`, or `IsAllLow5`. -/
theorem no_cut_between_one_fourteenth_one_tenth {w : ι → ℝ} {a : ℝ}
    (ha_lo : 1 / 14 < a) (ha_hi : a < 1 / 10)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_lt : ∀ i, w i < 1 / 2 + a)
    (hw_sum : ∑ i : ι, w i = 1) (hnc : NoCut w a) :
    IsTypeIII w a ∨ IsTriangle4 w a ∨ IsAllLow5 w a := by
  have hge3 : 3 ≤ (largeLeaves w a).card := large_card_ge_three hw_nonneg hw_lt hw_sum hnc
  have hle5 : (largeLeaves w a).card ≤ 5 :=
    large_card_le_five_of_gt_one_fourteenth ha_lo hw_nonneg hw_sum hnc
  have hcases :
      (largeLeaves w a).card = 3 ∨
      (largeLeaves w a).card = 4 ∨
      (largeLeaves w a).card = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · exact Or.inl (card_three_isTypeIII (by linarith) hw_lt hw_sum hnc h3)
  · rcases card_four_isTypeIII_or_triangle4 ha_lo ha_hi hw_nonneg hw_lt hw_sum hnc h4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (card_five_isAllLow5 ha_lo hw_nonneg hw_sum hnc h5))

end

/-! ## 4. Rational line-3 threshold certificate -/

/-- Exact rational threshold certificate for `a = 935 / 10000 + 1 / 10 ^ 7`. -/
theorem line3_thresholds_cert :
    let a : ℚ := 935 / 10000 + 1 / 10 ^ 7
    1 / 14 < a ∧ a < 1 / 10 ∧
    (1 / 2 - 5 * a) / 3 < 13 / 1200 ∧
    1 / 2 - 3 * a < 2195 / 10000 ∧
    374 / 1000 < 4 * a := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

#print axioms a_lt_half_of_noCut
#print axioms leaf_lt_low
#print axioms add_small_lt_low
#print axioms large_card_ge_three
#print axioms no_cut_gt_one_tenth
#print axioms no_cut_between_one_fourteenth_one_tenth
#print axioms line3_thresholds_cert

end TwinPrimes.BoundedGapSieve.K11LeafClassification
