import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import TwinPrimes.BoundedGapSieve.K11LeafClassification

/-!
# K=11 Dense Elimination: No-Cut Classification and Exact Rational Certificates

Formalizes two exact components of `04-dense/RESULT.md` §3 (Front 03, $H_1 \le 94$):

1. **Combinatorial "No-Cut" classification (`04-dense/RESULT.md` §3)**:
   For a finite leaf family `x : Fin n → ℝ` with `∀ i, 0 < x i`, `∑ i, x i = 1`,
   threshold `a ∈ (0, 1/4)`, `l = 1/2 - a`, `u = 1/2 + a`, and `NoCut x a`:
   - `leaf_lt_low`: if `∀ i, x i ≤ u`, then `∀ i, x i < l`.
   - `add_small_preserves_low`: adding small leaves (`≤ 2 * a`) to a subset with sum `< l`
     keeps the sum `< l`.
   - `at_least_three_large`: `(largeLeaves x a).card ≥ 3`.
   - `exact_three_large_of_a_gt_tenth`: for `1/10 < a`, `(largeLeaves x a).card = 3`
     and every pair of large leaves exceeds `u` (Type III).
   - `at_most_five_large_of_a_gt_one_fourteenth`: for `1/14 < a`, `(largeLeaves x a).card ≤ 5`.
   - `triangle_small_mass_bound`: if `largeLeaves x a` contains 3 leaves whose 3 pairs
     are `< l`, then `T = smallMass x a < (1/2 - 5 * a) / 3` and each of the 3 leaves
     satisfies `x i_k + 2 * T < 1/2 - 3 * a` (excluding the line-3 tests).
   - `fourth_leaf_gt_four_a`: in the 4-large-leaf triangle case, the 4th large leaf
     exceeds `1/4 + 3 * a / 2 + T / 2` and `4 * a`.

2. **Exact rational certificates over `ℚ` (`norm_num`)**:
   - The 4 rows of `04-dense` (`0.520519`, `0.523099`, `0.523999`, `0.529259`) with all
     Stadlmann, Polymath `D_4`, Type II, Type III, and line-3 exclusion inequalities.
   - The 5 optimal limit ceilings as `d → 0+`:
     Stadlmann all-`t` `21/40`, Polymath `D_4` all-`t` `157/300`, Stadlmann 3-case `83/158`,
     `D_4` 3-case `691/1318`, and Type II divisor `9/17`, together with their optimality
     proofs and `A₄` extension equivalence.

Scope: finite-sum combinatorics and exact rational certificates; analytic sieve estimates
(Stadlmann Prop. 1, Polymath Thm. 2.8) are external.

@domain BoundedGapSieve
@role dense-divisibility-elimination
@status proved
@requires K11LeafClassification
@provides NoCut, largeLeaves, smallLeaves, smallMass, leaf_lt_low, add_small_preserves_low, at_least_three_large, exact_three_large_of_a_gt_tenth, at_most_five_large_of_a_gt_one_fourteenth, triangle_small_mass_bound, fourth_leaf_gt_four_a, dense_row1_cert, dense_row2_cert, dense_row3_cert, dense_row4_cert, optimal_ceilings_d_zero_cert
@combines-with K11ClippingMargin, K11LeafClassification, K11DoubleInversion, K11ProjectionCauchy
-/

namespace TwinPrimes.BoundedGapSieve.K11DenseElimination

open scoped BigOperators

section NoCutCombinatorics

/-- Large leaves: indices `i : Fin n` with `2 * a < x i` (delegated to `K11LeafClassification`). -/
noncomputable abbrev largeLeaves {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : Finset (Fin n) :=
  K11LeafClassification.largeLeaves x a

/-- Small leaves: indices `i : Fin n` with `x i ≤ 2 * a` (delegated to `K11LeafClassification`). -/
noncomputable abbrev smallLeaves {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : Finset (Fin n) :=
  K11LeafClassification.smallLeaves x a

/-- Total mass `T` of small leaves (delegated to `K11LeafClassification`). -/
noncomputable abbrev smallMass {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : ℝ :=
  K11LeafClassification.smallMass x a

/-- No-cut condition: no subset of leaves has sum in `[1/2 - a, 1/2 + a]`
(delegated to `K11LeafClassification`). -/
abbrev NoCut {n : ℕ} (x : Fin n → ℝ) (a : ℝ) : Prop :=
  K11LeafClassification.NoCut x a

private lemma mem_largeLeaves {n : ℕ} {x : Fin n → ℝ} {a : ℝ} {i : Fin n} :
    i ∈ largeLeaves x a ↔ 2 * a < x i := by
  simp [largeLeaves, K11LeafClassification.largeLeaves]

private lemma mem_smallLeaves {n : ℕ} {x : Fin n → ℝ} {a : ℝ} {i : Fin n} :
    i ∈ smallLeaves x a ↔ x i ≤ 2 * a := by
  simp [smallLeaves, K11LeafClassification.smallLeaves]

private lemma smallLeaves_eq_sdiff {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    smallLeaves x a = Finset.univ \ largeLeaves x a := by
  ext i
  simp [smallLeaves, largeLeaves, K11LeafClassification.smallLeaves,
    K11LeafClassification.largeLeaves, not_lt]

private lemma disjoint_large_small {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    Disjoint (largeLeaves x a) (smallLeaves x a) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_largeLeaves] at hi1
  rw [mem_smallLeaves] at hi2
  linarith

private lemma large_union_small {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    largeLeaves x a ∪ smallLeaves x a = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_largeLeaves, mem_smallLeaves, Finset.mem_univ, iff_true]
  exact lt_or_ge (2 * a) (x i)

private lemma sum_large_add_smallMass {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    (∑ i ∈ largeLeaves x a, x i) + smallMass x a = ∑ i : Fin n, x i := by
  unfold smallMass K11LeafClassification.smallMass
  rw [← Finset.sum_union (disjoint_large_small x a), large_union_small]

private lemma sum_lt_low_of_le_high {n : ℕ} {x : Fin n → ℝ} {a : ℝ} (hnc : NoCut x a)
    {S : Finset (Fin n)} (hS : ∑ i ∈ S, x i ≤ 1 / 2 + a) :
    ∑ i ∈ S, x i < 1 / 2 - a := by
  by_contra h
  exact hnc S ⟨not_lt.mp h, hS⟩

private lemma sum_gt_high_of_gt_low {n : ℕ} {x : Fin n → ℝ} {a : ℝ} (hnc : NoCut x a)
    {S : Finset (Fin n)} (hS : 1 / 2 - a < ∑ i ∈ S, x i) :
    1 / 2 + a < ∑ i ∈ S, x i := by
  by_contra h
  exact hnc S ⟨le_of_lt hS, not_lt.mp h⟩

/-- If every single leaf is at most `u = 1/2 + a` and `NoCut x a` holds,
then every leaf is strictly below `l = 1/2 - a`. -/
theorem leaf_lt_low {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (hx_le : ∀ i, x i ≤ 1 / 2 + a) (hnc : NoCut x a) (i : Fin n) :
    x i < 1 / 2 - a := by
  have h := sum_lt_low_of_le_high hnc (S := {i}) (by simpa using hx_le i)
  simpa using h

/-- Adding a disjoint set `T_set` of small leaves (`x j ≤ 2 * a`) to a set `S`
with sum `< l` keeps the combined sum `< l` under `NoCut x a`. -/
theorem add_small_preserves_low {n : ℕ} {x : Fin n → ℝ} {a : ℝ} (hnc : NoCut x a)
    {S T_set : Finset (Fin n)} (hdisj : Disjoint S T_set)
    (hS : ∑ i ∈ S, x i < 1 / 2 - a) (hT : ∀ j ∈ T_set, x j ≤ 2 * a) :
    ∑ i ∈ S ∪ T_set, x i < 1 / 2 - a := by
  induction T_set using Finset.induction_on with
  | empty => simpa using hS
  | @insert j T' hj ih =>
    have hdisj' : Disjoint S T' := hdisj.mono_right (Finset.subset_insert j T')
    have hjS : j ∉ S :=
      fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self j T')
    have hST' : ∑ i ∈ S ∪ T', x i < 1 / 2 - a :=
      ih hdisj' (fun k hk => hT k (Finset.mem_insert_of_mem hk))
    have hj_le : x j ≤ 2 * a := hT j (Finset.mem_insert_self j T')
    have hj_not : j ∉ S ∪ T' := by simp [hjS, hj]
    have hsum_le : ∑ i ∈ S ∪ insert j T', x i ≤ 1 / 2 + a := by
      rw [Finset.union_insert, Finset.sum_insert hj_not]
      linarith
    exact sum_lt_low_of_le_high hnc hsum_le

private lemma add_smallMass_lt_low {n : ℕ} {x : Fin n → ℝ} {a : ℝ} (hnc : NoCut x a)
    {S : Finset (Fin n)} (hS_sub : S ⊆ largeLeaves x a) (hS_lt : ∑ i ∈ S, x i < 1 / 2 - a) :
    (∑ i ∈ S, x i) + smallMass x a < 1 / 2 - a := by
  have hdisj : Disjoint S (smallLeaves x a) :=
    (disjoint_large_small x a).mono_left hS_sub
  have h := add_small_preserves_low hnc hdisj hS_lt (fun j hj => mem_smallLeaves.mp hj)
  rwa [Finset.sum_union hdisj] at h

/-- Under `NoCut x a`, `a ∈ (0, 1/4)`, `∑ i, x i = 1`, and `∀ i, x i ≤ 1/2 + a`,
there are at least 3 large leaves (`2 * a < x i`). -/
theorem at_least_three_large {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha_pos : 0 < a) (ha_lt : a < 1 / 4)
    (hx_le : ∀ i, x i ≤ 1 / 2 + a) (hx_sum : ∑ i, x i = 1) (hnc : NoCut x a) :
    3 ≤ (largeLeaves x a).card := by
  by_contra hlt
  have hle2 : (largeLeaves x a).card ≤ 2 := by omega
  have hcases :
      (largeLeaves x a).card = 0 ∨
      (largeLeaves x a).card = 1 ∨
      (largeLeaves x a).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hL : largeLeaves x a = ∅ := Finset.card_eq_zero.mp h0
    have hT : (∑ i ∈ (∅ : Finset (Fin n)), x i) + smallMass x a < 1 / 2 - a :=
      add_smallMass_lt_low hnc (Finset.empty_subset _) (by simp; linarith)
    have htot := sum_large_add_smallMass x a
    rw [hL, Finset.sum_empty, zero_add, hx_sum] at htot
    simp only [Finset.sum_empty, zero_add] at hT
    linarith
  · obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp h1
    have hi₁_mem : i₁ ∈ largeLeaves x a := by rw [hi₁]; exact Finset.mem_singleton_self i₁
    have hS : ({i₁} : Finset (Fin n)) ⊆ largeLeaves x a := by rw [hi₁]
    have hi₁_lt : x i₁ < 1 / 2 - a := leaf_lt_low hx_le hnc i₁
    have hT := add_smallMass_lt_low hnc hS (by simpa using hi₁_lt)
    have htot := sum_large_add_smallMass x a
    rw [hi₁, Finset.sum_singleton, hx_sum] at htot
    simp only [Finset.sum_singleton] at hT
    linarith
  · obtain ⟨i₁, i₂, hne, h12⟩ := Finset.card_eq_two.mp h2
    have hS1 : ({i₁} : Finset (Fin n)) ⊆ largeLeaves x a := by
      rw [h12]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i₁ {i₂})
    have hi₁_lt : x i₁ < 1 / 2 - a := leaf_lt_low hx_le hnc i₁
    have hi₂_lt : x i₂ < 1 / 2 - a := leaf_lt_low hx_le hnc i₂
    have hT1 := add_smallMass_lt_low hnc hS1 (by simpa using hi₁_lt)
    have htot := sum_large_add_smallMass x a
    rw [h12, Finset.sum_pair hne, hx_sum] at htot
    simp only [Finset.sum_singleton] at hT1
    linarith

private lemma pair_gt_high_of_gt_tenth {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha_gt : 1 / 10 < a) (hnc : NoCut x a) {i j : Fin n}
    (hi : i ∈ largeLeaves x a) (hj : j ∈ largeLeaves x a) (hij : i ≠ j) :
    1 / 2 + a < x i + x j := by
  have hxi : 2 * a < x i := mem_largeLeaves.mp hi
  have hxj : 2 * a < x j := mem_largeLeaves.mp hj
  have hgt_low : 1 / 2 - a < ∑ k ∈ ({i, j} : Finset (Fin n)), x k := by
    rw [Finset.sum_pair hij]
    linarith
  have h := sum_gt_high_of_gt_low hnc hgt_low
  rwa [Finset.sum_pair hij] at h

/-- When `1/10 < a`, `(largeLeaves x a).card = 3` and every pair of distinct large leaves
has sum `> 1/2 + a` (Type III). -/
theorem exact_three_large_of_a_gt_tenth {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha_gt : 1 / 10 < a) (ha_lt : a < 1 / 4)
    (hx_pos : ∀ i, 0 < x i) (hx_le : ∀ i, x i ≤ 1 / 2 + a) (hx_sum : ∑ i, x i = 1)
    (hnc : NoCut x a) :
    (largeLeaves x a).card = 3 ∧
      ∀ i ∈ largeLeaves x a, ∀ j ∈ largeLeaves x a, i ≠ j → 1 / 2 + a < x i + x j := by
  have hge3 : 3 ≤ (largeLeaves x a).card :=
    at_least_three_large (by linarith) ha_lt hx_le hx_sum hnc
  have hpair : ∀ i ∈ largeLeaves x a, ∀ j ∈ largeLeaves x a, i ≠ j → 1 / 2 + a < x i + x j :=
    fun i hi j hj hij => pair_gt_high_of_gt_tenth ha_gt hnc hi hj hij
  have hle3 : (largeLeaves x a).card ≤ 3 := by
    by_contra hgt3
    have hge4 : 4 ≤ (largeLeaves x a).card := by omega
    obtain ⟨P₁, hP₁_sub, hP₁_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ (largeLeaves x a).card)
    have hrest_card : 2 ≤ (largeLeaves x a \ P₁).card := by
      have hs : (largeLeaves x a \ P₁).card = (largeLeaves x a).card - P₁.card :=
        Finset.card_sdiff_of_subset hP₁_sub
      omega
    obtain ⟨P₂, hP₂_sub, hP₂_card⟩ := Finset.exists_subset_card_eq hrest_card
    have hdisj : Disjoint P₁ P₂ :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp (hP₂_sub h2)).2 h1
    obtain ⟨a₁, b₁, hab₁, hP₁_eq⟩ := Finset.card_eq_two.mp hP₁_card
    obtain ⟨a₂, b₂, hab₂, hP₂_eq⟩ := Finset.card_eq_two.mp hP₂_card
    have hP₁_gt : 1 / 2 + a < ∑ i ∈ P₁, x i := by
      rw [hP₁_eq, Finset.sum_pair hab₁]
      exact hpair a₁ (hP₁_sub (by rw [hP₁_eq]; simp)) b₁ (hP₁_sub (by rw [hP₁_eq]; simp)) hab₁
    have hP₂_sub' : P₂ ⊆ largeLeaves x a := hP₂_sub.trans Finset.sdiff_subset
    have hP₂_gt : 1 / 2 + a < ∑ i ∈ P₂, x i := by
      rw [hP₂_eq, Finset.sum_pair hab₂]
      exact hpair a₂ (hP₂_sub' (by rw [hP₂_eq]; simp)) b₂ (hP₂_sub' (by rw [hP₂_eq]; simp)) hab₂
    have hsum_union : (∑ i ∈ P₁, x i) + (∑ i ∈ P₂, x i) ≤ ∑ i : Fin n, x i := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_univ_sum_of_nonneg (fun i => le_of_lt (hx_pos i))
    linarith
  exact ⟨by omega, hpair⟩

private lemma triple_gt_high_of_gt_one_fourteenth {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha_gt : 1 / 14 < a) (hnc : NoCut x a) {S : Finset (Fin n)}
    (hS_sub : S ⊆ largeLeaves x a) (hS_card : S.card = 3) :
    1 / 2 + a < ∑ i ∈ S, x i := by
  have hS_gt : 6 * a < ∑ i ∈ S, x i := by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    calc 6 * a = ∑ _i ∈ S, (2 * a) := by
          rw [Finset.sum_const, nsmul_eq_mul, hS_card]
          norm_num
          ring
      _ < ∑ i ∈ S, x i :=
          Finset.sum_lt_sum_of_nonempty hne (fun i hi => mem_largeLeaves.mp (hS_sub hi))
  exact sum_gt_high_of_gt_low hnc (by linarith)

/-- When `1/14 < a`, any triple of large leaves exceeds `u = 1/2 + a`, so there cannot
exist two disjoint triples of large leaves; hence `(largeLeaves x a).card ≤ 5`. -/
theorem at_most_five_large_of_a_gt_one_fourteenth {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha_gt : 1 / 14 < a) (hx_pos : ∀ i, 0 < x i) (hx_sum : ∑ i, x i = 1)
    (hnc : NoCut x a) :
    (largeLeaves x a).card ≤ 5 := by
  by_contra hgt5
  have hge6 : 6 ≤ (largeLeaves x a).card := by omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ :=
    Finset.exists_subset_card_eq (by omega : 3 ≤ (largeLeaves x a).card)
  have hrest_card : 3 ≤ (largeLeaves x a \ S₁).card := by
    have hs : (largeLeaves x a \ S₁).card = (largeLeaves x a).card - S₁.card :=
      Finset.card_sdiff_of_subset hS₁_sub
    omega
  obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hrest_card
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp (hS₂_sub h2)).2 h1
  have hS₁_gt : 1 / 2 + a < ∑ i ∈ S₁, x i :=
    triple_gt_high_of_gt_one_fourteenth ha_gt hnc hS₁_sub hS₁_card
  have hS₂_gt : 1 / 2 + a < ∑ i ∈ S₂, x i :=
    triple_gt_high_of_gt_one_fourteenth ha_gt hnc (hS₂_sub.trans Finset.sdiff_subset) hS₂_card
  have hsum_union : (∑ i ∈ S₁, x i) + (∑ i ∈ S₂, x i) ≤ ∑ i : Fin n, x i := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_univ_sum_of_nonneg (fun i => le_of_lt (hx_pos i))
  linarith

/-- If `1/14 < a` and `largeLeaves x a` contains 3 distinct leaves `i₁, i₂, i₃` whose
3 pairwise sums are `< l = 1/2 - a`, then `T = smallMass x a < (1/2 - 5 * a) / 3`
and `x i_k + 2 * T < 1/2 - 3 * a` for each `k ∈ {1, 2, 3}` (excluding line-3 tests). -/
theorem triangle_small_mass_bound {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha_gt : 1 / 14 < a) (ha_lt : a < 1 / 4)
    (hx_pos : ∀ i, 0 < x i) (hx_le : ∀ i, x i ≤ 1 / 2 + a) (hx_sum : ∑ i, x i = 1)
    (hnc : NoCut x a) {i₁ i₂ i₃ : Fin n}
    (hi₁ : i₁ ∈ largeLeaves x a) (hi₂ : i₂ ∈ largeLeaves x a) (hi₃ : i₃ ∈ largeLeaves x a)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hp12 : x i₁ + x i₂ < 1 / 2 - a) (hp23 : x i₂ + x i₃ < 1 / 2 - a)
    (hp31 : x i₃ + x i₁ < 1 / 2 - a) :
    smallMass x a < (1 / 2 - 5 * a) / 3 ∧
      x i₁ + 2 * smallMass x a < 1 / 2 - 3 * a ∧
      x i₂ + 2 * smallMass x a < 1 / 2 - 3 * a ∧
      x i₃ + 2 * smallMass x a < 1 / 2 - 3 * a := by
  have hle5 : (largeLeaves x a).card ≤ 5 :=
    at_most_five_large_of_a_gt_one_fourteenth ha_gt hx_pos hx_sum hnc
  have htri_sub : ({i₁, i₂, i₃} : Finset (Fin n)) ⊆ largeLeaves x a := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have htri_card : ({i₁, i₂, i₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hp12_T : x i₁ + x i₂ + smallMass x a < 1 / 2 - a := by
    have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ largeLeaves x a :=
      Finset.insert_subset_iff.mpr ⟨hi₁, Finset.singleton_subset_iff.mpr hi₂⟩
    have h := add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair h12]; exact hp12)
    rwa [Finset.sum_pair h12] at h
  have hp23_T : x i₂ + x i₃ + smallMass x a < 1 / 2 - a := by
    have hsub : ({i₂, i₃} : Finset (Fin n)) ⊆ largeLeaves x a :=
      Finset.insert_subset_iff.mpr ⟨hi₂, Finset.singleton_subset_iff.mpr hi₃⟩
    have h := add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair h23]; exact hp23)
    rwa [Finset.sum_pair h23] at h
  have hp31_T : x i₃ + x i₁ + smallMass x a < 1 / 2 - a := by
    have hsub : ({i₃, i₁} : Finset (Fin n)) ⊆ largeLeaves x a :=
      Finset.insert_subset_iff.mpr ⟨hi₃, Finset.singleton_subset_iff.mpr hi₁⟩
    have h := add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair h13.symm]; exact hp31)
    rwa [Finset.sum_pair h13.symm] at h
  have hne3 : (largeLeaves x a).card ≠ 3 := by
    intro hcard3
    have heq : ({i₁, i₂, i₃} : Finset (Fin n)) = largeLeaves x a :=
      Finset.eq_of_subset_of_card_le htri_sub (by omega)
    have htot := sum_large_add_smallMass x a
    rw [← heq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hx_sum] at htot
    have hi₃_le := hx_le i₃
    linarith
  have hcard45 : (largeLeaves x a).card = 4 ∨ (largeLeaves x a).card = 5 := by
    have hge3 : 3 ≤ (largeLeaves x a).card :=
      at_least_three_large (by linarith) ha_lt hx_le hx_sum hnc
    omega
  have hrest_sum_lt : (∑ z ∈ largeLeaves x a \ {i₁, i₂, i₃}, x z) + smallMass x a < 1 / 2 - a := by
    let R := largeLeaves x a \ {i₁, i₂, i₃}
    have hR_sub : R ⊆ largeLeaves x a := Finset.sdiff_subset
    have hR_card : R.card = (largeLeaves x a).card - 3 := by
      rw [← htri_card]
      exact Finset.card_sdiff_of_subset htri_sub
    have hR_lt : ∑ z ∈ R, x z < 1 / 2 - a := by
      rcases hcard45 with h4 | h5
      · have hR1 : R.card = 1 := by omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hR1
        rw [hw, Finset.sum_singleton]
        exact leaf_lt_low hx_le hnc w
      · have htri_gt : 1 / 2 + a < ∑ z ∈ ({i₁, i₂, i₃} : Finset (Fin n)), x z :=
          triple_gt_high_of_gt_one_fourteenth ha_gt hnc htri_sub htri_card
        have hunion : R ∪ {i₁, i₂, i₃} = largeLeaves x a := Finset.sdiff_union_of_subset htri_sub
        have hsum_large : ∑ z ∈ largeLeaves x a, x z =
            (∑ z ∈ R, x z) + ∑ z ∈ ({i₁, i₂, i₃} : Finset (Fin n)), x z := by
          rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
        have hsum_le : ∑ z ∈ largeLeaves x a, x z ≤ 1 := by
          calc ∑ z ∈ largeLeaves x a, x z
              ≤ ∑ z : Fin n, x z := Finset.sum_le_univ_sum_of_nonneg (fun i => le_of_lt (hx_pos i))
            _ = 1 := hx_sum
        linarith
    exact add_smallMass_lt_low hnc hR_sub hR_lt
  have hsum_split :
      (x i₁ + x i₂ + x i₃) + (∑ z ∈ largeLeaves x a \ {i₁, i₂, i₃}, x z) + smallMass x a = 1 := by
    have hunion : (largeLeaves x a \ {i₁, i₂, i₃}) ∪ {i₁, i₂, i₃} = largeLeaves x a :=
      Finset.sdiff_union_of_subset htri_sub
    have htot := sum_large_add_smallMass x a
    rw [← hunion, Finset.sum_union Finset.sdiff_disjoint,
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hx_sum] at htot
    linarith
  have hi₁_lb : 2 * a + smallMass x a < x i₁ := by linarith
  have hi₂_lb : 2 * a + smallMass x a < x i₂ := by linarith
  have hi₃_lb : 2 * a + smallMass x a < x i₃ := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- In the 4-large-leaf triangle case (`largeLeaves x a = {i₁, i₂, i₃, i₄}` with the three
pairs on `{i₁, i₂, i₃}` below `1/2 - a`), the 4th large leaf `i₄` satisfies
`1/4 + 3 * a / 2 + smallMass x a / 2 < x i₄` and `4 * a < x i₄`. -/
theorem fourth_leaf_gt_four_a {n : ℕ} {x : Fin n → ℝ} {a : ℝ}
    (ha_hi : a < 1 / 10)
    (hx_pos : ∀ i, 0 < x i) (hx_sum : ∑ i, x i = 1)
    (hnc : NoCut x a) {i₁ i₂ i₃ i₄ : Fin n}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (hlarge : largeLeaves x a = {i₁, i₂, i₃, i₄})
    (hp12 : x i₁ + x i₂ < 1 / 2 - a) (hp23 : x i₂ + x i₃ < 1 / 2 - a)
    (hp31 : x i₃ + x i₁ < 1 / 2 - a) :
    1 / 4 + 3 * a / 2 + smallMass x a / 2 < x i₄ ∧ 4 * a < x i₄ := by
  have hi₁ : i₁ ∈ largeLeaves x a := by rw [hlarge]; simp
  have hi₂ : i₂ ∈ largeLeaves x a := by rw [hlarge]; simp
  have hi₃ : i₃ ∈ largeLeaves x a := by rw [hlarge]; simp
  have hp12_T : x i₁ + x i₂ + smallMass x a < 1 / 2 - a := by
    have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆ largeLeaves x a :=
      Finset.insert_subset_iff.mpr ⟨hi₁, Finset.singleton_subset_iff.mpr hi₂⟩
    have h := add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair h12]; exact hp12)
    rwa [Finset.sum_pair h12] at h
  have hp23_T : x i₂ + x i₃ + smallMass x a < 1 / 2 - a := by
    have hsub : ({i₂, i₃} : Finset (Fin n)) ⊆ largeLeaves x a :=
      Finset.insert_subset_iff.mpr ⟨hi₂, Finset.singleton_subset_iff.mpr hi₃⟩
    have h := add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair h23]; exact hp23)
    rwa [Finset.sum_pair h23] at h
  have hp31_T : x i₃ + x i₁ + smallMass x a < 1 / 2 - a := by
    have hsub : ({i₃, i₁} : Finset (Fin n)) ⊆ largeLeaves x a :=
      Finset.insert_subset_iff.mpr ⟨hi₃, Finset.singleton_subset_iff.mpr hi₁⟩
    have h := add_smallMass_lt_low hnc hsub (by rw [Finset.sum_pair h13.symm]; exact hp31)
    rwa [Finset.sum_pair h13.symm] at h
  have hT_nonneg : 0 ≤ smallMass x a :=
    Finset.sum_nonneg (fun j _ => le_of_lt (hx_pos j))
  have htot := sum_large_add_smallMass x a
  rw [hlarge,
    Finset.sum_insert (by simp [h12, h13, h14]),
    Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_pair h34, hx_sum] at htot
  have h4_gt : 1 / 4 + 3 * a / 2 + smallMass x a / 2 < x i₄ := by linarith
  have h4_four : 4 * a < x i₄ := by linarith
  exact ⟨h4_gt, h4_four⟩

end NoCutCombinatorics

/-! ## 2. Exact rational certificates for `04-dense` Table 1–4 and optimal limits (`d → 0+`) -/

section RationalCertificates

/-- Row 1 (`0.520519`): Stadlmann Proposition 1 + Type III (`all t`, `d = 0.0067`). -/
theorem dense_row1_cert :
    let ω : ℚ := 1026 / 100000
    let d : ℚ := 67 / 10000
    let a : ℚ := 10001 / 100000
    let aPlus : ℚ := a + 1 / 10 ^ 6
    let aMinus : ℚ := a - 1 / 10 ^ 6
    (520519 : ℚ) / 10 ^ 6 + 5 / 10 ^ 7 < 1 / 2 + 2 * ω ∧
    1 / 10 < a ∧ aPlus < 1 / 4 ∧
    72 * ω + 24 * d < 1 ∧
    48 * ω + 16 * d + 4 * aPlus < 1 ∧
    64 * ω + 20 * d + 2 * aPlus < 1 ∧
    18 * aMinus > 1 + 56 * ω + 4 * d ∧
    ω < 1 / 12 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Row 2 (`0.523099`): Polymath `D_4` Theorem 2.8 + Type III (`all t`, `d = 0.00035`). -/
theorem dense_row2_cert :
    let ω : ℚ := 1155 / 100000
    let d : ℚ := 35 / 100000
    let a : ℚ := 10001 / 100000
    let aPlus : ℚ := a + 1 / 10 ^ 6
    let aMinus : ℚ := a - 1 / 10 ^ 6
    (523099 : ℚ) / 10 ^ 6 + 5 / 10 ^ 7 < 1 / 2 + 2 * ω ∧
    1 / 10 < a ∧ aPlus < 1 / 4 ∧
    160 * ω / 3 + 16 * d + 34 * aPlus / 9 < 1 ∧
    64 * ω + 18 * d + 2 * aPlus < 1 ∧
    68 * ω + 14 * d < 1 ∧
    18 * aMinus > 1 + 56 * ω + 4 * d ∧
    ω < 1 / 12 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Row 3 (`0.523999`): Polymath `D_4` Theorem 2.8 + Type III + §1 test exclusions (`d = 0.00035`). -/
theorem dense_row3_cert :
    let ω : ℚ := 12 / 1000
    let d : ℚ := 35 / 100000
    let a : ℚ := 935 / 10000
    let aShift : ℚ := a + 1 / 10 ^ 7
    let aPlus : ℚ := a + 1 / 10 ^ 6
    let aMinus : ℚ := a - 1 / 10 ^ 6
    (523999 : ℚ) / 10 ^ 6 + 5 / 10 ^ 7 < 1 / 2 + 2 * ω ∧
    1 / 14 < a ∧ a < 1 / 10 ∧
    1 / 14 < aShift ∧ aShift < 1 / 10 ∧
    160 * ω / 3 + 16 * d + 34 * aPlus / 9 < 1 ∧
    64 * ω + 18 * d + 2 * aPlus < 1 ∧
    68 * ω + 14 * d < 1 ∧
    18 * aMinus > 1 + 56 * ω + 4 * d ∧
    ω < 1 / 12 ∧
    (1 / 2 - 5 * aShift) / 3 < 13 / 1200 ∧
    1 / 2 - 3 * aShift < 2195 / 10000 ∧
    374 / 1000 < 4 * aShift ∧
    1 / 2 - aShift < 4065 / 10000 ∧
    5935 / 10000 < 1 / 2 + aShift ∧
    2 * aShift < 2195 / 10000 ∧
    187 / 1000 < 2 * aShift := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Row 4 (`0.529259`): Type II alone (`0.02925 < 2ω`, `d = 0.00035`). -/
theorem dense_row4_cert :
    let ω : ℚ := 1463 / 100000
    let d : ℚ := 35 / 100000
    let a : ℚ := 2925 / 100000
    (529259 : ℚ) / 10 ^ 6 + 5 / 10 ^ 7 < 1 / 2 + 2 * ω ∧
    a < 2 * ω ∧
    68 * ω + 14 * d < 1 ∧
    ω < 1 / 12 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact optimal limit ceilings as `d → 0+` (`04-dense` §3):
1. Stadlmann all-`t`: `21/40` (`ω = 1/80`, `a = 1/10`)
2. Polymath `D_4` all-`t`: `157/300` (`ω = 7/600`, `a = 1/10`)
3. Stadlmann 3-case: `83/158` (`ω = 1/79`, `a = 15/158`)
4. Polymath `D_4` 3-case: `691/1318` (`ω = 8/659`, `a = 123/1318`)
5. Type II divisor: `9/17` (`ω = 1/68`). -/
theorem optimal_ceilings_d_zero_cert :
    -- 1. Stadlmann all-t: 21/40
    (let ω : ℚ := 1 / 80
     let a : ℚ := 1 / 10
     1 / 2 + 2 * ω = 21 / 40 ∧
     72 * ω < 1 ∧ 48 * ω + 4 * a = 1 ∧ 64 * ω + 2 * a = 1 ∧
     1 + 56 * ω < 18 * a ∧ ω < 1 / 12) ∧
    -- 2. Polymath D_4 all-t: 157/300
    (let ω : ℚ := 7 / 600
     let a : ℚ := 1 / 10
     1 / 2 + 2 * ω = 157 / 300 ∧
     160 * ω / 3 + 34 * a / 9 = 1 ∧ 64 * ω + 2 * a < 1 ∧ 68 * ω < 1 ∧
     1 + 56 * ω < 18 * a ∧ ω < 1 / 12) ∧
    -- 3. Stadlmann 3-case: 83/158
    (let ω : ℚ := 1 / 79
     let a : ℚ := 15 / 158
     1 / 2 + 2 * ω = 83 / 158 ∧
     1 / 14 < a ∧ a < 1 / 10 ∧
     72 * ω < 1 ∧ 48 * ω + 4 * a < 1 ∧ 64 * ω + 2 * a = 1 ∧
     18 * a = 1 + 56 * ω ∧ ω < 1 / 12) ∧
    -- 4. Polymath D_4 3-case: 691/1318
    (let ω : ℚ := 8 / 659
     let a : ℚ := 123 / 1318
     1 / 2 + 2 * ω = 691 / 1318 ∧
     1 / 14 < a ∧ a < 1 / 10 ∧
     160 * ω / 3 + 34 * a / 9 = 1 ∧ 64 * ω + 2 * a < 1 ∧ 68 * ω < 1 ∧
     18 * a = 1 + 56 * ω ∧ ω < 1 / 12) ∧
    -- 5. Type II divisor: 9/17
    (let ω : ℚ := 1 / 68
     1 / 2 + 2 * ω = 9 / 17 ∧ 68 * ω = 1 ∧ ω < 1 / 12) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- Strict optimality (upper bound) of the 5 `d = 0` limits over `ℚ`. -/
theorem optimal_ceilings_upper_bounds :
    (∀ ω a : ℚ, 48 * ω + 4 * a < 1 → 1 / 10 ≤ a → 1 / 2 + 2 * ω < 21 / 40) ∧
    (∀ ω a : ℚ, 160 * ω / 3 + 34 * a / 9 < 1 → 1 / 10 ≤ a → 1 / 2 + 2 * ω < 157 / 300) ∧
    (∀ ω a : ℚ, 64 * ω + 2 * a < 1 → 1 + 56 * ω < 18 * a → 1 / 2 + 2 * ω < 83 / 158) ∧
    (∀ ω a : ℚ, 160 * ω / 3 + 34 * a / 9 < 1 → 1 + 56 * ω < 18 * a →
      1 / 2 + 2 * ω < 691 / 1318) ∧
    (∀ ω : ℚ, 68 * ω < 1 → 1 / 2 + 2 * ω < 9 / 17) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω a h1 h2; linarith
  · intro ω a h1 h2; linarith
  · intro ω a h1 h2; linarith
  · intro ω a h1 h2; linarith
  · intro ω h1; linarith

/-- Ordering between the 4 table ceilings and the 5 optimal `d → 0+` limits. -/
theorem dense_ceilings_monotone_order :
    (520519 : ℚ) / 10 ^ 6 < 523099 / 10 ^ 6 ∧
    (523099 : ℚ) / 10 ^ 6 < 157 / 300 ∧
    (157 : ℚ) / 300 < 523999 / 10 ^ 6 ∧
    (523999 : ℚ) / 10 ^ 6 < 691 / 1318 ∧
    (691 : ℚ) / 1318 < 21 / 40 ∧
    (21 : ℚ) / 40 < 83 / 158 ∧
    (83 : ℚ) / 158 < 529259 / 10 ^ 6 ∧
    (529259 : ℚ) / 10 ^ 6 < 9 / 17 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Equivalence between `a < A₄` (`04-dense` §3 extension) and Polymath `D_4` Type I inequalities. -/
theorem extension_A4_iff_polymath (ω d₄ a : ℚ) :
    a < min ((9 - 480 * ω - 144 * d₄) / 34) ((1 - 64 * ω - 18 * d₄) / 2) ↔
      160 * ω / 3 + 16 * d₄ + 34 * a / 9 < 1 ∧ 64 * ω + 18 * d₄ + 2 * a < 1 := by
  rw [lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

end RationalCertificates

#print axioms leaf_lt_low
#print axioms add_small_preserves_low
#print axioms at_least_three_large
#print axioms exact_three_large_of_a_gt_tenth
#print axioms at_most_five_large_of_a_gt_one_fourteenth
#print axioms triangle_small_mass_bound
#print axioms fourth_leaf_gt_four_a
#print axioms dense_row1_cert
#print axioms dense_row2_cert
#print axioms dense_row3_cert
#print axioms dense_row4_cert
#print axioms optimal_ceilings_d_zero_cert
#print axioms optimal_ceilings_upper_bounds
#print axioms dense_ceilings_monotone_order
#print axioms extension_A4_iff_polymath

end TwinPrimes.BoundedGapSieve.K11DenseElimination
