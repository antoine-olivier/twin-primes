import Mathlib

/-!
# Sharp Optimal Triple Constant `c = 1/2` in the Ford–Maynard §8.5 Sieve Family

Formalizes (zero `sorry`, zero `native_decide`, standard axioms only) the sharp upper bound
`F_c(x) = 1 - s + b₂ + c · b₃ ≤ 1_{k = 2 ∧ ∀ i, h < x i}` with exact greatest constant
`c = 1/2` for all continuous profiles `x : Fin k → ℝ` (`k ≥ 2`, `x i > v = 16623/100000`,
`∑ x i = 1`, `h = 1/2 - 2ε`, `0 < ε < 1/2500`, `t = (1 - v)/2`), strictly improving the
`g = -1` triple choice of Ford–Maynard (arXiv:2407.14368, §8.5 eq. (8.5)), together with
the extremal witness `(208, 208, 208, 208, 208, 210) / 1250` and the finite reduction
inequality (`finite_reduction_ineq`, `finite_reduction_ineq_of_prime_free_Z`).

@domain SignedSumReduction
@role fm-optimal-triple-constant
@status verified
@requires Mathlib
@provides vParam, hParam, tParam, countSmall, countBandPairs, countSmallTriples, objF, rhsInd, fm_optimal_triple_le, fm_strict_optimality, fm_corrupted_501_1000_rejected, fm_is_greatest_constant, finite_reduction_ineq, finite_reduction_ineq_of_prime_free_Z
@combines-with SignedSum, Lambda2, PublishedInstances
-/

open scoped BigOperators

namespace FmOptimalTriple

/-- Threshold parameter `v = 16623 / 100000` from Ford–Maynard (2407.14368, §8). -/
noncomputable def vParam : ℝ := 16623 / 100000

/-- Upper cutoff `h(ε) = 1/2 - 2ε`. -/
noncomputable def hParam (ε : ℝ) : ℝ := 1 / 2 - 2 * ε

/-- Pair lower cutoff `t = (1 - v) / 2`. -/
noncomputable def tParam : ℝ := (1 - vParam) / 2

private lemma vParam_pos : 0 < vParam := by
  unfold vParam; norm_num

/-- Number of factors `x i ≤ h`. -/
noncomputable def countSmall {k : ℕ} (x : Fin k → ℝ) (h : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin k => x i ≤ h).card

/-- Number of ordered pairs `i < j` with `t < x i + x j < h`. -/
noncomputable def countBandPairs {k : ℕ} (x : Fin k → ℝ) (t h : ℝ) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k =>
    p.1 < p.2 ∧ t < x p.1 + x p.2 ∧ x p.1 + x p.2 < h).card

/-- Number of ordered triples `i < j < l` with `x i + x j + x l < h`. -/
noncomputable def countSmallTriples {k : ℕ} (x : Fin k → ℝ) (h : ℝ) : ℕ :=
  (Finset.univ.filter fun q : Fin k × Fin k × Fin k =>
    q.1 < q.2.1 ∧ q.2.1 < q.2.2 ∧ x q.1 + x q.2.1 + x q.2.2 < h).card

/-- The objective `F_c(x) = 1 - s + b₂ + c * b₃`. -/
noncomputable def objF {k : ℕ} (x : Fin k → ℝ) (ε c : ℝ) : ℝ :=
  1 - (countSmall x (hParam ε) : ℝ)
    + (countBandPairs x tParam (hParam ε) : ℝ)
    + c * (countSmallTriples x (hParam ε) : ℝ)

/-- Right-hand side indicator `1_{k = 2 ∧ ∀ i, h < x i}`. -/
noncomputable def rhsInd {k : ℕ} (x : Fin k → ℝ) (ε : ℝ) : ℝ :=
  if k = 2 ∧ ∀ i : Fin k, hParam ε < x i then 1 else 0

private lemma countSmall_comp_perm {k : ℕ} (x : Fin k → ℝ) (h : ℝ) (σ : Equiv.Perm (Fin k)) :
    countSmall (x ∘ σ) h = countSmall x h := by
  unfold countSmall
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simpa [Function.comp] using hi
  · intro i₁ _ i₂ _ heq
    exact σ.injective heq
  · intro j hj
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simpa [Function.comp] using hj

private lemma countBandPairs_eq_powerset {k : ℕ} (x : Fin k → ℝ) (t h : ℝ) :
    countBandPairs x t h =
      ((Finset.univ.powersetCard 2).filter fun S =>
        t < ∑ i ∈ S, x i ∧ ∑ i ∈ S, x i < h).card := by
  unfold countBandPairs
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin k))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨h12, hlt1, hlt2⟩
    have hne : p.1 ≠ p.2 := ne_of_lt h12
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨Finset.card_pair hne, ?_⟩
    rw [Finset.sum_pair hne]
    exact ⟨hlt1, hlt2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
    have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases p₁ with ⟨a, b⟩
    rcases p₂ with ⟨c, d⟩
    simp only at hp₁ hp₂ h1 h2 ⊢
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd hp₁.1 (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans hp₁.1 hp₂.1) (lt_irrefl _)
    · exact absurd hp₁.1 (lt_irrefl _)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    rcases hS with ⟨hcard, hsum⟩
    rw [Finset.card_eq_two] at hcard
    rcases hcard with ⟨a, b, hne, rfl⟩
    rw [Finset.sum_pair hne] at hsum
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hab, hsum.1, hsum.2⟩
    · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [add_comm (x b) (x a)]
      exact ⟨hba, hsum.1, hsum.2⟩

private lemma countSmallTriples_eq_powerset {k : ℕ} (x : Fin k → ℝ) (h : ℝ) :
    countSmallTriples x h =
      ((Finset.univ.powersetCard 3).filter fun S => ∑ i ∈ S, x i < h).card := by
  unfold countSmallTriples
  refine Finset.card_bij (fun q _ => ({q.1, q.2.1, q.2.2} : Finset (Fin k))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨h12, h23, hlt⟩
    have h13 : q.1 < q.2.2 := lt_trans h12 h23
    have hne12 : q.1 ≠ q.2.1 := ne_of_lt h12
    have hne13 : q.1 ≠ q.2.2 := ne_of_lt h13
    have hne23 : q.2.1 ≠ q.2.2 := ne_of_lt h23
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
      simp [hne12, hne13]
    · rw [Finset.sum_insert, Finset.sum_pair hne23]
      · linarith
      · simp [hne12, hne13]
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
    rcases q₁ with ⟨a, b, c⟩
    rcases q₂ with ⟨d, e, f⟩
    have hmem : ∀ z : Fin k, z ∈ ({a, b, c} : Finset (Fin k)) ↔ z ∈ ({d, e, f} : Finset (Fin k)) := by
      intro z; rw [heq]
    have ha : a = d ∨ a = e ∨ a = f := by simpa using (hmem a).1 (by simp)
    have hb : b = d ∨ b = e ∨ b = f := by simpa using (hmem b).1 (by simp)
    have hc : c = d ∨ c = e ∨ c = f := by simpa using (hmem c).1 (by simp)
    have hd : d = a ∨ d = b ∨ d = c := by simpa using (hmem d).2 (by simp)
    have hf : f = a ∨ f = b ∨ f = c := by simpa using (hmem f).2 (by simp)
    have had : a = d := by
      apply le_antisymm
      · rcases hd with rfl | rfl | rfl
        · exact le_rfl
        · exact le_of_lt hq₁.1
        · exact le_of_lt (lt_trans hq₁.1 hq₁.2.1)
      · rcases ha with rfl | rfl | rfl
        · exact le_rfl
        · exact le_of_lt hq₂.1
        · exact le_of_lt (lt_trans hq₂.1 hq₂.2.1)
    have hcf : c = f := by
      apply le_antisymm
      · rcases hc with rfl | rfl | rfl
        · exact le_of_lt (lt_trans hq₂.1 hq₂.2.1)
        · exact le_of_lt hq₂.2.1
        · exact le_rfl
      · rcases hf with rfl | rfl | rfl
        · exact le_of_lt (lt_trans hq₁.1 hq₁.2.1)
        · exact le_of_lt hq₁.2.1
        · exact le_rfl
    have hbe : b = e := by
      rcases hb with rfl | rfl | rfl
      · exact absurd (had ▸ hq₁.1) (lt_irrefl _)
      · rfl
      · exact absurd (hcf ▸ hq₁.2.1) (lt_irrefl _)
    simp [had, hbe, hcf]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    rcases hS with ⟨hcard, hsum⟩
    rw [Finset.card_eq_three] at hcard
    rcases hcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hsum' : x a + x b + x c < h := by
      rw [Finset.sum_insert, Finset.sum_pair hbc] at hsum
      · linarith
      · simp [hab, hac]
    have htriple : ∃ u v w : Fin k, u < v ∧ v < w ∧
        ({u, v, w} : Finset (Fin k)) = {a, b, c} ∧ x u + x v + x w < h := by
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac with h3 | h3
      · exact ⟨a, b, c, h1, h2, rfl, by linarith⟩
      · exact absurd (lt_trans h1 h2) (not_lt.mpr (le_of_lt h3))
      · exact ⟨a, c, b, h3, h2, by ext z; simp; tauto, by linarith⟩
      · exact ⟨c, a, b, h3, h1, by ext z; simp; tauto, by linarith⟩
      · exact ⟨b, a, c, h1, h3, by ext z; simp; tauto, by linarith⟩
      · exact ⟨b, c, a, h2, h3, by ext z; simp; tauto, by linarith⟩
      · exact absurd (lt_trans h2 h1) (not_lt.mpr (le_of_lt h3))
      · exact ⟨c, b, a, h2, h1, by ext z; simp; tauto, by linarith⟩
    rcases htriple with ⟨u, v, w, huv, hvw, hset, hlt⟩
    refine ⟨(u, v, w), ?_, hset⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨huv, hvw, hlt⟩

private lemma countBandPairs_comp_perm {k : ℕ} (x : Fin k → ℝ) (t h : ℝ)
    (σ : Equiv.Perm (Fin k)) :
    countBandPairs (x ∘ σ) t h = countBandPairs x t h := by
  rw [countBandPairs_eq_powerset, countBandPairs_eq_powerset]
  refine Finset.card_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    refine ⟨by simpa using hS.1, ?_⟩
    have hsum : ∑ i ∈ S.map σ.toEmbedding, x i = ∑ i ∈ S, (x ∘ σ) i := by
      simp [Finset.sum_map, Function.comp]
    rw [hsum]; exact hS.2
  · intro S₁ _ S₂ _ heq
    exact Finset.map_injective σ.toEmbedding heq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨by simpa using hT.1, ?_⟩
      have hsum : ∑ i ∈ T.map σ.symm.toEmbedding, (x ∘ σ) i = ∑ i ∈ T, x i := by
        simp [Finset.sum_map, Function.comp]
      rw [hsum]; exact hT.2
    · ext z
      simp

private lemma countSmallTriples_comp_perm {k : ℕ} (x : Fin k → ℝ) (h : ℝ)
    (σ : Equiv.Perm (Fin k)) :
    countSmallTriples (x ∘ σ) h = countSmallTriples x h := by
  rw [countSmallTriples_eq_powerset, countSmallTriples_eq_powerset]
  refine Finset.card_bij (fun S _ => S.map σ.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    refine ⟨by simpa using hS.1, ?_⟩
    have hsum : ∑ i ∈ S.map σ.toEmbedding, x i = ∑ i ∈ S, (x ∘ σ) i := by
      simp [Finset.sum_map, Function.comp]
    rw [hsum]; exact hS.2
  · intro S₁ _ S₂ _ heq
    exact Finset.map_injective σ.toEmbedding heq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨by simpa using hT.1, ?_⟩
      have hsum : ∑ i ∈ T.map σ.symm.toEmbedding, (x ∘ σ) i = ∑ i ∈ T, x i := by
        simp [Finset.sum_map, Function.comp]
      rw [hsum]; exact hT.2
    · ext z
      simp

/-- Complementary subset bound: if `m + m = k`, at most `Nat.choose k m / 2` subsets of size `m`
can have sum `< h` when `h < 1/2` and total sum is `1`. -/
private lemma card_small_subsets_le_half {k m : ℕ} (x : Fin k → ℝ) (h : ℝ)
    (hh : h < 1 / 2) (hsum : ∑ i : Fin k, x i = 1) (hm : m + m = k) :
    2 * ((Finset.univ.powersetCard m).filter fun S => ∑ i ∈ S, x i < h).card ≤
      Nat.choose k m := by
  let A := (Finset.univ.powersetCard m).filter fun S => ∑ i ∈ S, x i < h
  let B := A.image (fun S => Sᶜ)
  have hB_sub : B ⊆ Finset.univ.powersetCard m := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_compl, Fintype.card_fin, hS.1]
    omega
  have hA_sub : A ⊆ Finset.univ.powersetCard m := Finset.filter_subset _ _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    rcases Finset.mem_image.mp hSB with ⟨T, hTA, hcomp⟩
    simp only [A, Finset.mem_filter] at hSA hTA
    have hsplit : ∑ i ∈ T, x i + ∑ i ∈ Tᶜ, x i = 1 := by
      rw [Finset.sum_add_sum_compl]
      exact hsum
    rw [hcomp] at hsplit
    linarith
  have hcardB : B.card = A.card := by
    exact Finset.card_image_of_injective A compl_injective
  have hunion : (A ∪ B).card ≤ ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
    exact Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcardB, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at hunion
  change 2 * A.card ≤ Nat.choose k m
  omega

/-- For `k ≥ 3`, at most one coordinate can exceed `h`. -/
private lemma at_most_one_gt_h_of_ge3 {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ) (ε : ℝ)
    (hε2 : ε < 1 / 2500)
    (hv : ∀ i : Fin k, vParam < x i) (hsum : ∑ i : Fin k, x i = 1)
    {i j : Fin k} (hi : hParam ε < x i) (hj : hParam ε < x j) :
    i = j := by
  by_contra hne
  have hcard_lt : ({i, j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  have hsub : ({i, j, m} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
  have hnn : ∀ r ∈ (Finset.univ : Finset (Fin k)), r ∉ ({i, j, m} : Finset (Fin k)) → 0 ≤ x r := by
    intro r _ _
    linarith [hv r, vParam_pos]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  rw [Finset.sum_insert (by simp [hne, Ne.symm hm.1]), Finset.sum_pair (Ne.symm hm.2)] at hle
  have hvm := hv m
  unfold hParam at hi hj
  unfold vParam at hvm
  linarith

/-- Any coordinate in a profile of length `k ≥ 5` is strictly below `h`. -/
private lemma all_le_h_of_ge5 {k : ℕ} (hk : 5 ≤ k) (x : Fin k → ℝ) (ε : ℝ)
    (hε2 : ε < 1 / 2500)
    (hv : ∀ i : Fin k, vParam < x i) (hsum : ∑ i : Fin k, x i = 1)
    (i : Fin k) : x i ≤ hParam ε := by
  have hrest : ∑ j ∈ (Finset.univ.erase i), vParam < ∑ j ∈ (Finset.univ.erase i), x j := by
    apply Finset.sum_lt_sum_of_nonempty
    · rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hcard := congr_arg Finset.card hempty
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
      simp at hcard
      omega
    · intro j _; exact hv j
  have hcard : (Finset.univ.erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hrest
  have hsplit : x i + ∑ j ∈ Finset.univ.erase i, x j = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  have hk_cast : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ k - 1 by omega)
  unfold hParam vParam at *
  nlinarith

/-- No profile exists with `k ≥ 7`. -/
private lemma no_profile_ge7 {k : ℕ} (hk : 7 ≤ k) (x : Fin k → ℝ)
    (hv : ∀ i : Fin k, vParam < x i) (hsum : ∑ i : Fin k, x i = 1) : False := by
  have hlt : ∑ i : Fin k, vParam < ∑ i : Fin k, x i := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    · intro i _; exact hv i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at hlt
  have hk_cast : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  unfold vParam at hlt
  nlinarith

private lemma case_k2 (x : Fin 2 → ℝ) (ε : ℝ)
    (hε1 : 0 < ε) (hε2 : ε < 1 / 2500)
    (_hv : ∀ i : Fin 2, vParam < x i) (hsum : ∑ i : Fin 2, x i = 1) :
    objF x ε (1 / 2) ≤ rhsInd x ε := by
  have hb2 : countBandPairs x tParam (hParam ε) = 0 := by
    rw [countBandPairs_eq_powerset]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hSeq : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hS.2, Fintype.card_fin]
    subst hSeq
    intro hcond
    rw [hsum] at hcond
    unfold hParam at hcond
    linarith
  have hb3 : countSmallTriples x (hParam ε) = 0 := by
    rw [countSmallTriples_eq_powerset]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hle := Finset.card_le_univ S
    rw [hS.2, Fintype.card_fin] at hle
    omega
  unfold objF rhsInd
  rw [hb2, hb3]
  simp only [Nat.cast_zero, mul_zero, add_zero, true_and]
  by_cases hall : ∀ i : Fin 2, hParam ε < x i
  · rw [ite_eq_left hall]
    have hs0 : countSmall x (hParam ε) = 0 := by
      unfold countSmall
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact not_le.mpr (hall i)
    rw [hs0]; norm_num
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hs1 : 1 ≤ countSmall x (hParam ε) := by
      unfold countSmall
      exact Finset.one_le_card.mpr ⟨i₀, by simp [hi₀]⟩
    have hs1' : (1 : ℝ) ≤ (countSmall x (hParam ε) : ℝ) := by exact_mod_cast hs1
    linarith

private lemma case_k3 (x : Fin 3 → ℝ) (ε : ℝ)
    (hε1 : 0 < ε) (hε2 : ε < 1 / 2500)
    (hv : ∀ i : Fin 3, vParam < x i) (hsum : ∑ i : Fin 3, x i = 1) :
    objF x ε (1 / 2) ≤ rhsInd x ε := by
  have hb3 : countSmallTriples x (hParam ε) = 0 := by
    rw [countSmallTriples_eq_powerset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hSeq : S = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [hS.2, Fintype.card_fin]
    subst hSeq; rw [hsum]; unfold hParam; linarith
  have hsum3 : x 0 + x 1 + x 2 = 1 := by
    simpa [Fin.sum_univ_three] using hsum
  unfold objF rhsInd
  rw [hb3]
  have hne2 : ¬ (3 = 2 ∧ ∀ i : Fin 3, hParam ε < x i) := by omega
  rw [ite_eq_right hne2]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  by_cases hex : ∃ i : Fin 3, hParam ε < x i
  · obtain ⟨m, hm⟩ := hex
    have hother : ∀ j : Fin 3, j ≠ m → x j ≤ hParam ε := by
      intro j hjm
      by_contra hgt
      push Not at hgt
      exact hjm (at_most_one_gt_h_of_ge3 (by omega) x ε hε2 hv hsum hgt hm)
    have hs : countSmall x (hParam ε) = 2 := by
      unfold countSmall
      have hset : (Finset.univ.filter fun i : Fin 3 => x i ≤ hParam ε) = Finset.univ.erase m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hj hjm; subst hjm; linarith
        · exact hother j
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    have hb2 : countBandPairs x tParam (hParam ε) ≤ 1 := by
      rw [countBandPairs_eq_powerset]
      have hsub : ((Finset.univ.powersetCard 2).filter fun S =>
          tParam < ∑ i ∈ S, x i ∧ ∑ i ∈ S, x i < hParam ε) ⊆ {Finset.univ.erase m} := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        rw [Finset.mem_singleton]
        have hnotm : m ∉ S := by
          intro hmem
          have hle : x m ≤ ∑ i ∈ S, x i := by
            apply Finset.single_le_sum
            · intro i _; have := hv i; unfold vParam at this; linarith
            · exact hmem
          linarith [hS.2.2]
        apply Finset.eq_of_subset_of_card_le
        · intro j hj
          exact Finset.mem_erase.mpr ⟨fun h => hnotm (h ▸ hj), Finset.mem_univ j⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin, hS.1]
      calc _ ≤ ({Finset.univ.erase m} : Finset (Finset (Fin 3))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    rw [hs]
    have hb2' : (countBandPairs x tParam (hParam ε) : ℝ) ≤ 1 := by exact_mod_cast hb2
    norm_num; linarith
  · push Not at hex
    have hs : countSmall x (hParam ε) = 3 := by
      unfold countSmall
      have hset : (Finset.univ.filter fun i : Fin 3 => x i ≤ hParam ε) = Finset.univ := by
        ext i; simp [hex i]
      rw [hset, Finset.card_univ, Fintype.card_fin]
    have hb2 : countBandPairs x tParam (hParam ε) ≤ 1 := by
      rw [countBandPairs_eq_powerset]
      by_contra hgt
      push Not at hgt
      have hge2 : 1 < ((Finset.univ.powersetCard 2).filter fun S =>
          tParam < ∑ i ∈ S, x i ∧ ∑ i ∈ S, x i < hParam ε).card := by omega
      obtain ⟨S, hS, T, hT, hne⟩ := Finset.one_lt_card.mp hge2
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS hT
      have hSc_card : Sᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hS.1]
      have hTc_card : Tᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hT.1]
      rw [Finset.card_eq_one] at hSc_card hTc_card
      obtain ⟨a, ha⟩ := hSc_card
      obtain ⟨b, hb⟩ := hTc_card
      have hab : a ≠ b := by
        intro heq; apply hne
        have : Sᶜ = Tᶜ := by rw [ha, hb, heq]
        exact compl_injective this
      have hSa : ∑ i ∈ S, x i = 1 - x a := by
        have := Finset.sum_add_sum_compl S x
        rw [hsum, ha, Finset.sum_singleton] at this; linarith
      have hTb : ∑ i ∈ T, x i = 1 - x b := by
        have := Finset.sum_add_sum_compl T x
        rw [hsum, hb, Finset.sum_singleton] at this; linarith
      have hpair : x a + x b ≤ 1 := by
        have hsub : ({a, b} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := x) hsub fun r _ _ =>
          le_of_lt (lt_trans vParam_pos (hv r))
        rw [Finset.sum_pair hab, hsum] at hle; exact hle
      unfold hParam at hS hT
      linarith [hS.2.2, hT.2.2]
    rw [hs]
    have hb2' : (countBandPairs x tParam (hParam ε) : ℝ) ≤ 1 := by exact_mod_cast hb2
    norm_num; linarith

private lemma case_k4 (x : Fin 4 → ℝ) (ε : ℝ)
    (hε1 : 0 < ε) (hε2 : ε < 1 / 2500)
    (hv : ∀ i : Fin 4, vParam < x i) (hsum : ∑ i : Fin 4, x i = 1) :
    objF x ε (1 / 2) ≤ rhsInd x ε := by
  unfold objF rhsInd
  have hne2 : ¬ (4 = 2 ∧ ∀ i : Fin 4, hParam ε < x i) := by omega
  rw [ite_eq_right hne2]
  by_cases hex : ∃ i : Fin 4, hParam ε < x i
  · obtain ⟨m, hm⟩ := hex
    have hother : ∀ j : Fin 4, j ≠ m → x j ≤ hParam ε := by
      intro j hjm
      by_contra hgt; push Not at hgt
      exact hjm (at_most_one_gt_h_of_ge3 (by omega) x ε hε2 hv hsum hgt hm)
    have hs : countSmall x (hParam ε) = 3 := by
      unfold countSmall
      have hset : (Finset.univ.filter fun i : Fin 4 => x i ≤ hParam ε) = Finset.univ.erase m := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun hj h => by subst h; linarith, hother j⟩
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    have hb2 : countBandPairs x tParam (hParam ε) = 0 := by
      rw [countBandPairs_eq_powerset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      intro hcond
      by_cases hmS : m ∈ S
      · have hle : x m ≤ ∑ i ∈ S, x i :=
          Finset.single_le_sum (fun i _ => by have := hv i; unfold vParam at this; linarith) hmS
        linarith [hcond.2]
      · have hSc_card : (Sᶜ.erase m).card = 1 := by
          have hmSc : m ∈ Sᶜ := Finset.mem_compl.mpr hmS
          rw [Finset.card_erase_of_mem hmSc, Finset.card_compl, Fintype.card_fin, hS.2]
        rw [Finset.card_eq_one] at hSc_card
        obtain ⟨l, hl⟩ := hSc_card
        have hmSc : m ∈ Sᶜ := Finset.mem_compl.mpr hmS
        have hSc_eq : Sᶜ = insert m {l} := by
          rw [← hl, Finset.insert_erase hmSc]
        have hml : m ≠ l := by
          intro heq
          have : m ∈ Sᶜ.erase m := hl ▸ heq ▸ Finset.mem_singleton_self m
          exact (Finset.mem_erase.mp this).1 rfl
        have hsplit := Finset.sum_add_sum_compl S x
        rw [hsum, hSc_eq, Finset.sum_insert (by simp [hml]), Finset.sum_singleton] at hsplit
        have hvl := hv l
        unfold hParam tParam vParam at *
        linarith [hcond.1]
    have hb3 : countSmallTriples x (hParam ε) ≤ 1 := by
      rw [countSmallTriples_eq_powerset]
      have hsub : ((Finset.univ.powersetCard 3).filter fun S => ∑ i ∈ S, x i < hParam ε) ⊆
          {Finset.univ.erase m} := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        rw [Finset.mem_singleton]
        have hnotm : m ∉ S := by
          intro hmem
          have hle : x m ≤ ∑ i ∈ S, x i :=
            Finset.single_le_sum (fun i _ => by have := hv i; unfold vParam at this; linarith) hmem
          linarith [hS.2]
        apply Finset.eq_of_subset_of_card_le
        · intro j hj; exact Finset.mem_erase.mpr ⟨fun h => hnotm (h ▸ hj), Finset.mem_univ j⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin, hS.1]
      calc _ ≤ ({Finset.univ.erase m} : Finset (Finset (Fin 4))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    rw [hs, hb2]
    have hb3' : (countSmallTriples x (hParam ε) : ℝ) ≤ 1 := by exact_mod_cast hb3
    norm_num; linarith
  · push Not at hex
    have hs : countSmall x (hParam ε) = 4 := by
      unfold countSmall
      have hset : (Finset.univ.filter fun i : Fin 4 => x i ≤ hParam ε) = Finset.univ := by
        ext i; simp [hex i]
      rw [hset, Finset.card_univ, Fintype.card_fin]
    have hb3 : countSmallTriples x (hParam ε) = 0 := by
      rw [countSmallTriples_eq_powerset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      intro hlt
      have hSc_card : Sᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hS.2]
      rw [Finset.card_eq_one] at hSc_card
      obtain ⟨m, hm⟩ := hSc_card
      have hsplit := Finset.sum_add_sum_compl S x
      rw [hsum, hm, Finset.sum_singleton] at hsplit
      have hxm := hex m
      unfold hParam at hlt hxm
      linarith
    have hb2 : countBandPairs x tParam (hParam ε) ≤ 3 := by
      rw [countBandPairs_eq_powerset]
      have hle_sub : ((Finset.univ.powersetCard 2).filter fun S =>
          tParam < ∑ i ∈ S, x i ∧ ∑ i ∈ S, x i < hParam ε).card ≤
          ((Finset.univ.powersetCard 2).filter fun S => ∑ i ∈ S, x i < hParam ε).card := by
        apply Finset.card_le_card
        intro S hS
        simp only [Finset.mem_filter] at hS ⊢
        exact ⟨hS.1, hS.2.2⟩
      have hhalf := card_small_subsets_le_half (k := 4) (m := 2) x (hParam ε)
        (by unfold hParam; linarith) hsum (by norm_num)
      have hch : Nat.choose 4 2 = 6 := by decide
      rw [hch] at hhalf
      omega
    rw [hs, hb3]
    have hb2' : (countBandPairs x tParam (hParam ε) : ℝ) ≤ 3 := by exact_mod_cast hb2
    norm_num; linarith

/-- Key counting lemma for sorted 5-tuples: at least 6 pairs have sum `≤ t`. -/
private lemma sorted5_at_least_6_small_pairs (y : Fin 5 → ℝ)
    (hmono : Monotone y) (hv : ∀ i : Fin 5, vParam < y i)
    (hsum : ∑ i : Fin 5, y i = 1) :
    6 ≤ ((Finset.univ.powersetCard 2).filter fun S => ∑ i ∈ S, y i ≤ tParam).card := by
  have hsum5 : y 0 + y 1 + y 2 + y 3 + y 4 = 1 := by
    have : ∑ i : Fin 5, y i = y 0 + y 1 + y 2 + y 3 + y 4 := by
      rw [Fin.sum_univ_five]
    linarith
  have hsplit : (y 2 + y 3) + (y 1 + y 4) < 2 * tParam := by
    have h0 := hv 0
    unfold tParam vParam at *
    linarith
  by_cases hcase : y 2 + y 3 ≤ tParam
  · -- All 6 pairs inside `{0, 1, 2, 3}` satisfy `sum ≤ y 2 + y 3 ≤ tParam`.
    let T : Finset (Finset (Fin 5)) :=
      { {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3} }
    have hT_sub : T ⊆ (Finset.univ.powersetCard 2).filter fun S => ∑ i ∈ S, y i ≤ tParam := by
      intro S hS
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (0:Fin 5) ≤ 2 by decide), hmono (show (1:Fin 5) ≤ 3 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (0:Fin 5) ≤ 2 by decide), hmono (show (2:Fin 5) ≤ 3 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (0:Fin 5) ≤ 2 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (1:Fin 5) ≤ 2 by decide), hmono (show (2:Fin 5) ≤ 3 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (1:Fin 5) ≤ 2 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith⟩
    have hT_card : T.card = 6 := by decide
    calc 6 = T.card := hT_card.symm
      _ ≤ _ := Finset.card_le_card hT_sub
  · -- Otherwise `y 1 + y 4 ≤ tParam`, so all 7 pairs touching `0` or `1` satisfy `sum ≤ tParam`.
    have h14 : y 1 + y 4 ≤ tParam := by linarith
    let T : Finset (Finset (Fin 5)) :=
      { {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4} }
    have hT_sub : T ⊆ (Finset.univ.powersetCard 2).filter fun S => ∑ i ∈ S, y i ≤ tParam := by
      intro S hS
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (0:Fin 5) ≤ 1 by decide), hmono (show (1:Fin 5) ≤ 4 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (0:Fin 5) ≤ 1 by decide), hmono (show (2:Fin 5) ≤ 4 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (0:Fin 5) ≤ 1 by decide), hmono (show (3:Fin 5) ≤ 4 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (0:Fin 5) ≤ 1 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (2:Fin 5) ≤ 4 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith [hmono (show (3:Fin 5) ≤ 4 by decide)]⟩
      · exact ⟨by decide, by rw [Finset.sum_pair (by decide)]; linarith⟩
    have hT_card : T.card = 7 := by decide
    have hle := Finset.card_le_card hT_sub
    omega

private lemma case_k5 (x : Fin 5 → ℝ) (ε : ℝ)
    (hε1 : 0 < ε) (hε2 : ε < 1 / 2500)
    (hv : ∀ i : Fin 5, vParam < x i) (hsum : ∑ i : Fin 5, x i = 1) :
    objF x ε (1 / 2) ≤ rhsInd x ε := by
  have hall := all_le_h_of_ge5 (by omega) x ε hε2 hv hsum
  have hs : countSmall x (hParam ε) = 5 := by
    unfold countSmall
    have hset : (Finset.univ.filter fun i : Fin 5 => x i ≤ hParam ε) = Finset.univ := by
      ext i; simp [hall i]
    rw [hset, Finset.card_univ, Fintype.card_fin]
  -- Sort `x` via permutation `σ = Tuple.sort x`.
  let σ : Equiv.Perm (Fin 5) := Tuple.sort x
  let y : Fin 5 → ℝ := x ∘ σ
  have hmono : Monotone y := Tuple.monotone_sort x
  have hvy : ∀ i : Fin 5, vParam < y i := fun i => hv (σ i)
  have hsumy : ∑ i : Fin 5, y i = 1 := by
    simpa [y, Function.comp] using (Equiv.sum_comp σ x).trans hsum
  have h6 := sorted5_at_least_6_small_pairs y hmono hvy hsumy
  let P_all := Finset.univ.powersetCard 2 (α := Fin 5)
  let P_le := P_all.filter fun S => ∑ i ∈ S, y i ≤ tParam
  let P_b2 := P_all.filter fun S => tParam < ∑ i ∈ S, y i ∧ ∑ i ∈ S, y i < hParam ε
  let P_b3 := ((Finset.univ.powersetCard 3).filter fun T => ∑ i ∈ T, y i < hParam ε).image
    (fun T => Tᶜ)
  have hP_b3_card : P_b3.card = countSmallTriples y (hParam ε) := by
    rw [countSmallTriples_eq_powerset]
    exact Finset.card_image_of_injective _ compl_injective
  have hP_b2_card : P_b2.card = countBandPairs y tParam (hParam ε) :=
    (countBandPairs_eq_powerset y tParam (hParam ε)).symm
  have hP_b3_sub : P_b3 ⊆ P_all := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    simp only [P_all, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.card_compl, Fintype.card_fin, hT.1]
  have hP_b3_gt_h : ∀ S ∈ P_b3, hParam ε < ∑ i ∈ S, y i := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    simp only [Finset.mem_filter] at hT
    have hsp := Finset.sum_add_sum_compl T y
    rw [hsumy] at hsp
    unfold hParam at *
    linarith [hT.2]
  have hdisj_le_b2 : Disjoint P_le P_b2 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [P_le, P_b2, Finset.mem_filter] at h1 h2
    linarith [h1.2, h2.2.1]
  have hdisj_le_b3 : Disjoint P_le P_b3 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [P_le, Finset.mem_filter] at h1
    have hgt := hP_b3_gt_h S h2
    unfold tParam vParam hParam at *
    linarith [h1.2]
  have hdisj_b2_b3 : Disjoint P_b2 P_b3 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [P_b2, Finset.mem_filter] at h1
    have hgt := hP_b3_gt_h S h2
    linarith [h1.2.2]
  have htot : (P_le ∪ P_b2 ∪ P_b3).card ≤ P_all.card := by
    apply Finset.card_le_card
    exact Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      hP_b3_sub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_le_b3, hdisj_b2_b3⟩),
    Finset.card_union_of_disjoint hdisj_le_b2] at htot
  have hPall_card : P_all.card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hsum_le4 : countBandPairs y tParam (hParam ε) + countSmallTriples y (hParam ε) ≤ 4 := by
    have h6' : 6 ≤ P_le.card := h6
    rw [← hP_b2_card, ← hP_b3_card]
    omega
  rw [countBandPairs_comp_perm, countSmallTriples_comp_perm] at hsum_le4
  unfold objF rhsInd
  have hne2 : ¬ (5 = 2 ∧ ∀ i : Fin 5, hParam ε < x i) := by omega
  rw [ite_eq_right hne2, hs]
  have hcast : (countBandPairs x tParam (hParam ε) : ℝ) +
      (countSmallTriples x (hParam ε) : ℝ) ≤ 4 := by exact_mod_cast hsum_le4
  have hnn : (0 : ℝ) ≤ (countSmallTriples x (hParam ε) : ℝ) := Nat.cast_nonneg _
  norm_num; linarith

private lemma case_k6 (x : Fin 6 → ℝ) (ε : ℝ)
    (hε1 : 0 < ε) (hε2 : ε < 1 / 2500)
    (hv : ∀ i : Fin 6, vParam < x i) (hsum : ∑ i : Fin 6, x i = 1) :
    objF x ε (1 / 2) ≤ rhsInd x ε := by
  have hall := all_le_h_of_ge5 (by omega) x ε hε2 hv hsum
  have hs : countSmall x (hParam ε) = 6 := by
    unfold countSmall
    have hset : (Finset.univ.filter fun i : Fin 6 => x i ≤ hParam ε) = Finset.univ := by
      ext i; simp [hall i]
    rw [hset, Finset.card_univ, Fintype.card_fin]
  have hb2 : countBandPairs x tParam (hParam ε) = 0 := by
    rw [countBandPairs_eq_powerset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    intro hcond
    have hSc_card : Sᶜ.card = 4 := by
      rw [Finset.card_compl, Fintype.card_fin, hS.2]
    have hlt : ∑ i ∈ Sᶜ, vParam < ∑ i ∈ Sᶜ, x i := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.card_pos.mp (by omega)
      · intro i _; exact hv i
    rw [Finset.sum_const, hSc_card, nsmul_eq_mul] at hlt
    have hsplit := Finset.sum_add_sum_compl S x
    rw [hsum] at hsplit
    unfold tParam vParam at *
    linarith [hcond.1]
  have hb3 : countSmallTriples x (hParam ε) ≤ 10 := by
    rw [countSmallTriples_eq_powerset]
    have hhalf := card_small_subsets_le_half (k := 6) (m := 3) x (hParam ε)
      (by unfold hParam; linarith) hsum (by norm_num)
    have hch : Nat.choose 6 3 = 20 := by decide
    rw [hch] at hhalf
    omega
  unfold objF rhsInd
  have hne2 : ¬ (6 = 2 ∧ ∀ i : Fin 6, hParam ε < x i) := by omega
  rw [ite_eq_right hne2, hs, hb2]
  have hb3' : (countSmallTriples x (hParam ε) : ℝ) ≤ 10 := by exact_mod_cast hb3
  norm_num; linarith

/-- **Theorem (a)**: Pointwise Ford–Maynard inequality with coefficient `c = 1/2`.
For `v = 16623/100000`, `0 < ε < 1/2500`, `h = 1/2 - 2ε`, `t = (1 - v)/2`,
and any finite profile `x : Fin k → ℝ` (`k ≥ 2`, `∀ i, v < x i`, `∑ i, x i = 1`),
`1 - s + b₂ + (1/2) * b₃ ≤ 1_{k = 2 ∧ ∀ i, h < x i}`. -/
theorem fm_optimal_triple_le {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℝ) (ε : ℝ)
    (hε1 : 0 < ε) (hε2 : ε < 1 / 2500)
    (hv : ∀ i : Fin k, vParam < x i) (hsum : ∑ i : Fin k, x i = 1) :
    1 - (countSmall x (hParam ε) : ℝ)
      + (countBandPairs x tParam (hParam ε) : ℝ)
      + (1 / 2 : ℝ) * (countSmallTriples x (hParam ε) : ℝ)
      ≤ if k = 2 ∧ ∀ i : Fin k, hParam ε < x i then 1 else 0 := by
  change objF x ε (1 / 2) ≤ rhsInd x ε
  match k with
  | 0 | 1 => omega
  | 2 => exact case_k2 x ε hε1 hε2 hv hsum
  | 3 => exact case_k3 x ε hε1 hε2 hv hsum
  | 4 => exact case_k4 x ε hε1 hε2 hv hsum
  | 5 => exact case_k5 x ε hε1 hε2 hv hsum
  | 6 => exact case_k6 x ε hε1 hε2 hv hsum
  | n + 7 => exact False.elim (no_profile_ge7 (by omega) x hv hsum)

/-- Extremal rational profile `(208, 208, 208, 208, 208, 210) / 1250`. -/
noncomputable def extremalProfile : Fin 6 → ℝ :=
  fun i => if i.val < 5 then 208 / 1250 else 210 / 1250

lemma extremalProfile_gt_v : ∀ i : Fin 6, vParam < extremalProfile i := by
  intro i
  fin_cases i <;> norm_num [extremalProfile, vParam]

lemma extremalProfile_sum_eq_one : ∑ i : Fin 6, extremalProfile i = 1 := by
  rw [Fin.sum_univ_six]
  norm_num [extremalProfile]

lemma extremalProfile_counts (ε : ℝ) (hε1 : 0 < ε) (hε2 : ε < 1 / 2500) :
    countSmall extremalProfile (hParam ε) = 6 ∧
    countBandPairs extremalProfile tParam (hParam ε) = 0 ∧
    countSmallTriples extremalProfile (hParam ε) = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold countSmall
    have hset : (Finset.univ.filter fun i : Fin 6 => extremalProfile i ≤ hParam ε) =
        Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases i <;> (norm_num [extremalProfile, hParam]; linarith)
    rw [hset, Finset.card_univ, Fintype.card_fin]
  · rw [countBandPairs_eq_powerset, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    intro hcond
    have hle : ∑ i ∈ S, extremalProfile i ≤ ∑ _i ∈ S, (210 / 1250 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      fin_cases i <;> norm_num [extremalProfile]
    rw [Finset.sum_const, hS.2, nsmul_eq_mul] at hle
    unfold tParam vParam at hcond
    linarith
  · rw [countSmallTriples_eq_powerset]
    have hset : ((Finset.univ.powersetCard 3).filter fun S =>
        ∑ i ∈ S, extremalProfile i < hParam ε) =
        ((Finset.univ.erase (5 : Fin 6)).powersetCard 3) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hcard, hlt⟩
        refine ⟨?_, hcard⟩
        intro i hi
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
        intro h5
        subst h5
        have hmem5 : (5 : Fin 6) ∈ S := hi
        have hge : ∑ j ∈ S, extremalProfile j ≥
            extremalProfile 5 + ∑ _j ∈ S.erase 5, (208 / 1250 : ℝ) := by
          rw [← Finset.add_sum_erase S extremalProfile hmem5]
          have : ∑ _j ∈ S.erase 5, (208 / 1250 : ℝ) ≤ ∑ j ∈ S.erase 5, extremalProfile j := by
            apply Finset.sum_le_sum
            intro j _
            fin_cases j <;> norm_num [extremalProfile]
          linarith
        rw [Finset.sum_const, Finset.card_erase_of_mem hmem5, hcard, nsmul_eq_mul] at hge
        norm_num [extremalProfile, hParam] at hge hlt
        linarith
      · rintro ⟨hsub, hcard⟩
        refine ⟨hcard, ?_⟩
        have heq : ∑ j ∈ S, extremalProfile j = ∑ _j ∈ S, (208 / 1250 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hne5 : j ≠ (5 : Fin 6) := (Finset.mem_erase.mp (hsub hj)).1
          have hlt5 : j.val < 5 := by
            have := j.isLt
            omega
          simp [extremalProfile, hlt5]
        rw [heq, Finset.sum_const, hcard, nsmul_eq_mul]
        unfold hParam
        linarith
    rw [hset, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    decide

/-- **Theorem (b)**: Strict optimality of `c = 1/2`.
On `(208, 208, 208, 208, 208, 210) / 1250`, for every `0 < ε < 1/2500` and every `c > 1/2`,
`F_c > 0 = 1_{k = 2 ∧ ∀ i, h < x i}`. -/
theorem fm_strict_optimality (ε c : ℝ)
    (hε1 : 0 < ε) (hε2 : ε < 1 / 2500) (hc : 1 / 2 < c) :
    (if (6 : ℕ) = 2 ∧ ∀ i : Fin 6, hParam ε < extremalProfile i then (1 : ℝ) else 0) <
      1 - (countSmall extremalProfile (hParam ε) : ℝ)
        + (countBandPairs extremalProfile tParam (hParam ε) : ℝ)
        + c * (countSmallTriples extremalProfile (hParam ε) : ℝ) := by
  obtain ⟨hs, hb2, hb3⟩ := extremalProfile_counts ε hε1 hε2
  rw [hs, hb2, hb3]
  have hne : ¬ ((6 : ℕ) = 2 ∧ ∀ i : Fin 6, hParam ε < extremalProfile i) := by omega
  rw [ite_eq_right hne]
  norm_num
  linarith

/-- Explicit rejection of the corrupted witness `c = 501 / 1000`. -/
theorem fm_corrupted_501_1000_rejected (ε : ℝ) (hε1 : 0 < ε) (hε2 : ε < 1 / 2500) :
    ¬ (1 - (countSmall extremalProfile (hParam ε) : ℝ)
        + (countBandPairs extremalProfile tParam (hParam ε) : ℝ)
        + (501 / 1000 : ℝ) * (countSmallTriples extremalProfile (hParam ε) : ℝ)
        ≤ if (6 : ℕ) = 2 ∧ ∀ i : Fin 6, hParam ε < extremalProfile i then 1 else 0) := by
  exact not_le.mpr (fm_strict_optimality ε (501 / 1000) hε1 hε2 (by norm_num))

/-- `c = 1/2` is the greatest real constant for which the pointwise inequality holds across
all valid profiles (for any fixed `0 < ε < 1/2500`). -/
theorem fm_is_greatest_constant (ε : ℝ) (hε1 : 0 < ε) (hε2 : ε < 1 / 2500) :
    IsGreatest
      {c : ℝ | ∀ (k : ℕ), 2 ≤ k → ∀ (x : Fin k → ℝ),
        (∀ i : Fin k, vParam < x i) → (∑ i : Fin k, x i = 1) →
        objF x ε c ≤ rhsInd x ε}
      (1 / 2) := by
  refine ⟨?_, ?_⟩
  · intro k hk x hv hsum
    exact fm_optimal_triple_le hk x ε hε1 hε2 hv hsum
  · intro c hc
    by_contra hgt
    push Not at hgt
    have hvalid := hc 6 (by omega) extremalProfile extremalProfile_gt_v extremalProfile_sum_eq_one
    have hfail := fm_strict_optimality ε c hε1 hε2 hgt
    unfold objF rhsInd at hvalid
    linarith

/-- **Theorem (c)**: Finite reduction identity on `Finset ℕ`.
With `Z ⊆ U`, all elements of `U` satisfying `n ≥ 2`, `a n ≥ 0` on `U \ Z`,
`P = (U \ Z).filter Nat.Prime`, `H p = 1` on primes in `U \ Z`,
`H n ≤ 0` on composite squarefree elements in `U \ Z`,
and `E = ∑ n ∈ (U \ Z).filter (fun n => ¬ Squarefree n), a n * |H n|`, we have
`∑ p ∈ P, a p ≥ ∑ n ∈ U \ Z, b n * H n + ∑ n ∈ U, (a n - b n) * H n - ∑ n ∈ Z, (a n - b n) * H n - E`. -/
theorem finite_reduction_ineq
    (U Z P : Finset ℕ) (a b H : ℕ → ℝ)
    (hZU : Z ⊆ U)
    (hU2 : ∀ n ∈ U, 2 ≤ n)
    (hP : P = (U \ Z).filter Nat.Prime)
    (ha : ∀ n ∈ U \ Z, 0 ≤ a n)
    (hHp : ∀ p ∈ U \ Z, Nat.Prime p → H p = 1)
    (hHc : ∀ n ∈ U \ Z, 2 ≤ n → ¬ Nat.Prime n → Squarefree n → H n ≤ 0) :
    ∑ p ∈ P, a p ≥
      (∑ n ∈ U \ Z, b n * H n)
        + (∑ n ∈ U, (a n - b n) * H n)
        - (∑ n ∈ Z, (a n - b n) * H n)
        - (∑ n ∈ (U \ Z).filter (fun n => ¬ Squarefree n), a n * |H n|) := by
  have hdiff : (∑ n ∈ U, (a n - b n) * H n) - (∑ n ∈ Z, (a n - b n) * H n) =
      ∑ n ∈ U \ Z, (a n - b n) * H n := by
    have := Finset.sum_sdiff (f := fun n => (a n - b n) * H n) hZU
    linarith
  have hcomb : (∑ n ∈ U \ Z, b n * H n) + (∑ n ∈ U \ Z, (a n - b n) * H n) =
      ∑ n ∈ U \ Z, a n * H n := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hsplit_prime : ∑ n ∈ U \ Z, a n * H n =
      (∑ n ∈ (U \ Z).filter Nat.Prime, a n * H n) +
      (∑ n ∈ (U \ Z).filter (fun n => ¬ Nat.Prime n), a n * H n) := by
    exact (Finset.sum_filter_add_sum_filter_not (U \ Z) Nat.Prime (fun n => a n * H n)).symm
  have hprime_eq : ∑ n ∈ (U \ Z).filter Nat.Prime, a n * H n = ∑ p ∈ P, a p := by
    rw [hP]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [hHp p hp.1 hp.2, mul_one]
  have hcomp_split : ∑ n ∈ (U \ Z).filter (fun n => ¬ Nat.Prime n), a n * H n =
      (∑ n ∈ ((U \ Z).filter (fun n => ¬ Nat.Prime n)).filter Squarefree, a n * H n) +
      (∑ n ∈ ((U \ Z).filter (fun n => ¬ Nat.Prime n)).filter (fun n => ¬ Squarefree n), a n * H n) := by
    exact (Finset.sum_filter_add_sum_filter_not _ Squarefree (fun n => a n * H n)).symm
  have hsf_le : ∑ n ∈ ((U \ Z).filter (fun n => ¬ Nat.Prime n)).filter Squarefree, a n * H n ≤ 0 := by
    apply Finset.sum_nonpos
    intro n hn
    simp only [Finset.mem_filter] at hn
    exact mul_nonpos_of_nonneg_of_nonpos
      (ha n hn.1.1)
      (hHc n hn.1.1 (hU2 n (Finset.sdiff_subset hn.1.1)) hn.1.2 hn.2)
  have hnsf_set : ((U \ Z).filter (fun n => ¬ Nat.Prime n)).filter (fun n => ¬ Squarefree n) =
      (U \ Z).filter (fun n => ¬ Squarefree n) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hmem, _⟩, hnsf⟩
      exact ⟨hmem, hnsf⟩
    · rintro ⟨hmem, hnsf⟩
      refine ⟨⟨hmem, ?_⟩, hnsf⟩
      intro hp
      exact hnsf hp.squarefree
  have hnsf_le : ∑ n ∈ (U \ Z).filter (fun n => ¬ Squarefree n), a n * H n ≤
      ∑ n ∈ (U \ Z).filter (fun n => ¬ Squarefree n), a n * |H n| := by
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_filter] at hn
    exact mul_le_mul_of_nonneg_left (le_abs_self (H n)) (ha n hn.1)
  linarith [hdiff, hcomb, hsplit_prime, hprime_eq, hcomp_split, hsf_le,
    congr_arg (fun s => ∑ n ∈ s, a n * H n) hnsf_set, hnsf_le]

/-- Corollary of Theorem (c) when `Z` contains no primes in `U`, matching `P = U.filter Nat.Prime`. -/
theorem finite_reduction_ineq_of_prime_free_Z
    (U Z : Finset ℕ) (a b H : ℕ → ℝ)
    (hZU : Z ⊆ U)
    (hU2 : ∀ n ∈ U, 2 ≤ n)
    (hZprime : ∀ p ∈ U, Nat.Prime p → p ∉ Z)
    (ha : ∀ n ∈ U \ Z, 0 ≤ a n)
    (hHp : ∀ p ∈ U \ Z, Nat.Prime p → H p = 1)
    (hHc : ∀ n ∈ U \ Z, 2 ≤ n → ¬ Nat.Prime n → Squarefree n → H n ≤ 0) :
    ∑ p ∈ U.filter Nat.Prime, a p ≥
      (∑ n ∈ U \ Z, b n * H n)
        + (∑ n ∈ U, (a n - b n) * H n)
        - (∑ n ∈ Z, (a n - b n) * H n)
        - (∑ n ∈ (U \ Z).filter (fun n => ¬ Squarefree n), a n * |H n|) := by
  refine finite_reduction_ineq U Z (U.filter Nat.Prime) a b H hZU hU2 ?_ ha hHp hHc
  ext p
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hpU, hp⟩
    exact ⟨⟨hpU, hZprime p hpU hp⟩, hp⟩
  · rintro ⟨⟨hpU, _⟩, hp⟩
    exact ⟨hpU, hp⟩

#print axioms fm_optimal_triple_le
#print axioms fm_strict_optimality
#print axioms fm_corrupted_501_1000_rejected
#print axioms fm_is_greatest_constant
#print axioms finite_reduction_ineq
#print axioms finite_reduction_ineq_of_prime_free_Z

end FmOptimalTriple
