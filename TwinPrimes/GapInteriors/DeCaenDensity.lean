import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# De Caen (1983) Density Improvement for Multi-dimensional Limit Points L_d

Formal Lean 4 verification (0 sorry, 0 native_decide, standard axioms only) of:
1. The finite combinatorial theorem of de Caen (1983) for `r`-uniform `K_m^r`-free
   hypergraphs on `n` vertices (`decaen_hypergraph_bound`):
   `((n - m + 1) / ((n - r + 1) * choose (m - 1) (r - 1))) * choose n r ≤ |H|`.
2. The integral-geometry density conversion at fixed `T > 0` (`decaen_fixed_T_density`),
   the exact gain `(m - d) / (d + 1)` over the v1 union-bound formula
   (`decaen_gain_over_union`), and the sub-simplex supremum density conversion
   (`decaen_sup_density_bound`).
3. Certified concrete instantiations for `(d, m) ∈ {(2, 27), (2, 26), (3, 63), (4, 115)}`.
4. The exact bathtub monotonicity bound for `d = 2` (`bathtub_d2_mono`) and the certified
   rational lower bound `τ² > 1 / 955` for `(d, m) = (2, 27)` (`bathtub_d2_m27_lower_bound`).

@domain GapInteriors
@role reduction
@status verified
@requires Mathlib.Tactic, Mathlib.Data.Nat.Choose.Basic, Mathlib.Data.Nat.Factorial.Basic, Mathlib.Algebra.BigOperators.Group.Finset.Basic
@provides decaen_hypergraph_bound, decaen_fixed_T_density, decaen_gain_over_union, decaen_sup_density_bound, bathtub_d2_mono, bathtub_d2_m27_lower_bound
@combines-with TwinPrimes.GapInteriors.LimitPointsMultidim
-/

namespace TwinPrimes.GapInteriors.DeCaenDensity

open Finset

/-! ## Section 1: Finite Combinatorial Theorem of de Caen (1983) -/

section DeCaenCombinatorial

variable {n : ℕ}

/-- A subset `S` of `Fin n` is an `r`-clique in `G` if every `r`-subset of `S` belongs to `G`. -/
def isClique (G : Finset (Finset (Fin n))) (r : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ S.powersetCard r, e ∈ G

instance (G : Finset (Finset (Fin n))) (r : ℕ) : DecidablePred (isClique G r) :=
  fun S => inferInstanceAs (Decidable (∀ e ∈ S.powersetCard r, e ∈ G))

/-- The finset of all `s`-cliques of `G` in `Fin n`. -/
def cliques (G : Finset (Finset (Fin n))) (r s : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard s).filter (isClique G r)

private lemma isClique_subset {G : Finset (Finset (Fin n))} {r : ℕ}
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (hB : isClique G r B) : isClique G r A :=
  fun e he => hB e (Finset.powersetCard_mono hAB he)

private lemma cliques_r_minus_one_card (G : Finset (Finset (Fin n))) (r : ℕ) (hr : 1 ≤ r) :
    (cliques G r (r - 1)).card = n.choose (r - 1) := by
  have hfilt : cliques G r (r - 1) = (Finset.univ : Finset (Fin n)).powersetCard (r - 1) := by
    apply Finset.filter_true_of_mem
    intro A hA e he
    have hcardA : A.card = r - 1 := (Finset.mem_powersetCard.mp hA).2
    have hlt : A.card < r := by omega
    rw [Finset.powersetCard_eq_empty.mpr hlt] at he
    exact absurd he (Finset.notMem_empty e)
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma non_clique_subcliques_le (G : Finset (Finset (Fin n))) (r s : ℕ)
    (T : Finset (Fin n)) (hT : T.card = s + 1) (hnot : ¬ isClique G r T) :
    ((T.powersetCard s).filter (isClique G r)).card ≤ r := by
  unfold isClique at hnot
  push Not at hnot
  rcases hnot with ⟨e, he, heG⟩
  have heT : e ⊆ T := (Finset.mem_powersetCard.mp he).1
  have hecard : e.card = r := (Finset.mem_powersetCard.mp he).2
  let f : Finset (Fin n) → Finset (Fin n) := fun S => T \ S
  have hmaps : ∀ S ∈ (T.powersetCard s).filter (isClique G r),
      ∃ x ∈ e, T \ S = {x} := by
    intro S hS
    have hST : S ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have hScard : S.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hScl : isClique G r S := (Finset.mem_filter.mp hS).2
    have hdiff_card : (T \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hST, hT, hScard]
      omega
    rcases Finset.card_eq_one.mp hdiff_card with ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    by_contra hxe
    have heS : e ⊆ S := by
      intro y hy
      have hyT : y ∈ T := heT hy
      by_contra hyS
      have hy_diff : y ∈ T \ S := Finset.mem_sdiff.mpr ⟨hyT, hyS⟩
      rw [hx, Finset.mem_singleton] at hy_diff
      exact hxe (hy_diff ▸ hy)
    exact heG (hScl e (Finset.mem_powersetCard.mpr ⟨heS, hecard⟩))
  calc ((T.powersetCard s).filter (isClique G r)).card
      ≤ (e.image (fun x => T.erase x)).card := by
        apply Finset.card_le_card
        intro S hS
        rcases hmaps S hS with ⟨x, hxe, hx⟩
        have hST : S ⊆ T := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
        refine Finset.mem_image.mpr ⟨x, hxe, ?_⟩
        ext y
        simp only [Finset.mem_erase]
        constructor
        · rintro ⟨hyx, hyT⟩
          by_contra hyS
          have : y ∈ T \ S := Finset.mem_sdiff.mpr ⟨hyT, hyS⟩
          rw [hx, Finset.mem_singleton] at this
          exact hyx this
        · intro hyS
          refine ⟨?_, hST hyS⟩
          intro hyx
          have hxT : x ∈ T \ S := by rw [hx]; exact Finset.mem_singleton_self x
          exact (Finset.mem_sdiff.mp hxT).2 (hyx ▸ hyS)
    _ ≤ e.card := Finset.card_image_le
    _ = r := hecard

private lemma clique_subcliques_eq (G : Finset (Finset (Fin n))) (r s : ℕ)
    (T : Finset (Fin n)) (hT : T.card = s + 1) (hcl : isClique G r T) :
    ((T.powersetCard s).filter (isClique G r)).card = s + 1 := by
  have hfilt : (T.powersetCard s).filter (isClique G r) = T.powersetCard s := by
    apply Finset.filter_true_of_mem
    intro S hS
    exact isClique_subset (Finset.mem_powersetCard.mp hS).1 hcl
  rw [hfilt, Finset.card_powersetCard, hT, Nat.choose_succ_self_right]

private lemma sum_c_eq (G : Finset (Finset (Fin n))) (r s : ℕ) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
      ((T.powersetCard s).filter (isClique G r)).card =
    (n - s) * (cliques G r s).card := by
  have h1 : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
      ((T.powersetCard s).filter (isClique G r)).card =
      ((cliques G r s).filter (fun S => S ⊆ T)).card := by
    intro T _
    congr 1
    ext S
    simp only [cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have h2 : ∀ S ∈ cliques G r s,
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
        if S ⊆ T then 1 else 0) = n - s := by
    intro S hS
    have hScard : S.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have hbij : ((Finset.univ : Finset (Fin n)).powersetCard (s + 1)).filter (fun T => S ⊆ T) =
        (Finset.univ \ S).image (fun x => insert x S) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ]
      constructor
      · rintro ⟨hTcard, hST⟩
        have hdiff : (T \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset hST, hTcard, hScard]
          omega
        rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
        have hxTS : x ∈ T \ S := by rw [hx]; exact Finset.mem_singleton_self x
        refine ⟨x, (Finset.mem_sdiff.mp hxTS).2, ?_⟩
        ext y
        simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hyS)
          · exact (Finset.mem_sdiff.mp hxTS).1
          · exact hST hyS
        · intro hyT
          by_cases hyS : y ∈ S
          · exact Or.inr hyS
          · left
            have : y ∈ T \ S := Finset.mem_sdiff.mpr ⟨hyT, hyS⟩
            rw [hx, Finset.mem_singleton] at this
            exact this
      · rintro ⟨x, hxS, rfl⟩
        exact ⟨by rw [Finset.card_insert_of_notMem hxS, hScard], Finset.subset_insert x S⟩
    rw [hbij, Finset.card_image_of_injOn]
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
        hScard]
    · intro x hx y hy hxy
      dsimp only at hxy
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
      have hx_in : x ∈ insert y S := by rw [← hxy]; exact Finset.mem_insert_self x S
      rcases Finset.mem_insert.mp hx_in with rfl | hxS'
      · rfl
      · exact absurd hxS' hxS
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Finset.card_eq_sum_ones]

private lemma sum_d_eq (G : Finset (Finset (Fin n))) (r s : ℕ) (hs : 1 ≤ s) :
    ∑ A ∈ cliques G r (s - 1), ((cliques G r s).filter (fun S => A ⊆ S)).card =
    s * (cliques G r s).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ S ∈ cliques G r s,
      (∑ A ∈ cliques G r (s - 1), if A ⊆ S then 1 else 0) = s := by
    intro S hS
    have hScard : S.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hScl : isClique G r S := (Finset.mem_filter.mp hS).2
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    have heq : (cliques G r (s - 1)).filter (fun A => A ⊆ S) = S.powersetCard (s - 1) := by
      ext A
      simp only [cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨hAcard, _⟩, hAS⟩
        exact ⟨hAS, hAcard⟩
      · rintro ⟨hAS, hAcard⟩
        exact ⟨⟨hAcard, isClique_subset hAS hScl⟩, hAS⟩
    rw [heq, Finset.card_powersetCard, hScard]
    cases s with
    | zero => omega
    | succ k => simp [Nat.choose_succ_self_right]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Finset.card_eq_sum_ones]

private lemma sum_c_pairs_eq_sum_d_pairs (G : Finset (Finset (Fin n))) (r s : ℕ) (hs : 1 ≤ s) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
      ((T.powersetCard s).filter (isClique G r)).card *
        (((T.powersetCard s).filter (isClique G r)).card - 1)) =
    (∑ A ∈ cliques G r (s - 1),
      ((cliques G r s).filter (fun S => A ⊆ S)).card *
        (((cliques G r s).filter (fun S => A ⊆ S)).card - 1)) := by
  let P := ((cliques G r s).offDiag).filter (fun p => (p.1 ∪ p.2).card = s + 1)
  have hLHS : (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
      ((T.powersetCard s).filter (isClique G r)).card *
        (((T.powersetCard s).filter (isClique G r)).card - 1)) = P.card := by
    have hrewrite : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
        (((T.powersetCard s).filter (isClique G r)).card) *
        (((T.powersetCard s).filter (isClique G r)).card - 1) =
        (P.filter (fun p => p.1 ∪ p.2 = T)).card := by
      intro T hT
      have hTcard : T.card = s + 1 := (Finset.mem_powersetCard.mp hT).2
      have hcard_off : (((T.powersetCard s).filter (isClique G r)).offDiag).card =
          (((T.powersetCard s).filter (isClique G r)).card) *
          (((T.powersetCard s).filter (isClique G r)).card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [← hcard_off]
      congr 1
      ext ⟨S₁, S₂⟩
      simp only [P, cliques, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hS₁T, hS₁c⟩, hS₁cl⟩, ⟨⟨hS₂T, hS₂c⟩, hS₂cl⟩, hne⟩
        have hsub : S₁ ∪ S₂ ⊆ T := Finset.union_subset hS₁T hS₂T
        have hlt : S₁.card < (S₁ ∪ S₂).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_union_left, ?_⟩
          intro heq
          have hS₂S₁ : S₂ ⊆ S₁ := by rw [heq]; exact Finset.subset_union_right
          exact hne (Finset.eq_of_subset_of_card_le hS₂S₁ (by omega)).symm
        have hle : (S₁ ∪ S₂).card ≤ T.card := Finset.card_le_card hsub
        have hunion_card : (S₁ ∪ S₂).card = s + 1 := by omega
        have hunion_eq : S₁ ∪ S₂ = T := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact ⟨⟨⟨⟨hS₁c, hS₁cl⟩, ⟨hS₂c, hS₂cl⟩, hne⟩, hunion_card⟩, hunion_eq⟩
      · rintro ⟨⟨⟨⟨hS₁c, hS₁cl⟩, ⟨hS₂c, hS₂cl⟩, hne⟩, _⟩, rfl⟩
        exact ⟨⟨⟨Finset.subset_union_left, hS₁c⟩, hS₁cl⟩,
          ⟨⟨Finset.subset_union_right, hS₂c⟩, hS₂cl⟩, hne⟩
    rw [Finset.sum_congr rfl hrewrite]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have huniq : ∀ p ∈ P,
        (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
          if p.1 ∪ p.2 = T then 1 else 0) = 1 := by
      intro p hp
      have hpcard : (p.1 ∪ p.2).card = s + 1 := (Finset.mem_filter.mp hp).2
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_powersetCard, hpcard]
    rw [Finset.sum_congr rfl huniq, Finset.sum_const, smul_eq_mul, mul_one]
  have hRHS : (∑ A ∈ cliques G r (s - 1),
      ((cliques G r s).filter (fun S => A ⊆ S)).card *
        (((cliques G r s).filter (fun S => A ⊆ S)).card - 1)) = P.card := by
    have hrewrite : ∀ A ∈ cliques G r (s - 1),
        (((cliques G r s).filter (fun S => A ⊆ S)).card) *
        (((cliques G r s).filter (fun S => A ⊆ S)).card - 1) =
        (P.filter (fun p => p.1 ∩ p.2 = A)).card := by
      intro A hA
      have hAcard : A.card = s - 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      have hcard_off : (((cliques G r s).filter (fun S => A ⊆ S)).offDiag).card =
          (((cliques G r s).filter (fun S => A ⊆ S)).card) *
          (((cliques G r s).filter (fun S => A ⊆ S)).card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      rw [← hcard_off]
      congr 1
      ext ⟨S₁, S₂⟩
      simp only [P, cliques, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hS₁c, hS₁cl⟩, hAS₁⟩, ⟨⟨hS₂c, hS₂cl⟩, hAS₂⟩, hne⟩
        have hsub : A ⊆ S₁ ∩ S₂ := Finset.subset_inter hAS₁ hAS₂
        have hlt : (S₁ ∩ S₂).card < S₁.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.inter_subset_left, ?_⟩
          intro heq
          have hS₁S₂ : S₁ ⊆ S₂ := by rw [← heq]; exact Finset.inter_subset_right
          exact hne (Finset.eq_of_subset_of_card_le hS₁S₂ (by omega))
        have hge : A.card ≤ (S₁ ∩ S₂).card := Finset.card_le_card hsub
        have hinter_card : (S₁ ∩ S₂).card = s - 1 := by omega
        have hinter_eq : S₁ ∩ S₂ = A := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hci := Finset.card_union_add_card_inter S₁ S₂
        have hunion_card : (S₁ ∪ S₂).card = s + 1 := by omega
        exact ⟨⟨⟨⟨hS₁c, hS₁cl⟩, ⟨hS₂c, hS₂cl⟩, hne⟩, hunion_card⟩, hinter_eq⟩
      · rintro ⟨⟨⟨⟨hS₁c, hS₁cl⟩, ⟨hS₂c, hS₂cl⟩, hne⟩, _⟩, rfl⟩
        exact ⟨⟨⟨hS₁c, hS₁cl⟩, Finset.inter_subset_left⟩,
          ⟨⟨hS₂c, hS₂cl⟩, Finset.inter_subset_right⟩, hne⟩
    rw [Finset.sum_congr rfl hrewrite]
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have huniq : ∀ p ∈ P,
        (∑ A ∈ cliques G r (s - 1), if p.1 ∩ p.2 = A then 1 else 0) = 1 := by
      intro p hp
      have hp1 : p.1 ∈ cliques G r s := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
      have hp2 : p.2 ∈ cliques G r s := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.1
      have hc1 : p.1.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp1).1).2
      have hc2 : p.2.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp2).1).2
      have hcl1 : isClique G r p.1 := (Finset.mem_filter.mp hp1).2
      have hu : (p.1 ∪ p.2).card = s + 1 := (Finset.mem_filter.mp hp).2
      have hci := Finset.card_union_add_card_inter p.1 p.2
      have hinter_card : (p.1 ∩ p.2).card = s - 1 := by omega
      have hmem : p.1 ∩ p.2 ∈ cliques G r (s - 1) := by
        simp only [cliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        exact ⟨hinter_card, isClique_subset Finset.inter_subset_left hcl1⟩
      rw [Finset.sum_ite_eq]
      simp [hmem]
    rw [Finset.sum_congr rfl huniq, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hLHS, hRHS]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexpand : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * ((s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 - (∑ a ∈ s, f a) ^ 2) := by
    have h1 : ∀ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
        (s.card : ℝ) * (f a) ^ 2 - 2 * f a * (∑ b ∈ s, f b) + ∑ b ∈ s, (f b) ^ 2 := by
      intro a _
      have : ∀ b ∈ s, (f a - f b) ^ 2 = (f a) ^ 2 - 2 * f a * f b + (f b) ^ 2 :=
        fun b _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ a ∈ s, 2 * f a * ∑ b ∈ s, f b = 2 * (∑ a ∈ s, f a) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [h2]
    ring
  linarith

/-- De Caen's key recurrence between `s - 1`, `s`, and `s + 1` cliques (for `1 ≤ r ≤ s ≤ n`). -/
private lemma decaen_clique_step (G : Finset (Finset (Fin n))) (r s : ℕ)
    (hr : 1 ≤ r) (hrs : r ≤ s) (_hsn : s ≤ n) :
    ((s : ℝ) * ((cliques G r s).card : ℝ)) ^ 2 ≤
      ((cliques G r (s - 1)).card : ℝ) *
        (((s + 1 : ℝ) * ((s - r + 1 : ℕ) : ℝ)) * ((cliques G r (s + 1)).card : ℝ) +
         (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ)) * ((cliques G r s).card : ℝ)) := by
  have hs1 : 1 ≤ s := le_trans hr hrs
  let N_prev : ℝ := ((cliques G r (s - 1)).card : ℝ)
  let N_curr : ℝ := ((cliques G r s).card : ℝ)
  let N_next : ℝ := ((cliques G r (s + 1)).card : ℝ)
  let c : Finset (Fin n) → ℕ := fun T => ((T.powersetCard s).filter (isClique G r)).card
  let d : Finset (Fin n) → ℕ := fun A => ((cliques G r s).filter (fun S => A ⊆ S)).card
  -- Pointwise bound on c(T) * (c(T) - 1)
  have hpt : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
      c T * (c T - 1) ≤ (r - 1) * c T +
        if isClique G r T then (s + 1) * (s - r + 1) else 0 := by
    intro T hT
    have hTcard : T.card = s + 1 := (Finset.mem_powersetCard.mp hT).2
    by_cases hcl : isClique G r T
    · have hc : c T = s + 1 := clique_subcliques_eq G r s T hTcard hcl
      simp only [hc, hcl, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : (r - 1) + (s - r + 1) = s := by omega
      have heq : (s + 1) * s = (r - 1) * (s + 1) + (s + 1) * (s - r + 1) := by
        calc (s + 1) * s = (s + 1) * ((r - 1) + (s - r + 1)) := by rw [h1]
          _ = (r - 1) * (s + 1) + (s + 1) * (s - r + 1) := by ring
      exact le_of_eq heq
    · have hc : c T ≤ r := non_clique_subcliques_le G r s T hTcard hcl
      simp only [hcl, ↓reduceIte, add_zero]
      have hsub : c T - 1 ≤ r - 1 := by omega
      calc c T * (c T - 1) ≤ c T * (r - 1) := Nat.mul_le_mul_left (c T) hsub
        _ = (r - 1) * c T := Nat.mul_comm _ _
  have hsum_le : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), c T * (c T - 1) ≤
      (r - 1) * ((n - s) * (cliques G r s).card) +
      (s + 1) * (s - r + 1) * (cliques G r (s + 1)).card := by
    calc ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), c T * (c T - 1)
        ≤ ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
            ((r - 1) * c T + if isClique G r T then (s + 1) * (s - r + 1) else 0) :=
          Finset.sum_le_sum hpt
      _ = (r - 1) * (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1), c T) +
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (s + 1),
            if isClique G r T then (s + 1) * (s - r + 1) else 0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (r - 1) * ((n - s) * (cliques G r s).card) +
          (s + 1) * (s - r + 1) * (cliques G r (s + 1)).card := by
          rw [sum_c_eq G r s, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          change (r - 1) * ((n - s) * (cliques G r s).card) +
            (cliques G r (s + 1)).card * ((s + 1) * (s - r + 1)) = _
          ring
  have hsum_d_pairs : ∑ A ∈ cliques G r (s - 1), d A * (d A - 1) ≤
      (r - 1) * ((n - s) * (cliques G r s).card) +
      (s + 1) * (s - r + 1) * (cliques G r (s + 1)).card := by
    rw [← sum_c_pairs_eq_sum_d_pairs G r s hs1]
    exact hsum_le
  -- Convert ∑ d(A)^2 = ∑ d(A)(d(A)-1) + ∑ d(A) in ℝ
  have hsq_eq : ∑ A ∈ cliques G r (s - 1), ((d A : ℝ) ^ 2) =
      ((∑ A ∈ cliques G r (s - 1), d A * (d A - 1) : ℕ) : ℝ) +
      ((∑ A ∈ cliques G r (s - 1), d A : ℕ) : ℝ) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    cases h : d A with
    | zero => simp
    | succ k =>
      push_cast
      ring
  have hcs := sq_sum_le_card_mul_sum_sq (cliques G r (s - 1)) (fun A => (d A : ℝ))
  have hsum_d_real : ∑ A ∈ cliques G r (s - 1), (d A : ℝ) = (s : ℝ) * N_curr := by
    have hnat : ∑ A ∈ cliques G r (s - 1), d A = s * (cliques G r s).card := sum_d_eq G r s hs1
    dsimp only [N_curr]
    exact_mod_cast hnat
  have hsum_d_pairs_real : ((∑ A ∈ cliques G r (s - 1), d A * (d A - 1) : ℕ) : ℝ) ≤
      (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ)) * N_curr +
      ((s + 1 : ℝ) * ((s - r + 1 : ℕ) : ℝ)) * N_next := by
    have hcast : ((∑ A ∈ cliques G r (s - 1), d A * (d A - 1) : ℕ) : ℝ) ≤
        (((r - 1) * ((n - s) * (cliques G r s).card) +
          (s + 1) * (s - r + 1) * (cliques G r (s + 1)).card : ℕ) : ℝ) := by
      exact_mod_cast hsum_d_pairs
    have hsr_cast : ((s - r + 1 : ℕ) : ℝ) = ((s - r : ℕ) : ℝ) + 1 := by push_cast; ring
    dsimp only [N_curr, N_next]
    rw [hsr_cast]
    push_cast at hcast ⊢
    linarith
  have hsum_sq_le : ∑ A ∈ cliques G r (s - 1), ((d A : ℝ) ^ 2) ≤
      ((s + 1 : ℝ) * ((s - r + 1 : ℕ) : ℝ)) * N_next +
      (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ)) * N_curr := by
    rw [hsq_eq]
    have hd_real : ((∑ A ∈ cliques G r (s - 1), d A : ℕ) : ℝ) = (s : ℝ) * N_curr := by
      push_cast; exact hsum_d_real
    linarith
  rw [hsum_d_real] at hcs
  have hNprev_nonneg : (0 : ℝ) ≤ N_prev := Nat.cast_nonneg _
  exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq_le hNprev_nonneg)

/-- Downward induction invariant for de Caen (1983): for every `s` with `r ≤ s ≤ m - 1`,
`s * N_s ≤ N_{s-1} * ((n - s + 1) - (choose (s - 1) (r - 1) / choose (m - 1) (r - 1)) * (n - m + 1))`. -/
private lemma decaen_downward_ind (G : Finset (Finset (Fin n))) (r m : ℕ)
    (hr : 1 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (hNm : (cliques G r m).card = 0) :
    ∀ k : ℕ, r ≤ m - 1 - k →
      ((m - 1 - k : ℕ) : ℝ) * ((cliques G r (m - 1 - k)).card : ℝ) ≤
        ((cliques G r (m - 1 - k - 1)).card : ℝ) *
          (((n - (m - 1 - k) + 1 : ℕ) : ℝ) -
            (((m - 1 - k - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
              ((n - m + 1 : ℕ) : ℝ)) := by
  have hch_m_pos : (0 : ℝ) < ((m - 1).choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ m - 1)
  intro k
  induction k with
  | zero =>
    intro hle
    simp only [Nat.sub_zero]
    by_cases hN : (cliques G r (m - 1)).card = 0
    · rw [hN]
      simp only [Nat.cast_zero, mul_zero]
      apply mul_nonneg (Nat.cast_nonneg _)
      have hch_le : ((m - 1 - 1).choose (r - 1) : ℝ) ≤ ((m - 1).choose (r - 1) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose (r - 1) (by omega : m - 1 - 1 ≤ m - 1)
      have hratio_le : ((m - 1 - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ) ≤ 1 :=
        (div_le_one hch_m_pos).mpr hch_le
      have hsub_le : ((n - m + 1 : ℕ) : ℝ) ≤ ((n - (m - 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - m + 1 ≤ n - (m - 1) + 1)
      have hnm1_nn : (0 : ℝ) ≤ ((n - m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hNpos : (0 : ℝ) < ((cliques G r (m - 1)).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have hstep := decaen_clique_step G r (m - 1) hr hle (by omega)
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq, hNm] at hstep
      simp only [Nat.cast_zero, mul_zero, zero_add] at hstep
      have hcancel : ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) * ((cliques G r (m - 1)).card : ℝ) ≤
          ((cliques G r (m - 1 - 1)).card : ℝ) *
            ((((r - 1 : ℕ) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ))) := by
        nlinarith
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hbinom_nat : (m - 1) * (m - 1 - 1).choose (r - 1) =
          (m - r) * (m - 1).choose (r - 1) := by
        have h := Nat.choose_mul_succ_eq (m - 1 - 1) (r - 1)
        have hk : m - 1 - 1 + 1 = m - 1 := by omega
        have hrsub : m - 1 - (r - 1) = m - r := by omega
        rw [hk, hrsub] at h
        linarith
      have hbinom : ((m - 1 : ℕ) : ℝ) * (((m - 1 - 1).choose (r - 1) : ℝ) /
          ((m - 1).choose (r - 1) : ℝ)) = ((m - r : ℕ) : ℝ) := by
        rw [← mul_div_assoc, div_eq_iff (ne_of_gt hch_m_pos)]
        exact_mod_cast hbinom_nat
      have hrhs_eq : ((m - 1 : ℕ) : ℝ) * (((n - (m - 1) + 1 : ℕ) : ℝ) -
          (((m - 1 - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
            ((n - m + 1 : ℕ) : ℝ)) =
          ((r - 1 : ℕ) : ℝ) * ((n - (m - 1) : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) := by
        have heq1 : ((n - (m - 1) + 1 : ℕ) : ℝ) = ((n - m + 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n - (m - 1) + 1 = (n - m + 1) + 1)
        have heq2 : ((n - (m - 1) : ℕ) : ℝ) = ((n - m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n - (m - 1) = n - m + 1)
        have heq3 : ((m - 1 : ℕ) : ℝ) - ((m - r : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) := by
          have : (m - r) + (r - 1) = m - 1 := by omega
          have hcast : ((m - r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          linarith
        rw [heq1, heq2, mul_sub, ← mul_assoc, hbinom]
        nlinarith
      nlinarith
  | succ k ih =>
    intro hle
    set s := m - 1 - (k + 1) with hs_def
    have hs_eq : m - 1 - k = s + 1 := by omega
    have hih := ih (by omega : r ≤ m - 1 - k)
    rw [hs_eq] at hih
    by_cases hN : (cliques G r s).card = 0
    · rw [hN]
      simp only [Nat.cast_zero, mul_zero]
      apply mul_nonneg (Nat.cast_nonneg _)
      have hch_le : ((s - 1).choose (r - 1) : ℝ) ≤ ((m - 1).choose (r - 1) : ℝ) := by
        exact_mod_cast Nat.choose_le_choose (r - 1) (by omega : s - 1 ≤ m - 1)
      have hratio_le : ((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ) ≤ 1 :=
        (div_le_one hch_m_pos).mpr hch_le
      have hsub_le : ((n - m + 1 : ℕ) : ℝ) ≤ ((n - s + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - m + 1 ≤ n - s + 1)
      have hnm1_nn : (0 : ℝ) ≤ ((n - m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hNpos : (0 : ℝ) < ((cliques G r s).card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hN
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hstep := decaen_clique_step G r s hr hle (by omega)
      have hih' : ((s : ℝ) + 1) * ((cliques G r (s + 1)).card : ℝ) ≤
          ((cliques G r s).card : ℝ) *
            (((n - s : ℕ) : ℝ) -
              ((s.choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                ((n - m + 1 : ℕ) : ℝ)) := by
        have h1 : s + 1 - 1 = s := by omega
        have h2 : n - (s + 1) + 1 = n - s := by omega
        have h3 : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
        rw [h1, h2, h3] at hih
        exact hih
      have hbinom_nat : (s - r + 1) * s.choose (r - 1) = s * (s - 1).choose (r - 1) := by
        have h := Nat.choose_mul_succ_eq (s - 1) (r - 1)
        have hk : s - 1 + 1 = s := by omega
        have hrsub : s - (r - 1) = s - r + 1 := by omega
        rw [hk, hrsub] at h
        linarith
      have hbinom : ((s - r + 1 : ℕ) : ℝ) * ((s.choose (r - 1) : ℝ) /
          ((m - 1).choose (r - 1) : ℝ)) =
          (s : ℝ) * (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) := by
        rw [← mul_div_assoc, ← mul_div_assoc]
        congr 1
        exact_mod_cast hbinom_nat
      have hsr_nn : (0 : ℝ) ≤ ((s - r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul_ih : ((s + 1 : ℝ) * ((s - r + 1 : ℕ) : ℝ)) * ((cliques G r (s + 1)).card : ℝ) ≤
          ((cliques G r s).card : ℝ) *
            (((s - r + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) -
              (s : ℝ) * (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                ((n - m + 1 : ℕ) : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hih' hsr_nn
        have hl : ((s - r + 1 : ℕ) : ℝ) * (((s : ℝ) + 1) * ((cliques G r (s + 1)).card : ℝ)) =
            ((s + 1 : ℝ) * ((s - r + 1 : ℕ) : ℝ)) * ((cliques G r (s + 1)).card : ℝ) := by ring
        have hr' : ((s - r + 1 : ℕ) : ℝ) * (((cliques G r s).card : ℝ) *
            (((n - s : ℕ) : ℝ) - ((s.choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
              ((n - m + 1 : ℕ) : ℝ))) =
            ((cliques G r s).card : ℝ) *
              (((s - r + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) -
                ((s - r + 1 : ℕ) : ℝ) * ((s.choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                  ((n - m + 1 : ℕ) : ℝ)) := by ring
        rw [hl, hr', hbinom] at h
        exact h
      have hsr_add : ((s - r + 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = (s : ℝ) := by
        exact_mod_cast (by omega : (s - r + 1) + (r - 1) = s)
      have hns_add : ((n - s : ℕ) : ℝ) + 1 = ((n - s + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (n - s) + 1 = n - s + 1)
      have hcalc : ((s - r + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) +
          ((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ) =
          (s : ℝ) * ((n - s + 1 : ℕ) : ℝ) := by
        rw [← hns_add]
        have : (((s - r + 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ)) * ((n - s : ℕ) : ℝ) + (s : ℝ) =
            (s : ℝ) * (((n - s : ℕ) : ℝ) + 1) := by rw [hsr_add]; ring
        linarith
      have hcomb : ((s + 1 : ℝ) * ((s - r + 1 : ℕ) : ℝ)) * ((cliques G r (s + 1)).card : ℝ) +
          (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ)) * ((cliques G r s).card : ℝ) ≤
          ((cliques G r s).card : ℝ) * ((s : ℝ) * (((n - s + 1 : ℕ) : ℝ) -
            (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
              ((n - m + 1 : ℕ) : ℝ))) := by
        have hadd := add_le_add_right hmul_ih
          ((((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ)) * ((cliques G r s).card : ℝ))
        have hrhs_simp : ((cliques G r s).card : ℝ) *
            (((s - r + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) -
              (s : ℝ) * (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                ((n - m + 1 : ℕ) : ℝ)) +
            (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ)) * ((cliques G r s).card : ℝ) =
            ((cliques G r s).card : ℝ) * ((s : ℝ) * (((n - s + 1 : ℕ) : ℝ) -
              (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                ((n - m + 1 : ℕ) : ℝ))) := by
          have : (((s - r + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) -
              (s : ℝ) * (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                ((n - m + 1 : ℕ) : ℝ)) +
              (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ)) =
              (s : ℝ) * (((n - s + 1 : ℕ) : ℝ) -
                (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                  ((n - m + 1 : ℕ) : ℝ)) := by
            linarith [hcalc]
          have hfactor : ((cliques G r s).card : ℝ) *
              (((s - r + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) -
                (s : ℝ) * (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                  ((n - m + 1 : ℕ) : ℝ)) +
              (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ)) * ((cliques G r s).card : ℝ) =
              ((cliques G r s).card : ℝ) *
                ((((s - r + 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) -
                  (s : ℝ) * (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                    ((n - m + 1 : ℕ) : ℝ)) +
                 (((r - 1 : ℕ) : ℝ) * ((n - s : ℕ) : ℝ) + (s : ℝ))) := by ring
          rw [hfactor, this]
        linarith
      have hNprev_nn : (0 : ℝ) ≤ ((cliques G r (s - 1)).card : ℝ) := Nat.cast_nonneg _
      have hfinal := le_trans hstep (mul_le_mul_of_nonneg_left hcomb hNprev_nn)
      have hpos_prod : (0 : ℝ) < (s : ℝ) * ((cliques G r s).card : ℝ) := mul_pos hs_pos hNpos
      have hrew : ((s : ℝ) * ((cliques G r s).card : ℝ)) ^ 2 =
          ((s : ℝ) * ((cliques G r s).card : ℝ)) * ((s : ℝ) * ((cliques G r s).card : ℝ)) := sq _
      have hrew2 : ((cliques G r (s - 1)).card : ℝ) *
          (((cliques G r s).card : ℝ) * ((s : ℝ) * (((n - s + 1 : ℕ) : ℝ) -
            (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
              ((n - m + 1 : ℕ) : ℝ)))) =
          ((s : ℝ) * ((cliques G r s).card : ℝ)) *
            (((cliques G r (s - 1)).card : ℝ) * (((n - s + 1 : ℕ) : ℝ) -
              (((s - 1).choose (r - 1) : ℝ) / ((m - 1).choose (r - 1) : ℝ)) *
                ((n - m + 1 : ℕ) : ℝ))) := by ring
      rw [hrew, hrew2] at hfinal
      exact le_of_mul_le_mul_left hfinal hpos_prod

/-- **De Caen's Theorem (1983)**: If an `r`-uniform hypergraph `G` on `n` vertices is
`K_m^r`-free (`1 ≤ r ≤ m ≤ n`), then its complement `H` has at least
`((n - m + 1) / ((n - r + 1) * choose (m - 1) (r - 1))) * choose n r` edges. -/
theorem decaen_hypergraph_bound (n r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (hmn : m ≤ n)
    (G : Finset (Finset (Fin n)))
    (hfree : ∀ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∃ e ∈ M.powersetCard r, e ∉ G) :
    (((n - m + 1 : ℕ) : ℝ) / (((n - r + 1 : ℕ) : ℝ) * ((m - 1).choose (r - 1) : ℝ))) *
      (n.choose r : ℝ) ≤
      ((((Finset.univ : Finset (Fin n)).powersetCard r).filter (· ∉ G)).card : ℝ) := by
  have hNm : (cliques G r m).card = 0 := by
    unfold cliques
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro M hM hcl
    rcases hfree M hM with ⟨e, he, heG⟩
    exact heG (hcl e he)
  -- Partition of r-subsets into G and complement H
  have hpart : (cliques G r r).card +
      (((Finset.univ : Finset (Fin n)).powersetCard r).filter (· ∉ G)).card = n.choose r := by
    have hcl_eq : cliques G r r =
        ((Finset.univ : Finset (Fin n)).powersetCard r).filter (· ∈ G) := by
      ext e
      simp only [cliques, isClique, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hec, h⟩
        exact ⟨hec, h e ⟨Finset.Subset.refl e, hec⟩⟩
      · rintro ⟨hec, heG⟩
        refine ⟨hec, fun f hf => ?_⟩
        have hfeq : f = e := Finset.eq_of_subset_of_card_le hf.1 (by omega)
        rwa [hfeq]
    rw [hcl_eq, Finset.card_filter_add_card_filter_not, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  by_cases hrm_eq : r = m
  · subst hrm_eq
    have hGr : (cliques G r r).card = 0 := hNm
    rw [hGr, zero_add] at hpart
    rw [hpart]
    have hnr_pos : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - r + 1)
    have hch1 : ((r - 1).choose (r - 1) : ℝ) = 1 := by simp
    rw [hch1, mul_one, div_self (ne_of_gt hnr_pos), one_mul]
  · have hrm_lt : r < m := lt_of_le_of_ne hrm hrm_eq
    have hind := decaen_downward_ind G r m hr hrm hmn hNm (m - 1 - r) (by omega)
    have hs_eq : m - 1 - (m - 1 - r) = r := by omega
    rw [hs_eq] at hind
    rw [cliques_r_minus_one_card G r hr] at hind
    have hch_self : ((r - 1).choose (r - 1) : ℝ) = 1 := by simp
    rw [hch_self] at hind
    -- Identity: r * choose n r = (n - r + 1) * choose n (r - 1)
    have hbinom_nr : r * n.choose r = (n - r + 1) * n.choose (r - 1) := by
      have h := Nat.add_one_mul_choose_eq n (r - 1)
      have hr1 : r - 1 + 1 = r := by omega
      have hnr1 : n - (r - 1) = n - r + 1 := by omega
      rw [hr1] at h
      have h2 := Nat.choose_mul_succ_eq n (r - 1)
      -- Nat.choose_succ_right_eq: n.choose r * r = n.choose (r - 1) * (n - r + 1)
      have h3 := Nat.choose_succ_right_eq n (r - 1)
      rw [hr1, hnr1] at h3
      linarith
    have hnr_pos : (0 : ℝ) < ((n - r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - r + 1)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hbinom_real : (r : ℝ) * (n.choose r : ℝ) =
        ((n - r + 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
      exact_mod_cast hbinom_nr
    have hpart_real : ((cliques G r r).card : ℝ) +
        ((((Finset.univ : Finset (Fin n)).powersetCard r).filter (· ∉ G)).card : ℝ) =
        (n.choose r : ℝ) := by
      exact_mod_cast hpart
    have hch_m_pos : (0 : ℝ) < ((m - 1).choose (r - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ m - 1)
    have hmul_r : (r : ℝ) * (((((n - m + 1 : ℕ) : ℝ) /
        (((n - r + 1 : ℕ) : ℝ) * ((m - 1).choose (r - 1) : ℝ))) * (n.choose r : ℝ))) =
        (n.choose (r - 1) : ℝ) * ((1 / ((m - 1).choose (r - 1) : ℝ)) * ((n - m + 1 : ℕ) : ℝ)) := by
      have h1 : (r : ℝ) * (((((n - m + 1 : ℕ) : ℝ) /
          (((n - r + 1 : ℕ) : ℝ) * ((m - 1).choose (r - 1) : ℝ))) * (n.choose r : ℝ))) =
          (((n - m + 1 : ℕ) : ℝ) / (((n - r + 1 : ℕ) : ℝ) * ((m - 1).choose (r - 1) : ℝ))) *
            ((r : ℝ) * (n.choose r : ℝ)) := by ring
      rw [h1, hbinom_real]
      field_simp
    nlinarith [hind, hbinom_real, hpart_real, hmul_r]

end DeCaenCombinatorial

/-! ## Section 2: Integral-Geometry Conversion & Gain over v1 Union Bound -/

/-- Fixed-`T` integral-geometry density conversion from de Caen (1983):
on `Δ_T^{(d)}` (volume `T^d / d!`), if the weighted integral satisfies
`1 / choose (m - 1) d ≤ ((d + 1)! / T^d) * vol_L`, then
`1 / ((d + 1) * choose (m - 1) d) ≤ vol_L / (T^d / d!)`. -/
theorem decaen_fixed_T_density (d m : ℕ) (_hd : 2 ≤ d) (_hdm : d < m)
    (T_pow_d vol_L : ℝ) (hTd : 0 < T_pow_d)
    (hint : (1 : ℝ) / ((m - 1).choose d : ℝ) ≤
      (((d + 1).factorial : ℕ) : ℝ) / T_pow_d * vol_L) :
    (1 : ℝ) / (((d + 1 : ℕ) : ℝ) * ((m - 1).choose d : ℝ)) ≤
      vol_L / (T_pow_d / (d.factorial : ℝ)) := by
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hdf_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hfact : (((d + 1).factorial : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ d
  have hvol_eq : vol_L / (T_pow_d / (d.factorial : ℝ)) =
      (1 / ((d + 1 : ℕ) : ℝ)) * ((((d + 1).factorial : ℕ) : ℝ) / T_pow_d * vol_L) := by
    rw [hfact]
    field_simp
  rw [hvol_eq]
  have h1 : (1 : ℝ) / (((d + 1 : ℕ) : ℝ) * ((m - 1).choose d : ℝ)) =
      (1 / ((d + 1 : ℕ) : ℝ)) * ((1 : ℝ) / ((m - 1).choose d : ℝ)) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hint (by positivity)

/-- Exact algebraic gain of the de Caen fixed-`T` bound over the v1 union-bound formula:
`(1 / ((d + 1) * choose (m - 1) d)) / (d! / (descFactorial (m - 1) d * (m - d))) = (m - d) / (d + 1)`. -/
theorem decaen_gain_over_union (d m : ℕ) (hd : 2 ≤ d) (hdm : d < m) :
    ((1 : ℝ) / (((d + 1 : ℕ) : ℝ) * ((m - 1).choose d : ℝ))) /
      ((d.factorial : ℝ) / (((m - 1).descFactorial d : ℝ) * ((m - d : ℕ) : ℝ))) =
    ((m - d : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by
  have hdesc : ((m - 1).descFactorial d : ℝ) =
      (d.factorial : ℝ) * ((m - 1).choose d : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (m - 1) d)
  have hch_pos : (0 : ℝ) < ((m - 1).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ m - 1)
  have hdf_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hmd_pos : (0 : ℝ) < ((m - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - d)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [hdesc]
  field_simp

/-- Sub-simplex supremum density conversion from de Caen (1983):
if the average simplex volume satisfies `T^d / ((d + 1)! * choose (m - 1) d) ≤ c * T^d / (d + 1)!`
(coming from `vol_d(L_d ∩ Δ_s^{(d)}) ≤ c * (s^d / d!)` integrated over `s ∈ [0, T]`),
then `1 / choose (m - 1) d ≤ c`. -/
theorem decaen_sup_density_bound (d m : ℕ) (_hd : 2 ≤ d) (_hdm : d < m)
    (T_pow_d c : ℝ) (hTd : 0 < T_pow_d)
    (havg : T_pow_d / ((((d + 1).factorial : ℕ) : ℝ) * ((m - 1).choose d : ℝ)) ≤
      c * T_pow_d / (((d + 1).factorial : ℕ) : ℝ)) :
    (1 : ℝ) / ((m - 1).choose d : ℝ) ≤ c := by
  have hdf_pos : (0 : ℝ) < (((d + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d + 1)
  have hfac_pos : (0 : ℝ) < T_pow_d / (((d + 1).factorial : ℕ) : ℝ) := div_pos hTd hdf_pos
  have hl : T_pow_d / ((((d + 1).factorial : ℕ) : ℝ) * ((m - 1).choose d : ℝ)) =
      (1 / ((m - 1).choose d : ℝ)) * (T_pow_d / (((d + 1).factorial : ℕ) : ℝ)) := by ring
  have hr : c * T_pow_d / (((d + 1).factorial : ℕ) : ℝ) =
      c * (T_pow_d / (((d + 1).factorial : ℕ) : ℝ)) := by ring
  rw [hl, hr] at havg
  exact le_of_mul_le_mul_right havg hfac_pos

/-! ## Section 3: Certified Concrete Instantiations -/

/-- `(d = 2, m = 27)` (pure Bombieri-Vinogradov): fixed-`T` density `1 / 975`. -/
theorem concrete_d2_m27_fixed_T :
    (1 : ℝ) / (((2 + 1 : ℕ) : ℝ) * ((27 - 1).choose 2 : ℝ)) = 1 / 975 := by
  norm_num [Nat.choose]

/-- `(d = 2, m = 27)`: sub-simplex supremum density `1 / 325`. -/
theorem concrete_d2_m27_sup :
    (1 : ℝ) / ((27 - 1).choose 2 : ℝ) = 1 / 325 := by
  norm_num [Nat.choose]

/-- `(d = 2, m = 27)`: exact gain `25 / 3 > 8` over the v1 union bound `1 / 8125`. -/
theorem concrete_d2_m27_gain :
    ((27 - 2 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) = 25 / 3 ∧
    (8 : ℝ) < ((27 - 2 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ) := by
  constructor <;> norm_num

/-- `(d = 2, m = 26)` (Merikoski): fixed-`T` density `1 / 900`. -/
theorem concrete_d2_m26_fixed_T :
    (1 : ℝ) / (((2 + 1 : ℕ) : ℝ) * ((26 - 1).choose 2 : ℝ)) = 1 / 900 := by
  norm_num [Nat.choose]

/-- `(d = 2, m = 26)`: sub-simplex supremum density `1 / 300`. -/
theorem concrete_d2_m26_sup :
    (1 : ℝ) / ((26 - 1).choose 2 : ℝ) = 1 / 300 := by
  norm_num [Nat.choose]

/-- `(d = 3, m = 63)`: fixed-`T` density `1 / 151280`. -/
theorem concrete_d3_m63_fixed_T :
    (1 : ℝ) / (((3 + 1 : ℕ) : ℝ) * ((63 - 1).choose 3 : ℝ)) = 1 / 151280 := by
  have h : (62 : ℕ).choose 3 = 37820 := by decide
  norm_num [h]

/-- `(d = 3, m = 63)`: sub-simplex supremum density `1 / 37820`. -/
theorem concrete_d3_m63_sup :
    (1 : ℝ) / ((63 - 1).choose 3 : ℝ) = 1 / 37820 := by
  have h : (62 : ℕ).choose 3 = 37820 := by decide
  norm_num [h]

/-- `(d = 3, m = 63)`: exact gain `15` over the v1 union bound `1 / 2269200`. -/
theorem concrete_d3_m63_gain :
    ((63 - 3 : ℕ) : ℝ) / ((3 + 1 : ℕ) : ℝ) = 15 := by
  norm_num

/-- `(d = 4, m = 115)`: fixed-`T` density `1 / 33364380`. -/
theorem concrete_d4_m115_fixed_T :
    (1 : ℝ) / (((4 + 1 : ℕ) : ℝ) * ((115 - 1).choose 4 : ℝ)) = 1 / 33364380 := by
  have h : (114 : ℕ).choose 4 = 6672876 := by decide
  norm_num [h]

/-- `(d = 3, m = 62)` (Chen 1-step BV): fixed-`T` density `1 / 143960`. -/
theorem concrete_d3_m62_fixed_T :
    (1 : ℝ) / (((3 + 1 : ℕ) : ℝ) * ((62 - 1).choose 3 : ℝ)) = 1 / 143960 := by
  have h : (61 : ℕ).choose 3 = 35990 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  norm_num [h]

/-- `(d = 3, m = 62)`: sub-simplex supremum density `1 / 35990`. -/
theorem concrete_d3_m62_sup :
    (1 : ℝ) / ((62 - 1).choose 3 : ℝ) = 1 / 35990 := by
  have h : (61 : ℕ).choose 3 = 35990 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  norm_num [h]

/-- `(d = 4, m = 113)` (Chen 1-step BV): fixed-`T` density `1 / 31054100`. -/
theorem concrete_d4_m113_fixed_T :
    (1 : ℝ) / (((4 + 1 : ℕ) : ℝ) * ((113 - 1).choose 4 : ℝ)) = 1 / 31054100 := by
  have h : (112 : ℕ).choose 4 = 6210820 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  norm_num [h]

/-- `(d = 4, m = 113)`: sub-simplex supremum density `1 / 6210820`. -/
theorem concrete_d4_m113_sup :
    (1 : ℝ) / ((113 - 1).choose 4 : ℝ) = 1 / 6210820 := by
  have h : (112 : ℕ).choose 4 = 6210820 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num [Nat.descFactorial, Nat.factorial]
  norm_num [h]

/-- Certified block-count threshold for Chen 1-step (`0 < C_pair ≤ 39523 / 10000`):
forces `m(2) = 26`, `m(3) = 62`, `m(4) = 113` via `2 / C + (m - 2) / (2 d C) > d`. -/
theorem chen_one_step_block_count_bounds (C : ℝ) (hC0 : 0 < C) (hC : C ≤ 39523 / 10000) :
    (2 : ℝ) < 2 / C + (26 - 2 : ℝ) / (2 * 2 * C) ∧
    (3 : ℝ) < 2 / C + (62 - 2 : ℝ) / (2 * 3 * C) ∧
    (4 : ℝ) < 2 / C + (113 - 2 : ℝ) / (2 * 4 * C) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (2 : ℝ) / C + (26 - 2 : ℝ) / (2 * 2 * C) = 8 / C by ring]
    rw [lt_div_iff₀ hC0]; linarith
  · rw [show (2 : ℝ) / C + (62 - 2 : ℝ) / (2 * 3 * C) = 12 / C by ring]
    rw [lt_div_iff₀ hC0]; linarith
  · rw [show (2 : ℝ) / C + (113 - 2 : ℝ) / (2 * 4 * C) = (127 / 8) / C by ring]
    rw [lt_div_iff₀ hC0]; linarith

/-! ## Section 4: Exact Bathtub Lower Bound for `d = 2, m = 27` -/

/-- Monotonicity of the `d = 2` bathtub profile `h(τ) = 3 τ² - 2 τ³` on `[0, 1]`. -/
theorem bathtub_d2_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    3 * a ^ 2 - 2 * a ^ 3 ≤ 3 * b ^ 2 - 2 * b ^ 3 := by
  have hfactor : (3 * b ^ 2 - 2 * b ^ 3) - (3 * a ^ 2 - 2 * a ^ 3) =
      (b - a) * (a * (3 - 2 * a - b) + b * (3 - 2 * b - a)) := by ring
  have h1 : 0 ≤ b - a := by linarith
  have h2 : 0 ≤ 3 - 2 * a - b := by linarith
  have h3 : 0 ≤ 3 - 2 * b - a := by linarith
  have h4 : 0 ≤ a * (3 - 2 * a - b) + b * (3 - 2 * b - a) := by nlinarith
  nlinarith

/-- Certified rational bathtub witness for `(d = 2, m = 27)`:
for `τ₀ = 100 / 3089`, `3 τ₀² - 2 τ₀³ < 1 / 325` and `1 / 955 < τ₀²`. -/
theorem bathtub_d2_m27_witness :
    (0 : ℝ) ≤ 100 / 3089 ∧ (100 / 3089 : ℝ) ≤ 1 ∧
    3 * (100 / 3089 : ℝ) ^ 2 - 2 * (100 / 3089 : ℝ) ^ 3 < 1 / 325 ∧
    (1 : ℝ) / 955 < (100 / 3089 : ℝ) ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Certified strict rational bathtub lower bound for `(d = 2, m = 27)`:
any `τ ∈ [0, 1]` satisfying `1 / 325 ≤ 3 τ² - 2 τ³` satisfies `1 / 955 < τ²`. -/
theorem bathtub_d2_m27_lower_bound (τ : ℝ) (hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1)
    (hbat : (1 : ℝ) / 325 ≤ 3 * τ ^ 2 - 2 * τ ^ 3) :
    (1 : ℝ) / 955 < τ ^ 2 := by
  have hw := bathtub_d2_m27_witness
  have hτ_gt : (100 / 3089 : ℝ) < τ := by
    by_contra hle
    push Not at hle
    have hmono := bathtub_d2_mono hτ0 hle hw.2.1
    linarith [hw.2.2.1]
  have hsq : (100 / 3089 : ℝ) ^ 2 < τ ^ 2 := by nlinarith [hw.1]
  linarith [hw.2.2.2]

/-- Certified rational bathtub witness for `(d = 2, m = 26)`:
for `τ₀ = 25 / 742`, `3 τ₀² - 2 τ₀³ < 1 / 300` and `1 / 881 < τ₀²`. -/
theorem bathtub_d2_m26_witness :
    (0 : ℝ) ≤ 25 / 742 ∧ (25 / 742 : ℝ) ≤ 1 ∧
    3 * (25 / 742 : ℝ) ^ 2 - 2 * (25 / 742 : ℝ) ^ 3 < 1 / 300 ∧
    (1 : ℝ) / 881 < (25 / 742 : ℝ) ^ 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Certified strict rational bathtub lower bound for `(d = 2, m = 26)`:
any `τ ∈ [0, 1]` satisfying `1 / 300 ≤ 3 τ² - 2 τ³` satisfies `1 / 881 < τ²`. -/
theorem bathtub_d2_m26_lower_bound (τ : ℝ) (hτ0 : 0 ≤ τ) (_hτ1 : τ ≤ 1)
    (hbat : (1 : ℝ) / 300 ≤ 3 * τ ^ 2 - 2 * τ ^ 3) :
    (1 : ℝ) / 881 < τ ^ 2 := by
  have hw := bathtub_d2_m26_witness
  have hτ_gt : (25 / 742 : ℝ) < τ := by
    by_contra hle
    push Not at hle
    have hmono := bathtub_d2_mono hτ0 hle hw.2.1
    linarith [hw.2.2.1]
  have hsq : (25 / 742 : ℝ) ^ 2 < τ ^ 2 := by nlinarith [hw.1]
  linarith [hw.2.2.2]

#print axioms decaen_hypergraph_bound
#print axioms decaen_fixed_T_density
#print axioms decaen_gain_over_union
#print axioms decaen_sup_density_bound
#print axioms concrete_d2_m27_fixed_T
#print axioms concrete_d2_m27_sup
#print axioms concrete_d2_m27_gain
#print axioms concrete_d2_m26_fixed_T
#print axioms concrete_d2_m26_sup
#print axioms concrete_d3_m63_fixed_T
#print axioms concrete_d3_m63_sup
#print axioms concrete_d3_m63_gain
#print axioms concrete_d4_m115_fixed_T
#print axioms concrete_d3_m62_fixed_T
#print axioms concrete_d3_m62_sup
#print axioms concrete_d4_m113_fixed_T
#print axioms concrete_d4_m113_sup
#print axioms chen_one_step_block_count_bounds
#print axioms bathtub_d2_mono
#print axioms bathtub_d2_m27_witness
#print axioms bathtub_d2_m27_lower_bound
#print axioms bathtub_d2_m26_witness
#print axioms bathtub_d2_m26_lower_bound

end TwinPrimes.GapInteriors.DeCaenDensity
