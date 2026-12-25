import TwinPrimes.ParityBarriers.MobiusSelbergThreshold
import Mathlib.Algebra.BigOperators.Fin

/-!
# Truncated Semiprime Non-Erasure & Burnside Composite-Only Selberg `Λ²` Kernel

Extends `MobiusSelbergThreshold` with three main theorems (`0 sorry`, `0 native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Truncated semiprime non-erasure at the exact same threshold `ϑ ≥ 1 - x_max`
   (`no_semiprime_erasure_at_or_above_threshold`)**:
   Every 2-block partition `|π| = 2` is isolated using only pairs `(S₁, S₂)` avoiding the
   global heaviest element `i₀` (`x i₀ = x_max`). Thus at `ϑ ≥ 1 - x_max`, both primes
   (`|π| = 1`) and semiprimes (`|π| = 2`) are unerasable (`w ⊤ = 0`, `w (twoBlockPartition B₁) = 0`).

2. **Exact `ℤ₂ × ℤ₂` symmetry & Burnside upper bound (`selbergPairRow_image_card_le`)**:
   Invariance of `selbergPairRow` under `(S₁, S₂) ↦ (S₂, S₁)` and `(S₁, S₂) ↦ (S₁ᶜ, S₂ᶜ)`
   yields `|image selbergPairRow| ≤ 4^(K-1) + 2^(K-1)` for all `K ≥ 1`.

3. **Bell recurrence & unconditional `K = 12` composite-only kernel
   (`card_setoid_fin_eq_bell`, `bell_12_gt_burnside`, `exists_nonzero_kernel_of_burnside`,
   `exists_composite_only_selberg_kernel_12`)**:
   Since `B_12 = 4_213_597 > 4^11 + 2^11 = 4_196_352`, even the untruncated Selberg `Λ²`
   matrix on `Π_12` has a nonzero rational kernel vector `w`, strictly supported on
   composites with `|π| ≥ 3` (`w ⊤ = 0` and `w (twoBlockPartition B₁) = 0`).
-/

namespace TwinPrimes.ParityBarriers.MobiusSelbergBurnside

open TwinPrimes.ParityBarriers.MobiusDegreeObstruction
open TwinPrimes.ParityBarriers.MobiusSelbergThreshold

/-- Computable Bell numbers `B_n` via `B_{n+1} = ∑_{k : Fin (n + 1)} C(n, k) B_k`. -/
def bell : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1), n.choose k.val * bell k.val

open scoped Classical

noncomputable section

/-! ### Section 1: Truncated semiprime non-erasure at `ϑ ≥ 1 - x_max` -/

lemma twoBlockPartition_compl {K : ℕ} (B₁ : Finset (Fin K)) :
    twoBlockPartition B₁ᶜ = twoBlockPartition B₁ := by
  apply Setoid.ext
  intro a b
  change (a ∈ B₁ᶜ ↔ b ∈ B₁ᶜ) ↔ (a ∈ B₁ ↔ b ∈ B₁)
  simp only [Finset.mem_compl]
  tauto

/-- **No semiprime erasure at or above the sharp LCM threshold `ϑ ≥ 1 - x_max` (all `K ≥ 2`)**:
At the exact same LCM threshold `ϑ ≥ 1 - x_max` where primes become unerasable, every
semiprime (`|π| = 2`) also satisfies `w (twoBlockPartition B₁) = 0`. -/
theorem no_semiprime_erasure_at_or_above_threshold {K : ℕ} {R : Type*} [CommRing R]
    (x : Fin K → ℚ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (x_max ϑ : ℚ) (hi₀ : ∃ i₀ : Fin K, x i₀ = x_max) (hϑ : 1 - x_max ≤ ϑ)
    (B₁ : Finset (Fin K)) (hB₁ : B₁.Nonempty) (hB₁c : B₁ᶜ.Nonempty)
    (w : Setoid (Fin K) → R)
    (hker : ∀ S₁ S₂ : Finset (Fin K), ∑ j ∈ S₁ ∪ S₂, x j ≤ ϑ →
      ∑ π : Setoid (Fin K), w π * (selbergPairRow S₁ S₂ π : R) = 0) :
    w (twoBlockPartition B₁) = 0 := by
  have haux : ∀ (B : Finset (Fin K)) (i₁ i₂ : Fin K),
      i₁ ∈ B → x i₁ = x_max → i₂ ∈ Bᶜ → w (twoBlockPartition B) = 0 := by
    intro B i₁ i₂ hi₁ hxi₁ hi₂
    have hsum_eq :
        w (twoBlockPartition B) =
          ∑ π : Setoid (Fin K), w π * (if π = twoBlockPartition B then (1 : R) else 0) := by
      simp
    rw [hsum_eq]
    have hind :
        ∀ π : Setoid (Fin K),
          (if π = twoBlockPartition B then (1 : R) else 0) =
          ∑ T₁ ∈ (B.erase i₁).powerset, ∑ T₂ ∈ (Bᶜ.erase i₂).powerset,
            (selbergPairRow (T₁ ∪ (Bᶜ \ T₂)) Bᶜ π : R) := by
      intro π
      have hZ := sum_selbergPairRow_semiprime_eq_indicator B i₁ i₂ hi₁ hi₂ π
      have hcast :
          (∑ T₁ ∈ (B.erase i₁).powerset, ∑ T₂ ∈ (Bᶜ.erase i₂).powerset,
            (selbergPairRow (T₁ ∪ (Bᶜ \ T₂)) Bᶜ π : R))
          = ((∑ T₁ ∈ (B.erase i₁).powerset, ∑ T₂ ∈ (Bᶜ.erase i₂).powerset,
            selbergPairRow (T₁ ∪ (Bᶜ \ T₂)) Bᶜ π : ℤ) : R) := by
        simp_rw [Int.cast_sum]
      rw [hcast, hZ]
      by_cases h : π = twoBlockPartition B <;> simp [h]
    simp_rw [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun T₁ hT₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun T₂ _ => ?_
    have hsub : (T₁ ∪ (Bᶜ \ T₂)) ∪ Bᶜ ⊆ Finset.univ.erase i₁ := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
      intro hjeq
      subst hjeq
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at hj
      rcases hj with (h1 | ⟨h2, _⟩) | h3
      · exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h1)).1 rfl
      · exact h2 hi₁
      · exact h3 hi₁
    have hle : ∑ j ∈ (T₁ ∪ (Bᶜ \ T₂)) ∪ Bᶜ, x j ≤ ϑ := by
      have h1 : ∑ j ∈ (T₁ ∪ (Bᶜ \ T₂)) ∪ Bᶜ, x j ≤ ∑ j ∈ Finset.univ.erase i₁, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hx_nonneg j)
      have h2 : ∑ j ∈ Finset.univ.erase i₁, x j + x i₁ = ∑ j : Fin K, x j :=
        Finset.sum_erase_add Finset.univ x (Finset.mem_univ i₁)
      linarith
    exact hker (T₁ ∪ (Bᶜ \ T₂)) Bᶜ hle
  obtain ⟨i₀, hxi₀⟩ := hi₀
  by_cases hi₀B : i₀ ∈ B₁
  · obtain ⟨i₂, hi₂⟩ := hB₁c
    exact haux B₁ i₀ i₂ hi₀B hxi₀ hi₂
  · obtain ⟨i₂, hi₂⟩ := hB₁
    have hi₀Bc : i₀ ∈ B₁ᶜ := Finset.mem_compl.mpr hi₀B
    have hi₂Bcc : i₂ ∈ (B₁ᶜ)ᶜ := by simpa using hi₂
    rw [← twoBlockPartition_compl B₁]
    exact haux B₁ᶜ i₀ i₂ hi₀Bc hxi₀ hi₂Bcc

/-! ### Section 2: Exact `ℤ₂ × ℤ₂` symmetry & Burnside bound `4^(K-1) + 2^(K-1)` -/

lemma selbergPairRow_swap {K : ℕ} (S₁ S₂ : Finset (Fin K)) (π : Setoid (Fin K)) :
    selbergPairRow S₂ S₁ π = selbergPairRow S₁ S₂ π :=
  mul_comm (mobiusDivisorRow S₂ π) (mobiusDivisorRow S₁ π)

lemma blocksIn_card_add_compl {K : ℕ} (π : Setoid (Fin K)) (S : Finset (Fin K))
    (hS : isBlockUnion π S) :
    (blocksIn π S).card + (blocksIn π Sᶜ).card = Fintype.card (Quotient π) := by
  have hdisj : Disjoint (blocksIn π S) (blocksIn π Sᶜ) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
    obtain ⟨a, ha, rfl⟩ := hq1
    obtain ⟨b, hb, hab⟩ := hq2
    have hrel : π a b := Quotient.exact hab.symm
    exact (Finset.mem_compl.mp hb) ((hS a b hrel).mp ha)
  have hunion : blocksIn π S ∪ blocksIn π Sᶜ = Finset.univ := by
    ext q
    simp only [Finset.mem_union, blocksIn, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    by_cases ha : a ∈ S
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, Finset.mem_compl.mpr ha, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

lemma mobiusDivisorRow_compl {K : ℕ} (S : Finset (Fin K)) (π : Setoid (Fin K)) :
    mobiusDivisorRow Sᶜ π = (-1 : ℤ) ^ Fintype.card (Quotient π) * mobiusDivisorRow S π := by
  simp only [mobiusDivisorRow]
  by_cases hS : isBlockUnion π S
  · have hSc : isBlockUnion π Sᶜ := (isBlockUnion_compl π S).mpr hS
    simp only [hS, hSc, ite_true]
    have hadd := blocksIn_card_add_compl π S hS
    calc
      (-1 : ℤ) ^ (blocksIn π Sᶜ).card
          = (-1 : ℤ) ^ (blocksIn π Sᶜ).card *
              ((-1 : ℤ) ^ (blocksIn π S).card * (-1 : ℤ) ^ (blocksIn π S).card) := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = (-1 : ℤ) ^ ((blocksIn π S).card + (blocksIn π Sᶜ).card) *
              (-1 : ℤ) ^ (blocksIn π S).card := by
            rw [← mul_assoc, ← pow_add, add_comm]
      _ = (-1 : ℤ) ^ Fintype.card (Quotient π) * (-1 : ℤ) ^ (blocksIn π S).card := by
            rw [hadd]
  · have hSc : ¬ isBlockUnion π Sᶜ := fun h => hS ((isBlockUnion_compl π S).mp h)
    simp [hS, hSc]

lemma selbergPairRow_compl {K : ℕ} (S₁ S₂ : Finset (Fin K)) (π : Setoid (Fin K)) :
    selbergPairRow S₁ᶜ S₂ᶜ π = selbergPairRow S₁ S₂ π := by
  simp only [selbergPairRow, mobiusDivisorRow_compl]
  set s : ℤ := (-1 : ℤ) ^ Fintype.card (Quotient π)
  have hs2 : s * s = 1 := by
    change (-1 : ℤ) ^ Fintype.card (Quotient π) * (-1 : ℤ) ^ Fintype.card (Quotient π) = 1
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc
    s * mobiusDivisorRow S₁ π * (s * mobiusDivisorRow S₂ π)
        = (s * s) * (mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π) := by
          rw [mul_mul_mul_comm]
    _ = mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π := by rw [hs2, one_mul]

/-- **Exact Burnside upper bound on distinct Selberg `Λ²` rows (all `K ≥ 1`)**:
The image of `selbergPairRow` over all `4^K` pairs `(S₁, S₂)` has cardinality
at most `4^(K-1) + 2^(K-1)`. -/
theorem selbergPairRow_image_card_le {K : ℕ} (hK : 1 ≤ K) :
    (Finset.univ.image
      (fun p : Finset (Fin K) × Finset (Fin K) => selbergPairRow p.1 p.2)).card ≤
      4 ^ (K - 1) + 2 ^ (K - 1) := by
  let f : Finset (Fin K) × Finset (Fin K) → (Setoid (Fin K) → ℤ) :=
    fun p => selbergPairRow p.1 p.2
  let img := Finset.univ.image f
  let Diag : Finset (Finset (Fin K) × Finset (Fin K)) :=
    Finset.univ.filter (fun p => p.1 = p.2)
  let AntiDiag : Finset (Finset (Fin K) × Finset (Fin K)) :=
    Finset.univ.filter (fun p => p.1 = p.2ᶜ)
  have hne_compl : ∀ S : Finset (Fin K), S ≠ Sᶜ := by
    intro S h
    have h0 : (⟨0, hK⟩ : Fin K) ∈ S ↔ (⟨0, hK⟩ : Fin K) ∈ Sᶜ := by rw [← h]
    simp only [Finset.mem_compl] at h0
    tauto
  have hswap : ∀ S₁ S₂ : Finset (Fin K), f (S₂, S₁) = f (S₁, S₂) := by
    intro S₁ S₂; funext π; exact selbergPairRow_swap S₁ S₂ π
  have hcompl : ∀ S₁ S₂ : Finset (Fin K), f (S₁ᶜ, S₂ᶜ) = f (S₁, S₂) := by
    intro S₁ S₂; funext π; exact selbergPairRow_compl S₁ S₂ π
  have hfiber_lb : ∀ r ∈ img,
      4 ≤ (Finset.univ.filter (fun p => f p = r)).card +
          (Diag.filter (fun p => f p = r)).card +
          (AntiDiag.filter (fun p => f p = r)).card := by
    intro r hr
    obtain ⟨⟨S₁, S₂⟩, _, rfl⟩ := Finset.mem_image.mp hr
    by_cases h12 : S₁ = S₂
    · subst h12
      have hne : (S₁, S₁) ≠ (S₁ᶜ, S₁ᶜ) := fun h => hne_compl S₁ (congrArg Prod.fst h)
      have hsubD : ({(S₁, S₁), (S₁ᶜ, S₁ᶜ)} : Finset _) ⊆
          Diag.filter (fun p => f p = f (S₁, S₁)) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            hcompl S₁ S₁⟩
      have hsubU : ({(S₁, S₁), (S₁ᶜ, S₁ᶜ)} : Finset _) ⊆
          Finset.univ.filter (fun p => f p = f (S₁, S₁)) :=
        hsubD.trans (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hcard2 : ({(S₁, S₁), (S₁ᶜ, S₁ᶜ)} : Finset _).card = 2 := Finset.card_pair hne
      have hU := Finset.card_le_card hsubU
      have hD := Finset.card_le_card hsubD
      omega
    · by_cases h12c : S₁ = S₂ᶜ
      · subst h12c
        have hne : (S₂ᶜ, S₂) ≠ (S₂, S₂ᶜ) := fun h => hne_compl S₂ (congrArg Prod.fst h).symm
        have hsubA : ({(S₂ᶜ, S₂), (S₂, S₂ᶜ)} : Finset _) ⊆
            AntiDiag.filter (fun p => f p = f (S₂ᶜ, S₂)) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (compl_compl S₂).symm⟩,
               hswap S₂ᶜ S₂⟩
        have hsubU : ({(S₂ᶜ, S₂), (S₂, S₂ᶜ)} : Finset _) ⊆
            Finset.univ.filter (fun p => f p = f (S₂ᶜ, S₂)) :=
          hsubA.trans (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        have hcard2 : ({(S₂ᶜ, S₂), (S₂, S₂ᶜ)} : Finset _).card = 2 := Finset.card_pair hne
        have hU := Finset.card_le_card hsubU
        have hA := Finset.card_le_card hsubA
        omega
      · have hne1 : (S₁, S₂) ≠ (S₂, S₁) := fun h => h12 (congrArg Prod.fst h)
        have hne2 : (S₁, S₂) ≠ (S₁ᶜ, S₂ᶜ) := fun h => hne_compl S₁ (congrArg Prod.fst h)
        have hne3 : (S₁, S₂) ≠ (S₂ᶜ, S₁ᶜ) := fun h => h12c (congrArg Prod.fst h)
        have hne4 : (S₂, S₁) ≠ (S₁ᶜ, S₂ᶜ) := fun h =>
          h12c (by have := congrArg Prod.snd h; simpa using this)
        have hne5 : (S₂, S₁) ≠ (S₂ᶜ, S₁ᶜ) := fun h => hne_compl S₂ (congrArg Prod.fst h)
        have hne6 : (S₁ᶜ, S₂ᶜ) ≠ (S₂ᶜ, S₁ᶜ) := fun h =>
          h12 (by have := congrArg Prod.fst h; exact compl_inj_iff.mp this)
        let Q : Finset (Finset (Fin K) × Finset (Fin K)) :=
          {(S₁, S₂), (S₂, S₁), (S₁ᶜ, S₂ᶜ), (S₂ᶜ, S₁ᶜ)}
        have hQcard : Q.card = 4 := by
          simp only [Q, Finset.card_insert_of_notMem, Finset.card_singleton,
            Finset.mem_insert, Finset.mem_singleton, not_or,
            hne1, hne2, hne3, hne4, hne5, hne6, not_false_eq_true, and_self]
        have hsubU : Q ⊆ Finset.univ.filter (fun p => f p = f (S₁, S₂)) := by
          intro p hp
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hp with rfl | rfl | rfl | rfl
          · rfl
          · exact hswap S₁ S₂
          · exact hcompl S₁ S₂
          · rw [hswap, hcompl]
        have hU := Finset.card_le_card hsubU
        omega
  have hsum_lb :
      4 * img.card ≤
        (∑ r ∈ img, (Finset.univ.filter (fun p => f p = r)).card) +
        (∑ r ∈ img, (Diag.filter (fun p => f p = r)).card) +
        (∑ r ∈ img, (AntiDiag.filter (fun p => f p = r)).card) := by
    calc
      4 * img.card = ∑ _r ∈ img, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ img,
            ((Finset.univ.filter (fun p => f p = r)).card +
             (Diag.filter (fun p => f p = r)).card +
             (AntiDiag.filter (fun p => f p = r)).card) :=
        Finset.sum_le_sum hfiber_lb
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hpart : ∀ (A : Finset (Finset (Fin K) × Finset (Fin K))),
      ∑ r ∈ img, (A.filter (fun p => f p = r)).card = A.card := by
    intro A
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hpA, _⟩; exact hpA
      · intro hpA; exact ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p), hpA, rfl⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hpart Finset.univ, hpart Diag, hpart AntiDiag] at hsum_lb
  have hUcard : (Finset.univ : Finset (Finset (Fin K) × Finset (Fin K))).card = 4 ^ K := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      ← mul_pow]
    rfl
  have hDcard : Diag.card = 2 ^ K := by
    have heq : Diag = Finset.univ.image (fun S : Finset (Fin K) => (S, S)) := by
      ext ⟨S₁, S₂⟩
      simp only [Diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro h; exact ⟨S₁, rfl, h⟩
      · rintro ⟨S, rfl, rfl⟩; rfl
    rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hAcard : AntiDiag.card = 2 ^ K := by
    have heq : AntiDiag = Finset.univ.image (fun S : Finset (Fin K) => (Sᶜ, S)) := by
      ext ⟨S₁, S₂⟩
      simp only [AntiDiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro h; exact ⟨S₂, h.symm, rfl⟩
      · rintro ⟨S, rfl, rfl⟩; rfl
    rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [hUcard, hDcard, hAcard] at hsum_lb
  have h4 : 4 ^ K = 4 * 4 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ, mul_comm]
  have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ, mul_comm]
  change img.card ≤ 4 ^ (K - 1) + 2 ^ (K - 1)
  omega

/-! ### Section 3: Bell recurrence, elementary kernel existence, and unconditional `K = 12` -/

/-- Equivalence of `Setoid` types induced by an equivalence of base types. -/
def setoidCongr {α β : Type*} (e : α ≃ β) : Setoid α ≃ Setoid β where
  toFun π :=
    { r := fun x y => π (e.symm x) (e.symm y)
      iseqv :=
        { refl := fun x => π.iseqv.refl _
          symm := fun h => π.iseqv.symm h
          trans := fun h1 h2 => π.iseqv.trans h1 h2 } }
  invFun ρ :=
    { r := fun x y => ρ (e x) (e y)
      iseqv :=
        { refl := fun x => ρ.iseqv.refl _
          symm := fun h => ρ.iseqv.symm h
          trans := fun h1 h2 => ρ.iseqv.trans h1 h2 } }
  left_inv π := by
    apply Setoid.ext; intro a b; change π (e.symm (e a)) (e.symm (e b)) ↔ π a b; simp
  right_inv ρ := by
    apply Setoid.ext; intro a b; change ρ (e (e.symm a)) (e (e.symm b)) ↔ ρ a b; simp

/-- Forward map of `setoidFinSuccEquiv`: separates out the block of `Fin.last n`. -/
def setoidFinSuccToFun (n : ℕ) (π : Setoid (Fin (n + 1))) :
    Σ S : Finset (Fin n), Setoid {i : Fin n // i ∈ S} :=
  ⟨Finset.univ.filter (fun i : Fin n => ¬ π i.castSucc (Fin.last n)),
    { r := fun a b => π a.1.castSucc b.1.castSucc
      iseqv :=
        { refl := fun _ => π.iseqv.refl _
          symm := fun h => π.iseqv.symm h
          trans := fun h1 h2 => π.iseqv.trans h1 h2 } }⟩

/-- Inverse map of `setoidFinSuccEquiv`. -/
def setoidFinSuccInvFun (n : ℕ)
    (x : Σ S : Finset (Fin n), Setoid {i : Fin n // i ∈ S}) :
    Setoid (Fin (n + 1)) :=
  { r := fun a b =>
      (¬ (∃ h : a.val < n, (⟨a.val, h⟩ : Fin n) ∈ x.1) ∧
       ¬ (∃ h : b.val < n, (⟨b.val, h⟩ : Fin n) ∈ x.1)) ∨
      ∃ (ha : a.val < n) (hb : b.val < n)
        (hma : (⟨a.val, ha⟩ : Fin n) ∈ x.1) (hmb : (⟨b.val, hb⟩ : Fin n) ∈ x.1),
        x.2 ⟨⟨a.val, ha⟩, hma⟩ ⟨⟨b.val, hb⟩, hmb⟩
    iseqv :=
      { refl := fun a => by
          by_cases h : ∃ ha : a.val < n, (⟨a.val, ha⟩ : Fin n) ∈ x.1
          · obtain ⟨ha, hma⟩ := h
            exact Or.inr ⟨ha, ha, hma, hma, x.2.iseqv.refl _⟩
          · exact Or.inl ⟨h, h⟩
        symm := by
          rintro a b (⟨ha, hb⟩ | ⟨ha, hb, hma, hmb, hρ⟩)
          · exact Or.inl ⟨hb, ha⟩
          · exact Or.inr ⟨hb, ha, hmb, hma, x.2.iseqv.symm hρ⟩
        trans := by
          rintro a b c (⟨ha, hb⟩ | ⟨ha, hb, hma, hmb, hρ1⟩)
            (⟨hb', hc⟩ | ⟨hb', hc, hmb', hmc, hρ2⟩)
          · exact Or.inl ⟨ha, hc⟩
          · exact (hb ⟨hb', hmb'⟩).elim
          · exact (hb' ⟨hb, hmb⟩).elim
          · exact Or.inr ⟨ha, hc, hma, hmc, x.2.iseqv.trans hρ1 hρ2⟩ } }

/-- Decomposition of `Setoid (Fin (n + 1))` by separating out the block of `Fin.last n`. -/
def setoidFinSuccEquiv (n : ℕ) :
    Setoid (Fin (n + 1)) ≃ Σ S : Finset (Fin n), Setoid {i : Fin n // i ∈ S} where
  toFun := setoidFinSuccToFun n
  invFun := setoidFinSuccInvFun n
  left_inv π := by
    apply Setoid.ext
    intro a b
    have hlt_or_last : ∀ u : Fin (n + 1), ¬ u.val < n → u = Fin.last n := by
      intro u hu
      exact Fin.ext (by have := u.isLt; simp only [Fin.val_last]; omega)
    change (setoidFinSuccInvFun n (setoidFinSuccToFun n π)).r a b ↔ π a b
    unfold setoidFinSuccInvFun setoidFinSuccToFun
    dsimp only
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb, hma, hmb, hρ⟩)
      · have ha' : π a (Fin.last n) := by
          by_cases hlt : a.val < n
          · have hmem : (⟨a.val, hlt⟩ : Fin n) ∉
                Finset.univ.filter (fun i : Fin n => ¬ π i.castSucc (Fin.last n)) :=
              fun hm => ha ⟨hlt, hm⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
            have heq : (⟨a.val, hlt⟩ : Fin n).castSucc = a := Fin.ext rfl
            rwa [heq] at hmem
          · rw [hlt_or_last a hlt]
        have hb' : π b (Fin.last n) := by
          by_cases hlt : b.val < n
          · have hmem : (⟨b.val, hlt⟩ : Fin n) ∉
                Finset.univ.filter (fun i : Fin n => ¬ π i.castSucc (Fin.last n)) :=
              fun hm => hb ⟨hlt, hm⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hmem
            have heq : (⟨b.val, hlt⟩ : Fin n).castSucc = b := Fin.ext rfl
            rwa [heq] at hmem
          · rw [hlt_or_last b hlt]
        exact π.iseqv.trans ha' (π.iseqv.symm hb')
      · have hρ' : π (⟨a.val, ha⟩ : Fin n).castSucc (⟨b.val, hb⟩ : Fin n).castSucc := hρ
        have heqa : (⟨a.val, ha⟩ : Fin n).castSucc = a := Fin.ext rfl
        have heqb : (⟨b.val, hb⟩ : Fin n).castSucc = b := Fin.ext rfl
        rwa [heqa, heqb] at hρ'
    · intro hab
      by_cases ha : π a (Fin.last n)
      · have hb : π b (Fin.last n) := π.iseqv.trans (π.iseqv.symm hab) ha
        left
        constructor
        · rintro ⟨hlt, hm⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have heq : (⟨a.val, hlt⟩ : Fin n).castSucc = a := Fin.ext rfl
          exact hm (by rwa [heq])
        · rintro ⟨hlt, hm⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have heq : (⟨b.val, hlt⟩ : Fin n).castSucc = b := Fin.ext rfl
          exact hm (by rwa [heq])
      · have hb : ¬ π b (Fin.last n) := fun hb => ha (π.iseqv.trans hab hb)
        have hal : a.val < n := by
          by_contra h
          exact ha (hlt_or_last a h ▸ π.iseqv.refl _)
        have hbl : b.val < n := by
          by_contra h
          exact hb (hlt_or_last b h ▸ π.iseqv.refl _)
        have hma : (⟨a.val, hal⟩ : Fin n) ∈
            Finset.univ.filter (fun i : Fin n => ¬ π i.castSucc (Fin.last n)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨a.val, hal⟩ : Fin n).castSucc = a := Fin.ext rfl
          rwa [heq]
        have hmb : (⟨b.val, hbl⟩ : Fin n) ∈
            Finset.univ.filter (fun i : Fin n => ¬ π i.castSucc (Fin.last n)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : (⟨b.val, hbl⟩ : Fin n).castSucc = b := Fin.ext rfl
          rwa [heq]
        right
        refine ⟨hal, hbl, hma, hmb, ?_⟩
        change π (⟨a.val, hal⟩ : Fin n).castSucc (⟨b.val, hbl⟩ : Fin n).castSucc
        have heqa : (⟨a.val, hal⟩ : Fin n).castSucc = a := Fin.ext rfl
        have heqb : (⟨b.val, hbl⟩ : Fin n).castSucc = b := Fin.ext rfl
        rwa [heqa, heqb]
  right_inv x := by
    rcases x with ⟨S, ρ⟩
    have hS : (setoidFinSuccToFun n (setoidFinSuccInvFun n ⟨S, ρ⟩)).1 = S := by
      ext i
      change i ∈ Finset.univ.filter (fun i : Fin n =>
        ¬ (setoidFinSuccInvFun n ⟨S, ρ⟩).r i.castSucc (Fin.last n)) ↔ i ∈ S
      unfold setoidFinSuccInvFun
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_last,
        lt_self_iff_false, IsEmpty.exists_iff, not_false_eq_true, and_true]
      constructor
      · intro h
        by_contra hni
        exact h (Or.inl fun ⟨_, hm⟩ => hni hm)
      · intro hm h
        rcases h with h1 | ⟨_, h2⟩
        · exact h1 ⟨i.isLt, hm⟩
        · exact h2
    have h2 : (hS ▸ (setoidFinSuccToFun n (setoidFinSuccInvFun n ⟨S, ρ⟩)).2 :
        Setoid {i : Fin n // i ∈ S}) = ρ := by
      apply Setoid.ext
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      have hrec : ∀ (T : Finset (Fin n)) (hT : T = S)
          (σ : Setoid {i : Fin n // i ∈ T}) (u v : {i : Fin n // i ∈ S}),
          (hT ▸ σ : Setoid {i : Fin n // i ∈ S}) u v ↔
            σ ⟨u.1, hT ▸ u.2⟩ ⟨v.1, hT ▸ v.2⟩ := by
        intro T hT; subst hT; intro σ u v; rfl
      rw [hrec _ hS]
      change (setoidFinSuccInvFun n ⟨S, ρ⟩).r a.castSucc b.castSucc ↔ ρ ⟨a, ha⟩ ⟨b, hb⟩
      unfold setoidFinSuccInvFun
      dsimp only
      constructor
      · rintro (⟨hna, _⟩ | ⟨ha', hb', hma, hmb, hρ⟩)
        · exact (hna ⟨a.isLt, ha⟩).elim
        · exact hρ
      · intro hρ
        exact Or.inr ⟨a.isLt, b.isLt, ha, hb, hρ⟩
    have hsigma : ∀ (T : Finset (Fin n)) (hT : T = S)
        (σ : Setoid {i : Fin n // i ∈ T}),
        (hT ▸ σ : Setoid {i : Fin n // i ∈ S}) = ρ →
        (⟨T, σ⟩ : Σ U : Finset (Fin n), Setoid {i : Fin n // i ∈ U}) = ⟨S, ρ⟩ := by
      intro T hT; subst hT; intro σ h; subst h; rfl
    exact hsigma _ hS _ h2

/-- Exact cardinality of the partition lattice `Π_n`: `|Setoid (Fin n)| = bell n`. -/
theorem card_setoid_fin_eq_bell (n : ℕ) :
    Fintype.card (Setoid (Fin n)) = bell n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [bell]
      have : Subsingleton (Setoid (Fin 0)) := ⟨fun a b => Setoid.ext fun i => i.elim0⟩
      have : Unique (Setoid (Fin 0)) := uniqueOfSubsingleton ⊥
      exact Fintype.card_unique
    | succ n =>
      rw [Fintype.card_congr (setoidFinSuccEquiv n), Fintype.card_sigma, bell]
      have hterm : ∀ S : Finset (Fin n),
          Fintype.card (Setoid {i : Fin n // i ∈ S}) = bell S.card := by
        intro S
        have he : {i : Fin n // i ∈ S} ≃ Fin S.card :=
          Fintype.equivFinOfCardEq (Fintype.card_coe S)
        have hlt : S.card < n + 1 :=
          Nat.lt_succ_of_le (by simpa using S.card_le_univ)
        rw [Fintype.card_congr (setoidCongr he), ih S.card hlt]
      simp_rw [hterm]
      calc
        ∑ S : Finset (Fin n), bell S.card
            = ∑ k : Fin (n + 1),
                ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)), bell S.card := by
              rw [← Finset.sum_biUnion]
              · congr 1
                ext S
                simp only [Finset.mem_univ, Finset.mem_biUnion,
                  Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
                exact ⟨⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩, rfl⟩
              · intro k₁ _ k₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro S h1 h2
                exact hne (Fin.ext ((Finset.mem_powersetCard.mp h1).2.symm.trans
                  (Finset.mem_powersetCard.mp h2).2))
        _ = ∑ k : Fin (n + 1), n.choose k.val * bell k.val := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hcongr : ∑ S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)),
                  bell S.card =
                  ∑ _S ∈ Finset.powersetCard k.val (Finset.univ : Finset (Fin n)), bell k.val :=
                Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin]
              rfl

/-- For `K = 12`, `B_12 = 4_213_597 > 4^11 + 2^11 = 4_196_352`. -/
theorem bell_12_gt_burnside :
    4 ^ 11 + 2 ^ 11 < Fintype.card (Setoid (Fin 12)) := by
  rw [card_setoid_fin_eq_bell]
  have h0 : bell 0 = 1 := by rw [bell]
  have h1 : bell 1 = 1 := by rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0]; decide
  have h2 : bell 2 = 2 := by rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1]; decide
  have h3 : bell 3 = 5 := by rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2]; decide
  have h4 : bell 4 = 15 := by rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3]; decide
  have h5 : bell 5 = 52 := by rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4]; decide
  have h6 : bell 6 = 203 := by rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5]; decide
  have h7 : bell 7 = 877 := by rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6]; decide
  have h8 : bell 8 = 4140 := by
    rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7]; decide
  have h9 : bell 9 = 21147 := by
    rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8]; decide
  have h10 : bell 10 = 115975 := by
    rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]; decide
  have h11 : bell 11 = 678570 := by
    rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]; decide
  have h12 : bell 12 = 4213597 := by
    rw [bell]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; decide
  rw [h12]
  decide

/-- Elementary Gaussian elimination: any `α × β` rational matrix with `|α| < |β|`
has a nonzero right-kernel vector `w : β → ℚ`. -/
lemma exists_nonzero_ker_of_card_lt {α β : Type} [Fintype α] [Fintype β]
    (M : α → β → ℚ) (hlt : Fintype.card α < Fintype.card β) :
    ∃ w : β → ℚ, w ≠ 0 ∧ ∀ a : α, ∑ b : β, w b * M a b = 0 := by
  suffices h : ∀ n : ℕ, ∀ {α β : Type} [Fintype α] [Fintype β]
      (M : α → β → ℚ), Fintype.card α = n → n < Fintype.card β →
      ∃ w : β → ℚ, w ≠ 0 ∧ ∀ a : α, ∑ b : β, w b * M a b = 0 from
    h (Fintype.card α) M rfl hlt
  intro n
  induction n with
  | zero =>
    intro α β _ _ M hcard hlt
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have hne : Nonempty β := Fintype.card_pos_iff.mp hlt
    obtain ⟨b₀⟩ := hne
    refine ⟨fun b => if b = b₀ then 1 else 0, ?_, fun a => (IsEmpty.false a).elim⟩
    intro hw
    have h0 : (if b₀ = b₀ then (1 : ℚ) else 0) = 0 := congrFun hw b₀
    simp at h0
  | succ n ih =>
    intro α β _ _ M hcard hlt
    have hαpos : 0 < Fintype.card α := by omega
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hαpos
    by_cases hall0 : ∀ b : β, M a₀ b = 0
    · let α' := {a : α // ¬ a = a₀}
      have hcard' : Fintype.card α' = n := by
        have h1 : Fintype.card {a : α // ¬ a = a₀} = Fintype.card α - 1 := by
          simp [Fintype.card_subtype_compl]
        change Fintype.card {a : α // ¬ a = a₀} = n
        omega
      obtain ⟨w, hw_ne, hw_ker⟩ := ih (fun (a : α') b => M a.1 b) hcard' (by omega)
      refine ⟨w, hw_ne, fun a => ?_⟩
      by_cases ha : a = a₀
      · subst ha; simp [hall0]
      · exact hw_ker ⟨a, ha⟩
    · push Not at hall0
      obtain ⟨b₀, hb₀⟩ := hall0
      let α' := {a : α // ¬ a = a₀}
      let β' := {b : β // ¬ b = b₀}
      have hcardα' : Fintype.card α' = n := by
        have h1 : Fintype.card {a : α // ¬ a = a₀} = Fintype.card α - 1 := by
          simp [Fintype.card_subtype_compl]
        change Fintype.card {a : α // ¬ a = a₀} = n
        omega
      have hcardβ' : n < Fintype.card β' := by
        have h1 : Fintype.card {b : β // ¬ b = b₀} = Fintype.card β - 1 := by
          simp [Fintype.card_subtype_compl]
        change n < Fintype.card {b : β // ¬ b = b₀}
        omega
      let M' : α' → β' → ℚ := fun a b =>
        M a.1 b.1 - (M a.1 b₀ / M a₀ b₀) * M a₀ b.1
      obtain ⟨w', hw'_ne, hw'_ker⟩ := ih M' hcardα' hcardβ'
      let c₀ : ℚ := -(∑ b : β', w' b * M a₀ b.1) / M a₀ b₀
      let w : β → ℚ := fun b => if hb : b = b₀ then c₀ else w' ⟨b, hb⟩
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hw'_ne
        funext b
        have h1 : w b.1 = 0 := congrFun hw0 b.1
        simp [w, b.2] at h1
        exact h1
      have hsplit : ∀ f : β → ℚ,
          ∑ b : β, f b = f b₀ + ∑ b : β', f b.1 := by
        intro f
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b₀)]
        congr 1
        symm
        refine Finset.sum_nbij (fun b : β' => b.1) ?_ ?_ ?_ ?_
        · intro b _; exact Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩
        · intro b₁ _ b₂ _ h; exact Subtype.ext h
        · intro b hb
          exact ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩
        · intro b _; rfl
      refine ⟨w, hw_ne, fun a => ?_⟩
      rw [hsplit (fun b => w b * M a b)]
      have hw_rest : ∑ b : β', w b.1 * M a b.1 = ∑ b : β', w' b * M a b.1 :=
        Finset.sum_congr rfl fun ⟨b, hb⟩ _ => by simp [w, hb]
      rw [hw_rest]
      have hwb0 : w b₀ = c₀ := by simp [w]
      rw [hwb0]
      by_cases ha : a = a₀
      · subst ha
        dsimp only [c₀]
        rw [div_mul_cancel₀ _ hb₀, neg_add_cancel]
      · have h0 := hw'_ker ⟨a, ha⟩
        dsimp only [M'] at h0
        have hexp :
            ∑ b : β', w' b * (M a b.1 - M a b₀ / M a₀ b₀ * M a₀ b.1) =
              (∑ b : β', w' b * M a b.1) -
                (M a b₀ / M a₀ b₀) * (∑ b : β', w' b * M a₀ b.1) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_left_comm]
        rw [hexp] at h0
        have hc₀ : c₀ * M a b₀ = -(M a b₀ / M a₀ b₀) * (∑ b : β', w' b * M a₀ b.1) := by
          dsimp only [c₀]
          rw [neg_div, neg_mul, neg_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
        rw [hc₀]
        linarith

/-- **Burnside composite-kernel existence theorem (general `K ≥ 1`)**:
Whenever `4^(K-1) + 2^(K-1) < |Π_K|`, there exists a nonzero rational weight `w : Π_K → ℚ`
annihilating all untruncated Selberg `Λ²` rows, and every such `w` vanishes on primes
(`w ⊤ = 0`) and on all semiprimes (`w (twoBlockPartition B₁) = 0`). -/
theorem exists_nonzero_kernel_of_burnside {K : ℕ} (hK : 1 ≤ K)
    (hgt : 4 ^ (K - 1) + 2 ^ (K - 1) < Fintype.card (Setoid (Fin K))) :
    ∃ w : Setoid (Fin K) → ℚ,
      w ≠ 0 ∧
      (∀ S₁ S₂ : Finset (Fin K),
        ∑ π : Setoid (Fin K), w π * (selbergPairRow S₁ S₂ π : ℚ) = 0) ∧
      w ⊤ = 0 ∧
      (∀ B₁ : Finset (Fin K), B₁.Nonempty → B₁ᶜ.Nonempty →
        w (twoBlockPartition B₁) = 0) := by
  let img := Finset.univ.image
    (fun p : Finset (Fin K) × Finset (Fin K) => selbergPairRow p.1 p.2)
  have hlt : Fintype.card {r // r ∈ img} < Fintype.card (Setoid (Fin K)) := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (selbergPairRow_image_card_le hK) hgt
  obtain ⟨w, hw_ne, hw_ker⟩ :=
    exists_nonzero_ker_of_card_lt (fun (r : {r // r ∈ img}) (π : Setoid (Fin K)) => (r.1 π : ℚ)) hlt
  have hker_all : ∀ S₁ S₂ : Finset (Fin K),
      ∑ π : Setoid (Fin K), w π * (selbergPairRow S₁ S₂ π : ℚ) = 0 := by
    intro S₁ S₂
    have hmem : selbergPairRow S₁ S₂ ∈ img :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (S₁, S₂))
    exact hw_ker ⟨selbergPairRow S₁ S₂, hmem⟩
  have hw_top : w ⊤ = 0 := by
    have hsum_eq : w ⊤ = ∑ π : Setoid (Fin K), w π * (if π = ⊤ then (1 : ℚ) else 0) := by simp
    rw [hsum_eq]
    have hind : ∀ π : Setoid (Fin K),
        (if π = ⊤ then (1 : ℚ) else 0) =
          ∑ S ∈ (Finset.univ.erase (⟨0, hK⟩ : Fin K)).powerset,
            (selbergPairRow S ∅ π : ℚ) := by
      intro π
      have hZ := sum_mobiusDivisorRow_avoiding_eq_prime_indicator (⟨0, hK⟩ : Fin K) π
      have hcast :
          (∑ S ∈ (Finset.univ.erase (⟨0, hK⟩ : Fin K)).powerset,
            (selbergPairRow S ∅ π : ℚ)) =
          ((∑ S ∈ (Finset.univ.erase (⟨0, hK⟩ : Fin K)).powerset,
            mobiusDivisorRow S π : ℤ) : ℚ) := by
        simp_rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        have heq : selbergPairRow S ∅ π = mobiusDivisorRow S π := by
          simp only [selbergPairRow, mobiusDivisorRow]
          have hempty : isBlockUnion π ∅ := fun _ _ _ => by simp
          have hcard0 : (blocksIn π ∅).card = 0 := by
            rw [Finset.card_eq_zero]
            ext q
            simp [blocksIn]
          simp [hempty, hcard0]
        rw [heq]
      rw [hcast, hZ]
      by_cases h : π = ⊤ <;> simp [h]
    simp_rw [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun S _ => hker_all S ∅
  have hw_semi : ∀ B₁ : Finset (Fin K), B₁.Nonempty → B₁ᶜ.Nonempty →
      w (twoBlockPartition B₁) = 0 := by
    intro B₁ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
    exact no_semiprime_erasure_untruncated B₁ i₁ i₂ hi₁ hi₂ w hker_all
  exact ⟨w, hw_ne, hker_all, hw_top, hw_semi⟩

/-- **Unconditional `K = 12` composite-only Selberg `Λ²` kernel theorem**:
On `Π_12`, even the untruncated Selberg `Λ²` matrix has a nonzero rational kernel vector
`w : Π_12 → ℚ`, strictly confined to composites with `|π| ≥ 3` (`w ⊤ = 0` and
`w (twoBlockPartition B₁) = 0`). -/
theorem exists_composite_only_selberg_kernel_12 :
    ∃ w : Setoid (Fin 12) → ℚ,
      w ≠ 0 ∧
      (∀ S₁ S₂ : Finset (Fin 12),
        ∑ π : Setoid (Fin 12), w π * (selbergPairRow S₁ S₂ π : ℚ) = 0) ∧
      w ⊤ = 0 ∧
      (∀ B₁ : Finset (Fin 12), B₁.Nonempty → B₁ᶜ.Nonempty →
        w (twoBlockPartition B₁) = 0) :=
  exists_nonzero_kernel_of_burnside (by decide) bell_12_gt_burnside

#print axioms no_semiprime_erasure_at_or_above_threshold
#print axioms selbergPairRow_swap
#print axioms selbergPairRow_compl
#print axioms selbergPairRow_image_card_le
#print axioms card_setoid_fin_eq_bell
#print axioms bell_12_gt_burnside
#print axioms exists_nonzero_ker_of_card_lt
#print axioms exists_nonzero_kernel_of_burnside
#print axioms exists_composite_only_selberg_kernel_12

end

end TwinPrimes.ParityBarriers.MobiusSelbergBurnside
