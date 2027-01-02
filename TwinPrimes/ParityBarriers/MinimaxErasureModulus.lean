import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact Minimax Continuity Modulus for Prime Erasure on `Π_K`

Formalizes the exact minimax continuity modulus for prime erasure on the partition lattice `Π_K`
in pure Lean 4 with zero `sorry`, zero `native_decide`, and standard axioms only
(`[propext, Classical.choice, Quot.sound]`).

Definitions of `isBlockUnion`, `blocksIn`, `mobiusDivisorRow`, `unionOfBlocks`,
`twoBlockPartition`, and `sum_mobiusDivisorRow_avoiding_eq_prime_indicator` are aligned
verbatim with `TwinPrimes.ParityBarriers.MobiusSelbergThreshold`.

## Statement
Fix `K ≥ 2` labeled atoms `Fin K` with positive masses `x : Fin K → ℝ` summing to `1`,
a maximizer `i₀` (`∀ i, x i ≤ x i₀`), a threshold `1 - x i₀ ≤ θ < 1`, and `ε ≥ 0`.
Set `N = 2^(K - 1) - 1` (the exact count of proper bipartitions of `Fin K`).

For every pair of probability distributions `Pr₁, Pr₂ : Setoid (Fin K) → ℝ`:
- **Upper bound (`erasure_modulus_upper_bound`)**: if `|E₁[r_S] - E₂[r_S]| ≤ ε` for every
  singleton row `r_S` with `∑_{i ∈ S} x i ≤ θ`, then
  `|Pr₁ ⊤ - Pr₂ ⊤| ≤ min 1 (N * ε)`.
- **Lower bound / explicit witness (`erasure_modulus_witness`)**: taking `Pr₁ = δ_⊤` and
  `Pr₂ = (1 - t) δ_⊤ + (t / N) ∑_{τ ∈ properBipartitions K} δ_τ` with `t = min 1 (N * ε)`,
  every finite product `∏_{S ∈ L} r_S` with `∑_{i ∈ ⋃_{S ∈ L} S} x i ≤ θ` satisfies
  `|E₁[∏ r_S] - E₂[∏ r_S]| ≤ ε`, while `|Pr₁ ⊤ - Pr₂ ⊤| = min 1 (N * ε)`.
- **Exact minimax modulus (`minimax_erasure_modulus_isGreatest`,
  `minimax_erasure_modulus_sSup`)**:
  `sup |Pr₁ ⊤ - Pr₂ ⊤| = min 1 ((2^(K - 1) - 1) * ε)`.
- **Corollaries**:
  - `common_reading_sensor_error`: the same witness fits a common sensor reading `±δ`
    with `ε = 2 * δ`.
  - `cut_removal_indistinguishable`: removing both rows `r_A, r_{Aᶜ}` of a cut `τ` and all
    products containing them lets `δ_τ` imitate `δ_⊤` with zero error on all remaining
    admissible products.
  - `restricted_transport_min_cost`: restricting transport from `⊤` to `M` proper
    bipartitions (`M ≥ 1`) with total mass `t ∈ [0, 1]` yields minimum max-norm row cost
    `t / M`, attained by equipartition.
  - `k6_bipartition_counts` & `k6_epsilon_one_over_32`: for `K = 6`, `x_i = 1/6`,
    counts are `31` total, `25` SMART (`u = 4.30` and `u = 3.86`), `10` CORE (`u = 2.5`),
    and at `ε = 1/32` the exact minimax modulus is `31/32`.

## Structural verification of the necessity proof
For any finite list `L` of subsets with union mass `∑_{i ∈ ⋃_{S ∈ L} S} x i ≤ θ < 1`:
- Every `S ∈ L` is a strict subset of `univ` (since `∑_{univ} x i = 1 > θ`).
- If every `S ∈ L` is empty, `∏_{S ∈ L} r_S ≡ 1`, so `E₁ = E₂ = 1` (error `0 ≤ ε`).
- If some `S₀ ∈ L` is nonempty, then `∅ ⊂ S₀ ⊂ univ`, so `r_{S₀}(⊤) = 0` and on proper
  bipartitions `τ`, `r_{S₀}(τ) ≠ 0 ↔ τ = twoBlockPartition S₀`.
  Hence the product vanishes on `⊤` AND on every proper bipartition `τ ≠ twoBlockPartition S₀`,
  and satisfies `|∏ r_S| ≤ 1` everywhere (even if `S` is repeated, e.g. `r_S * r_S`, or if
  two nonempty sets `S₁, S₂` differ, in which case it vanishes on ALL bipartitions!).
  Thus the necessity proof holds cleanly for all `x_i ≥ 0` (not only `x_i > 0`).

@domain ParityBarriers
@role minimax-erasure-continuity-modulus
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Algebra.Order.Archimedean.Real.Basic, Mathlib.Data.Fintype.Powerset, Mathlib.Algebra.Order.BigOperators.Group.Finset, Mathlib.Algebra.BigOperators.Ring.Finset, Mathlib.Data.Int.Cast.Lemmas, Mathlib.Order.Bounds.Basic, Mathlib.Tactic.Linarith, Mathlib.Tactic.FieldSimp, Mathlib.Tactic.Ring, Mathlib.Tactic.NormNum
@provides erasure_modulus_upper_bound, erasure_modulus_witness, minimax_erasure_modulus_isGreatest, minimax_erasure_modulus_sSup, common_reading_sensor_error, cut_removal_indistinguishable, restricted_transport_min_cost, rowProduct_bipartition_support, k6_bipartition_counts, k6_epsilon_one_over_32
@combines-with TwinPrimes.ParityBarriers.MobiusSelbergThreshold, TwinPrimes.ParityBarriers.MobiusDegreeObstruction
-/

namespace MinimaxErasureModulus

open scoped BigOperators
open Classical

noncomputable section

/-- Classical `Fintype` instance on `Setoid (Fin K)`. -/
instance instFintypeSetoid (K : ℕ) : Fintype (Setoid (Fin K)) := by
  haveI : Finite (Setoid (Fin K)) :=
    Finite.of_injective (fun s : Setoid (Fin K) => s.r) fun a b h =>
      Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y)
  exact Fintype.ofFinite (Setoid (Fin K))

/-! ### 1. Partitions, block-unions, and Möbius divisor rows (aligned with `MobiusSelbergThreshold`) -/

/-- `S` is a union of equivalence classes (blocks) of partition `π`. -/
def isBlockUnion {K : ℕ} (π : Setoid (Fin K)) (S : Finset (Fin K)) : Prop :=
  ∀ i j : Fin K, π i j → (i ∈ S ↔ j ∈ S)

/-- Set of blocks of `π` (as elements of `Quotient π`) that meet `S`. -/
def blocksIn {K : ℕ} (π : Setoid (Fin K)) (S : Finset (Fin K)) : Finset (Quotient π) :=
  Finset.univ.filter fun q => ∃ a ∈ S, Quotient.mk π a = q

/-- Row `r_S(π)`: `(-1)^{|blocks_π(S)|}` if `S` is a block-union of `π`, `0` otherwise. -/
def mobiusDivisorRow {K : ℕ} (S : Finset (Fin K)) (π : Setoid (Fin K)) : ℤ :=
  if isBlockUnion π S then (-1 : ℤ) ^ (blocksIn π S).card else 0

/-- Union of all elements belonging to blocks in `C : Finset (Quotient π)`. -/
def unionOfBlocks {K : ℕ} (π : Setoid (Fin K)) (C : Finset (Quotient π)) : Finset (Fin K) :=
  Finset.univ.filter fun a => Quotient.mk π a ∈ C

/-- The 2-block partition `{B₁, B₁ᶜ}` associated with a subset `B₁ : Finset (Fin K)`. -/
def twoBlockPartition {K : ℕ} (B₁ : Finset (Fin K)) : Setoid (Fin K) where
  r a b := a ∈ B₁ ↔ b ∈ B₁
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Predicate identifying proper bipartitions (partitions with exactly 2 nonempty blocks). -/
def isProperBipartition {K : ℕ} (π : Setoid (Fin K)) : Prop :=
  ∃ A : Finset (Fin K), A.Nonempty ∧ A ≠ Finset.univ ∧ π = twoBlockPartition A

/-- Finite set of all proper bipartitions of `Fin K`. -/
def properBipartitions (K : ℕ) : Finset (Setoid (Fin K)) :=
  Finset.univ.filter isProperBipartition

/-! ### 2. Exact prime-indicator identity (all `K ≥ 1`) -/

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ C ∈ A.powerset, (-1 : ℤ) ^ C.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg :
            ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card
            = - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hna : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hna, pow_succ, mul_neg_one]
        rw [hneg, add_neg_cancel]
        simp [Finset.insert_ne_empty]
      · intro x hx y hy hxy
        have hnx : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hny : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hnx, Finset.erase_insert hny] using this
    · rw [Finset.disjoint_left]
      intro C hC1 hC2
      rcases Finset.mem_image.mp hC2 with ⟨x, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hC1 (Finset.mem_insert_self a x))

lemma isBlockUnion_unionOfBlocks {K : ℕ} (π : Setoid (Fin K)) (C : Finset (Quotient π)) :
    isBlockUnion π (unionOfBlocks π C) := by
  intro i j hij
  simp only [unionOfBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Quotient.sound hij]

lemma blocksIn_unionOfBlocks {K : ℕ} (π : Setoid (Fin K)) (C : Finset (Quotient π)) :
    blocksIn π (unionOfBlocks π C) = C := by
  ext q
  simp only [blocksIn, unionOfBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hq
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨a, hq, rfl⟩

lemma unionOfBlocks_blocksIn {K : ℕ} (π : Setoid (Fin K)) {S : Finset (Fin K)}
    (hbu : isBlockUnion π S) :
    unionOfBlocks π (blocksIn π S) = S := by
  ext a
  simp only [unionOfBlocks, blocksIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, hq⟩
    exact (hbu b a (Quotient.exact hq)).mp hb
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- Exact prime-indicator identity:
`∑_{S ⊆ Fin K \ {i₀}} r_S(π) = 1` if `π = ⊤`, and `0` otherwise. -/
theorem sum_mobiusDivisorRow_avoiding_eq_prime_indicator {K : ℕ}
    (i₀ : Fin K) (π : Setoid (Fin K)) :
    ∑ S ∈ (Finset.univ.erase i₀).powerset, mobiusDivisorRow S π =
      if π = ⊤ then 1 else 0 := by
  let Q' : Finset (Quotient π) := Finset.univ.erase (Quotient.mk π i₀)
  have hfilter :
      (∑ S ∈ (Finset.univ.erase i₀).powerset, mobiusDivisorRow S π)
      = ∑ S ∈ (Finset.univ.erase i₀).powerset.filter (fun S => isBlockUnion π S),
          (-1 : ℤ) ^ (blocksIn π S).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun _ _ => rfl
  rw [hfilter]
  have hbij :
      (∑ S ∈ (Finset.univ.erase i₀).powerset.filter (fun S => isBlockUnion π S),
        (-1 : ℤ) ^ (blocksIn π S).card)
      = ∑ C ∈ Q'.powerset, (-1 : ℤ) ^ C.card := by
    refine Finset.sum_bij (fun S _ => blocksIn π S) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hbu⟩
      rw [Finset.mem_powerset]
      intro q hq
      simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨a, ha, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hi₀ : i₀ ∈ S := (hbu a i₀ (Quotient.exact heq)).mp ha
      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hSpow hi₀)).1 rfl
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← unionOfBlocks_blocksIn π (Finset.mem_filter.mp hS₁).2,
          ← unionOfBlocks_blocksIn π (Finset.mem_filter.mp hS₂).2, heq]
    · intro C hC
      refine ⟨unionOfBlocks π C, ?_, blocksIn_unionOfBlocks π C⟩
      refine Finset.mem_filter.mpr ⟨?_, isBlockUnion_unionOfBlocks π C⟩
      rw [Finset.mem_powerset]
      intro a ha
      simp only [unionOfBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      subst heq
      exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hC ha)).1 rfl
    · intro _ _
      rfl
  rw [hbij, sum_powerset_neg_one_pow]
  have hiff : Q' = ∅ ↔ π = ⊤ := by
    constructor
    · intro hQ
      apply Setoid.ext
      intro a b
      have ha : Quotient.mk π a = Quotient.mk π i₀ := by
        by_contra hne
        have hmem : Quotient.mk π a ∈ Q' := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [hQ] at hmem
        exact Finset.notMem_empty _ hmem
      have hb : Quotient.mk π b = Quotient.mk π i₀ := by
        by_contra hne
        have hmem : Quotient.mk π b ∈ Q' := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [hQ] at hmem
        exact Finset.notMem_empty _ hmem
      have hab : π a b := Quotient.exact (ha.trans hb.symm)
      simp [hab]
    · intro htop
      ext q
      simp only [Q', Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
        iff_false, not_not]
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      apply Quotient.sound
      rw [htop]
      trivial
  by_cases htop : π = ⊤
  · simp [htop, hiff.mpr htop]
  · simp [htop, show Q' ≠ ∅ from fun h => htop (hiff.mp h)]

/-! ### 3. Structural lemmas on rows, products, and proper bipartitions -/

lemma mobiusDivisorRow_empty {K : ℕ} (π : Setoid (Fin K)) :
    mobiusDivisorRow (∅ : Finset (Fin K)) π = 1 := by
  have hbu : isBlockUnion π (∅ : Finset (Fin K)) := fun _ _ _ => by simp
  have hbl : blocksIn π (∅ : Finset (Fin K)) = ∅ := by
    ext q; simp [blocksIn]
  simp [mobiusDivisorRow, hbu, hbl]

lemma abs_mobiusDivisorRow_le_one {K : ℕ} (S : Finset (Fin K)) (π : Setoid (Fin K)) :
    |(mobiusDivisorRow S π : ℝ)| ≤ 1 := by
  unfold mobiusDivisorRow
  by_cases hbu : isBlockUnion π S
  · simp [hbu]
  · simp [hbu]

lemma mobiusDivisorRow_top_of_proper {K : ℕ} {S : Finset (Fin K)}
    (hne : S.Nonempty) (hnu : S ≠ Finset.univ) :
    mobiusDivisorRow S ⊤ = 0 := by
  have hnotbu : ¬ isBlockUnion (⊤ : Setoid (Fin K)) S := by
    intro hbu
    obtain ⟨a, ha⟩ := hne
    have hsub : Finset.univ ⊆ S := by
      intro b _
      have hab : (⊤ : Setoid (Fin K)) a b := trivial
      exact (hbu a b hab).mp ha
    exact hnu (Finset.eq_univ_of_forall fun b => hsub (Finset.mem_univ b))
  simp [mobiusDivisorRow, hnotbu]

lemma twoBlockPartition_compl {K : ℕ} (A : Finset (Fin K)) :
    twoBlockPartition Aᶜ = twoBlockPartition A := by
  apply Setoid.ext
  intro a b
  change (a ∈ Aᶜ ↔ b ∈ Aᶜ) ↔ (a ∈ A ↔ b ∈ A)
  simp only [Finset.mem_compl]
  tauto

lemma twoBlockPartition_ne_top {K : ℕ} {A : Finset (Fin K)}
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    twoBlockPartition A ≠ ⊤ := by
  intro heq
  obtain ⟨a, ha⟩ := hne
  have hex : ∃ b : Fin K, b ∉ A := by
    by_contra h
    push Not at h
    exact hnu (Finset.eq_univ_of_forall h)
  obtain ⟨b, hb⟩ := hex
  have htop : (⊤ : Setoid (Fin K)) a b := trivial
  rw [← heq] at htop
  exact hb (htop.mp ha)

lemma top_not_mem_properBipartitions (K : ℕ) :
    (⊤ : Setoid (Fin K)) ∉ properBipartitions K := by
  simp only [properBipartitions, Finset.mem_filter, Finset.mem_univ, true_and,
    isProperBipartition, not_exists, not_and]
  intro A hne hnu heq
  exact twoBlockPartition_ne_top hne hnu heq.symm

lemma isBlockUnion_twoBlockPartition_iff {K : ℕ} {A S : Finset (Fin K)}
    (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ) :
    isBlockUnion (twoBlockPartition A) S ↔ (S = A ∨ S = Aᶜ) := by
  constructor
  · intro hbu
    obtain ⟨s₀, hs₀⟩ := hSne
    by_cases hs₀A : s₀ ∈ A
    · left
      ext x
      constructor
      · intro hx
        by_contra hxA
        have hex : ∃ y : Fin K, y ∉ S := by
          by_contra h; push Not at h; exact hSnu (Finset.eq_univ_of_forall h)
        obtain ⟨y, hyS⟩ := hex
        have hyA : y ∉ A := by
          intro hyA
          have hrel : twoBlockPartition A s₀ y := by
            change s₀ ∈ A ↔ y ∈ A; simp [hs₀A, hyA]
          exact hyS ((hbu s₀ y hrel).mp hs₀)
        have hrel : twoBlockPartition A x y := by
          change x ∈ A ↔ y ∈ A; simp [hxA, hyA]
        exact hyS ((hbu x y hrel).mp hx)
      · intro hxA
        have hrel : twoBlockPartition A s₀ x := by
          change s₀ ∈ A ↔ x ∈ A; simp [hs₀A, hxA]
        exact (hbu s₀ x hrel).mp hs₀
    · right
      ext x
      simp only [Finset.mem_compl]
      constructor
      · intro hx hxA
        have hex : ∃ y : Fin K, y ∉ S := by
          by_contra h; push Not at h; exact hSnu (Finset.eq_univ_of_forall h)
        obtain ⟨y, hyS⟩ := hex
        have hyA : y ∈ A := by
          by_contra hyA
          have hrel : twoBlockPartition A s₀ y := by
            change s₀ ∈ A ↔ y ∈ A; simp [hs₀A, hyA]
          exact hyS ((hbu s₀ y hrel).mp hs₀)
        have hrel : twoBlockPartition A x y := by
          change x ∈ A ↔ y ∈ A; simp [hxA, hyA]
        exact hyS ((hbu x y hrel).mp hx)
      · intro hxA
        have hrel : twoBlockPartition A s₀ x := by
          change s₀ ∈ A ↔ x ∈ A; simp [hs₀A, hxA]
        exact (hbu s₀ x hrel).mp hs₀
  · rintro (rfl | rfl) i j hij
    · exact hij
    · simp only [Finset.mem_compl]
      exact not_congr hij

lemma twoBlockPartition_eq_of_isBlockUnion {K : ℕ} {τ : Setoid (Fin K)} {S : Finset (Fin K)}
    (hτ : τ ∈ properBipartitions K) (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ)
    (hbu : isBlockUnion τ S) :
    τ = twoBlockPartition S := by
  simp only [properBipartitions, Finset.mem_filter, Finset.mem_univ, true_and,
    isProperBipartition] at hτ
  rcases hτ with ⟨A, _, _, rfl⟩
  rcases (isBlockUnion_twoBlockPartition_iff hSne hSnu).mp hbu with rfl | rfl
  · rfl
  · exact (twoBlockPartition_compl A).symm

lemma mobiusDivisorRow_eq_zero_of_ne_twoBlockPartition {K : ℕ}
    {τ : Setoid (Fin K)} {S : Finset (Fin K)}
    (hτ : τ ∈ properBipartitions K) (hSne : S.Nonempty) (hSnu : S ≠ Finset.univ)
    (hne : τ ≠ twoBlockPartition S) :
    mobiusDivisorRow S τ = 0 := by
  have hnotbu : ¬ isBlockUnion τ S :=
    fun hbu => hne (twoBlockPartition_eq_of_isBlockUnion hτ hSne hSnu hbu)
  simp [mobiusDivisorRow, hnotbu]

lemma mobiusDivisorRow_self_twoBlockPartition {K : ℕ} {S : Finset (Fin K)}
    (hSne : S.Nonempty) :
    mobiusDivisorRow S (twoBlockPartition S) = -1 := by
  obtain ⟨s₀, hs₀⟩ := hSne
  have hbu : isBlockUnion (twoBlockPartition S) S := fun _ _ h => h
  have hbl : blocksIn (twoBlockPartition S) S = {Quotient.mk (twoBlockPartition S) s₀} := by
    ext q
    simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      apply Quotient.sound
      change a ∈ S ↔ s₀ ∈ S
      simp [ha, hs₀]
    · rintro rfl
      exact ⟨s₀, hs₀, rfl⟩
  simp [mobiusDivisorRow, hbu, hbl]

/-- Bijection proving `|properBipartitions K| = 2^(K - 1) - 1` for every `K ≥ 1`. -/
theorem card_properBipartitions {K : ℕ} (i₀ : Fin K) :
    (properBipartitions K).card = 2 ^ (K - 1) - 1 := by
  have hbij :
      (properBipartitions K).card = ((Finset.univ.erase i₀).powerset.erase ∅).card := by
    symm
    refine Finset.card_bij (fun A _ => twoBlockPartition A) ?_ ?_ ?_
    · intro A hA
      have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
      have hsub : A ⊆ Finset.univ.erase i₀ :=
        Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
      have hni₀ : i₀ ∉ A := fun hi => (Finset.mem_erase.mp (hsub hi)).1 rfl
      have hnu : A ≠ Finset.univ := fun hu => hni₀ (hu ▸ Finset.mem_univ i₀)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, A, Finset.nonempty_iff_ne_empty.mpr hne, hnu, rfl⟩
    · intro A hA B hB heq
      have hniA : i₀ ∉ A := fun hi =>
        (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2) hi)).1 rfl
      have hniB : i₀ ∉ B := fun hi =>
        (Finset.mem_erase.mp ((Finset.mem_powerset.mp (Finset.mem_erase.mp hB).2) hi)).1 rfl
      ext a
      have hrel : twoBlockPartition A a i₀ ↔ twoBlockPartition B a i₀ := by rw [heq]
      change (a ∈ A ↔ i₀ ∈ A) ↔ (a ∈ B ↔ i₀ ∈ B) at hrel
      simp [hniA, hniB] at hrel
      exact not_iff_not.mp hrel
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨C, hCne, hCnu, rfl⟩
      by_cases hiC : i₀ ∈ C
      · refine ⟨Cᶜ, ?_, twoBlockPartition_compl C⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr ?_⟩
        · intro hemp
          apply hCnu
          ext a
          simp only [Finset.mem_univ, iff_true]
          by_contra ha
          have : a ∈ Cᶜ := Finset.mem_compl.mpr ha
          rw [hemp] at this
          exact Finset.notMem_empty a this
        · intro a ha
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ a⟩
          intro heq
          subst heq
          exact (Finset.mem_compl.mp ha) hiC
      · refine ⟨C, ?_, rfl⟩
        refine Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hCne,
          Finset.mem_powerset.mpr ?_⟩
        intro a ha
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ a⟩
        intro heq
        subst heq
        exact hiC ha
  rw [hbij]
  have hemp : (∅ : Finset (Fin K)) ∈ (Finset.univ.erase i₀).powerset := by simp
  rw [Finset.card_erase_of_mem hemp, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

/-! ### 4. Finite products of rows and probability distributions -/

/-- Union of all subsets appearing in a finite product list `L`. -/
def unionList {K : ℕ} : List (Finset (Fin K)) → Finset (Fin K)
  | [] => ∅
  | S :: rest => S ∪ unionList rest

lemma subset_unionList_of_mem {K : ℕ} {S : Finset (Fin K)} {L : List (Finset (Fin K))}
    (hS : S ∈ L) :
    S ⊆ unionList L := by
  induction L with
  | nil => cases hS
  | cons T rest ih =>
    simp only [unionList]
    rcases List.mem_cons.mp hS with rfl | hrest
    · exact Finset.subset_union_left
    · exact (ih hrest).trans Finset.subset_union_right

/-- Finite product `∏_{S ∈ L} r_S(π)` evaluated in `ℝ`. -/
def rowProduct {K : ℕ} (L : List (Finset (Fin K))) (π : Setoid (Fin K)) : ℝ :=
  (L.map fun S => (mobiusDivisorRow S π : ℝ)).prod

lemma rowProduct_eq_one_of_all_empty {K : ℕ} {L : List (Finset (Fin K))}
    (hall : ∀ S ∈ L, S = ∅) (π : Setoid (Fin K)) :
    rowProduct L π = 1 := by
  induction L with
  | nil => simp [rowProduct]
  | cons S rest ih =>
    have hS : S = ∅ := hall S (by simp)
    have hrest : ∀ T ∈ rest, T = ∅ := fun T hT => hall T (by simp [hT])
    simp only [rowProduct, List.map_cons, List.prod_cons, hS, mobiusDivisorRow_empty,
      Int.cast_one, one_mul]
    exact ih hrest

lemma abs_rowProduct_le_one {K : ℕ} (L : List (Finset (Fin K))) (π : Setoid (Fin K)) :
    |rowProduct L π| ≤ 1 := by
  induction L with
  | nil => simp [rowProduct]
  | cons S rest ih =>
    simp only [rowProduct, List.map_cons, List.prod_cons, abs_mul]
    have h1 := abs_mobiusDivisorRow_le_one S π
    have h2 : |rowProduct rest π| ≤ 1 := ih
    calc
      |(mobiusDivisorRow S π : ℝ)| * |rowProduct rest π|
          ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma rowProduct_eq_zero_of_mem_eq_zero {K : ℕ} {L : List (Finset (Fin K))}
    {S₀ : Finset (Fin K)} {π : Setoid (Fin K)}
    (hmem : S₀ ∈ L) (hz : mobiusDivisorRow S₀ π = 0) :
    rowProduct L π = 0 := by
  induction L with
  | nil => cases hmem
  | cons S rest ih =>
    simp only [rowProduct, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [hz]
    · have hr : rowProduct rest π = 0 := ih hrest
      unfold rowProduct at hr
      rw [hr, mul_zero]

lemma ne_univ_of_sum_le_theta {K : ℕ} {x : Fin K → ℝ} {θ : ℝ} {U : Finset (Fin K)}
    (hx_sum : ∑ i : Fin K, x i = 1) (hθ_hi : θ < 1)
    (hU : ∑ i ∈ U, x i ≤ θ) :
    U ≠ Finset.univ := by
  intro heq
  rw [heq, hx_sum] at hU
  linarith

/-- Key structural lemma behind the necessity proof:
if `L` has union mass `≤ θ < 1` and contains a nonempty subset `S₀`, then `rowProduct L`
vanishes at `⊤` and at every proper bipartition other than `twoBlockPartition S₀`
(so it sees **at most one** proper bipartition), with modulus `≤ 1`. -/
theorem rowProduct_bipartition_support {K : ℕ} {x : Fin K → ℝ} {θ : ℝ}
    {L : List (Finset (Fin K))} {S₀ : Finset (Fin K)}
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin K, x i = 1) (hθ_hi : θ < 1)
    (hL : ∑ i ∈ unionList L, x i ≤ θ) (hS₀ : S₀ ∈ L) (hSne : S₀.Nonempty) :
    S₀ ≠ Finset.univ ∧
    rowProduct L ⊤ = 0 ∧
    (∀ τ ∈ properBipartitions K, τ ≠ twoBlockPartition S₀ → rowProduct L τ = 0) ∧
    |rowProduct L (twoBlockPartition S₀)| ≤ 1 := by
  have hS₀_le : ∑ i ∈ S₀, x i ≤ θ :=
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_unionList_of_mem hS₀)
      fun i _ _ => hx_nonneg i).trans hL
  have hS₀_nu : S₀ ≠ Finset.univ := ne_univ_of_sum_le_theta hx_sum hθ_hi hS₀_le
  refine ⟨hS₀_nu, ?_, ?_, abs_rowProduct_le_one L _⟩
  · exact rowProduct_eq_zero_of_mem_eq_zero hS₀ (mobiusDivisorRow_top_of_proper hSne hS₀_nu)
  · intro τ hτ hne
    exact rowProduct_eq_zero_of_mem_eq_zero hS₀
      (mobiusDivisorRow_eq_zero_of_ne_twoBlockPartition hτ hSne hS₀_nu hne)

/-- Probability distribution on `Π_K`. -/
def IsProbDist {K : ℕ} (Pr : Setoid (Fin K) → ℝ) : Prop :=
  (∀ π, 0 ≤ Pr π) ∧ ∑ π : Setoid (Fin K), Pr π = 1

/-- Expectation `E_Pr[f] = ∑_π Pr(π) f(π)`. -/
def expect {K : ℕ} (Pr : Setoid (Fin K) → ℝ) (f : Setoid (Fin K) → ℝ) : ℝ :=
  ∑ π : Setoid (Fin K), Pr π * f π

/-- Dirac distribution at the prime partition `⊤`. -/
def diracTop {K : ℕ} (π : Setoid (Fin K)) : ℝ :=
  if π = ⊤ then 1 else 0

lemma isProbDist_diracTop (K : ℕ) : IsProbDist (@diracTop K) := by
  refine ⟨fun π => ?_, ?_⟩
  · unfold diracTop; split_ifs <;> norm_num
  · simp [diracTop]

lemma expect_diracTop {K : ℕ} (f : Setoid (Fin K) → ℝ) :
    expect (@diracTop K) f = f ⊤ := by
  simp [expect, diracTop]

lemma expect_const_one {K : ℕ} {Pr : Setoid (Fin K) → ℝ} (hPr : IsProbDist Pr) :
    expect Pr (fun _ => (1 : ℝ)) = 1 := by
  simpa [expect] using hPr.2

/-- Extremal witness distribution `Pr₂`: mass `1 - t` on `⊤`, mass `t / N` on each of the
`N = 2^(K - 1) - 1` proper bipartitions, `0` on all partitions with `≥ 3` blocks. -/
def witnessPr₂ {K : ℕ} (t : ℝ) (π : Setoid (Fin K)) : ℝ :=
  if π = ⊤ then 1 - t
  else if π ∈ properBipartitions K then t / ((properBipartitions K).card : ℝ)
  else 0

lemma properBipartitions_card_pos {K : ℕ} (hK : 2 ≤ K) :
    0 < (properBipartitions K).card := by
  have i₀ : Fin K := ⟨0, by omega⟩
  rw [card_properBipartitions i₀]
  have h1 : 2 ^ 1 ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma isProbDist_witnessPr₂ {K : ℕ} (hK : 2 ≤ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbDist (@witnessPr₂ K t) := by
  have hcard_pos : (0 : ℝ) < ((properBipartitions K).card : ℝ) :=
    Nat.cast_pos.mpr (properBipartitions_card_pos hK)
  have hcard_ne : ((properBipartitions K).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  refine ⟨fun π => ?_, ?_⟩
  · unfold witnessPr₂
    split_ifs
    · linarith
    · exact div_nonneg ht0 (le_of_lt hcard_pos)
    · exact le_refl 0
  · have hsum_eq :
        ∑ π : Setoid (Fin K), witnessPr₂ t π =
          (1 - t) + ∑ π ∈ properBipartitions K, t / ((properBipartitions K).card : ℝ) := by
      have hsplit :
          (Finset.univ : Finset (Setoid (Fin K))) =
            insert ⊤ ((Finset.univ.erase ⊤)) := by
        ext π; simp
      rw [hsplit, Finset.sum_insert (Finset.notMem_erase ⊤ _)]
      simp only [witnessPr₂, ↓reduceIte]
      congr 1
      have hfilter :
          ∑ π ∈ Finset.univ.erase (⊤ : Setoid (Fin K)),
            (if π = ⊤ then 1 - t
             else if π ∈ properBipartitions K then t / ((properBipartitions K).card : ℝ)
             else 0)
          = ∑ π ∈ (Finset.univ.erase (⊤ : Setoid (Fin K))).filter
              (fun π => π ∈ properBipartitions K),
              t / ((properBipartitions K).card : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun π hπ => ?_
        have hne : π ≠ ⊤ := (Finset.mem_erase.mp hπ).1
        simp [hne]
      rw [hfilter]
      have hset_eq :
          (Finset.univ.erase (⊤ : Setoid (Fin K))).filter
            (fun π => π ∈ properBipartitions K) = properBipartitions K := by
        ext π
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.2, fun h => ⟨fun heq => top_not_mem_properBipartitions K (heq ▸ h), h⟩⟩
      rw [hset_eq]
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
    ring

lemma expect_witnessPr₂ {K : ℕ} (t : ℝ) (f : Setoid (Fin K) → ℝ) :
    expect (@witnessPr₂ K t) f =
      (1 - t) * f ⊤ +
        ∑ τ ∈ properBipartitions K, (t / ((properBipartitions K).card : ℝ)) * f τ := by
  unfold expect
  have hsplit :
      (Finset.univ : Finset (Setoid (Fin K))) = insert ⊤ (Finset.univ.erase ⊤) := by
    ext π; simp
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase ⊤ _)]
  simp only [witnessPr₂, ↓reduceIte]
  congr 1
  have hfilter :
      ∑ π ∈ Finset.univ.erase (⊤ : Setoid (Fin K)),
        (if π = ⊤ then 1 - t
         else if π ∈ properBipartitions K then t / ((properBipartitions K).card : ℝ)
         else 0) * f π
      = ∑ π ∈ (Finset.univ.erase (⊤ : Setoid (Fin K))).filter
          (fun π => π ∈ properBipartitions K),
          (t / ((properBipartitions K).card : ℝ)) * f π := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun π hπ => ?_
    have hne : π ≠ ⊤ := (Finset.mem_erase.mp hπ).1
    by_cases hmem : π ∈ properBipartitions K <;> simp [hne, hmem]
  rw [hfilter]
  have hset_eq :
      (Finset.univ.erase (⊤ : Setoid (Fin K))).filter
        (fun π => π ∈ properBipartitions K) = properBipartitions K := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => top_not_mem_properBipartitions K (heq ▸ h), h⟩⟩
  rw [hset_eq]

/-! ### 5. Main theorems: upper bound, lower bound, exact minimax modulus -/

/-- **Upper bound (all `K ≥ 1`)**: even assuming only the singleton row bounds
`|E₁[r_S] - E₂[r_S]| ≤ ε` for all `S` with `∑_{i ∈ S} x i ≤ θ`, we have
`|Pr₁ ⊤ - Pr₂ ⊤| ≤ min 1 ((2^(K - 1) - 1) * ε)`. -/
theorem erasure_modulus_upper_bound {K : ℕ}
    (x : Fin K → ℝ) (i₀ : Fin K) (θ ε : ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin K, x i = 1)
    (hθ_lo : 1 - x i₀ ≤ θ)
    (Pr₁ Pr₂ : Setoid (Fin K) → ℝ)
    (hPr₁ : IsProbDist Pr₁) (hPr₂ : IsProbDist Pr₂)
    (hrows : ∀ S : Finset (Fin K), ∑ i ∈ S, x i ≤ θ →
      |expect Pr₁ (fun π => (mobiusDivisorRow S π : ℝ)) -
       expect Pr₂ (fun π => (mobiusDivisorRow S π : ℝ))| ≤ ε) :
    |Pr₁ ⊤ - Pr₂ ⊤| ≤ min 1 (((2 ^ (K - 1) - 1 : ℕ) : ℝ) * ε) := by
  refine le_min ?_ ?_
  · have h1_lo : 0 ≤ Pr₁ ⊤ := hPr₁.1 ⊤
    have h1_hi : Pr₁ ⊤ ≤ 1 := by
      have hle : Pr₁ ⊤ ≤ ∑ π : Setoid (Fin K), Pr₁ π :=
        Finset.single_le_sum (fun π _ => hPr₁.1 π) (Finset.mem_univ ⊤)
      linarith [hPr₁.2]
    have h2_lo : 0 ≤ Pr₂ ⊤ := hPr₂.1 ⊤
    have h2_hi : Pr₂ ⊤ ≤ 1 := by
      have hle : Pr₂ ⊤ ≤ ∑ π : Setoid (Fin K), Pr₂ π :=
        Finset.single_le_sum (fun π _ => hPr₂.1 π) (Finset.mem_univ ⊤)
      linarith [hPr₂.2]
    rw [abs_le]
    constructor <;> linarith
  · let P := (Finset.univ.erase i₀).powerset
    let Pne := P.erase ∅
    have htop_eq : ∀ Pr : Setoid (Fin K) → ℝ,
        Pr ⊤ = ∑ S ∈ P, expect Pr (fun π => (mobiusDivisorRow S π : ℝ)) := by
      intro Pr
      calc
        Pr ⊤ = ∑ π : Setoid (Fin K), Pr π * (if π = ⊤ then (1 : ℝ) else 0) := by simp
        _ = ∑ π : Setoid (Fin K), Pr π *
              (∑ S ∈ P, (mobiusDivisorRow S π : ℝ)) := by
            refine Finset.sum_congr rfl fun π _ => ?_
            congr 1
            have hZ := sum_mobiusDivisorRow_avoiding_eq_prime_indicator i₀ π
            have hcast :
                (∑ S ∈ P, (mobiusDivisorRow S π : ℝ)) =
                  ((∑ S ∈ P, mobiusDivisorRow S π : ℤ) : ℝ) := by
              rw [Int.cast_sum]
            rw [hcast, hZ]
            by_cases h : π = ⊤ <;> simp [h]
        _ = ∑ π : Setoid (Fin K), ∑ S ∈ P, Pr π * (mobiusDivisorRow S π : ℝ) := by
            simp_rw [Finset.mul_sum]
        _ = ∑ S ∈ P, ∑ π : Setoid (Fin K), Pr π * (mobiusDivisorRow S π : ℝ) :=
            Finset.sum_comm
        _ = ∑ S ∈ P, expect Pr (fun π => (mobiusDivisorRow S π : ℝ)) := rfl
    have hdiff_eq :
        Pr₁ ⊤ - Pr₂ ⊤ =
          ∑ S ∈ Pne,
            (expect Pr₁ (fun π => (mobiusDivisorRow S π : ℝ)) -
             expect Pr₂ (fun π => (mobiusDivisorRow S π : ℝ))) := by
      rw [htop_eq Pr₁, htop_eq Pr₂, ← Finset.sum_sub_distrib]
      have hemp_mem : (∅ : Finset (Fin K)) ∈ P := by simp [P]
      rw [← Finset.add_sum_erase P _ hemp_mem]
      have hzero :
          expect Pr₁ (fun π => (mobiusDivisorRow ∅ π : ℝ)) -
          expect Pr₂ (fun π => (mobiusDivisorRow ∅ π : ℝ)) = 0 := by
        simp only [mobiusDivisorRow_empty, Int.cast_one]
        rw [expect_const_one hPr₁, expect_const_one hPr₂, sub_self]
      rw [hzero, zero_add]
    rw [hdiff_eq]
    have htri :
        |∑ S ∈ Pne,
          (expect Pr₁ (fun π => (mobiusDivisorRow S π : ℝ)) -
           expect Pr₂ (fun π => (mobiusDivisorRow S π : ℝ)))|
        ≤ ∑ S ∈ Pne,
          |expect Pr₁ (fun π => (mobiusDivisorRow S π : ℝ)) -
           expect Pr₂ (fun π => (mobiusDivisorRow S π : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm :
        ∑ S ∈ Pne,
          |expect Pr₁ (fun π => (mobiusDivisorRow S π : ℝ)) -
           expect Pr₂ (fun π => (mobiusDivisorRow S π : ℝ))|
        ≤ ∑ _S ∈ Pne, ε := by
      refine Finset.sum_le_sum fun S hS => ?_
      have hsub : S ⊆ Finset.univ.erase i₀ :=
        Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
      have hmass : ∑ i ∈ S, x i ≤ θ := by
        have h1 : ∑ i ∈ S, x i ≤ ∑ i ∈ Finset.univ.erase i₀, x i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hx_nonneg i
        have h2 : ∑ i ∈ Finset.univ.erase i₀, x i + x i₀ = ∑ i : Fin K, x i :=
          Finset.sum_erase_add Finset.univ x (Finset.mem_univ i₀)
        linarith
      exact hrows S hmass
    have hcard : Pne.card = 2 ^ (K - 1) - 1 := by
      have hemp_mem : (∅ : Finset (Fin K)) ∈ P := by simp [P]
      rw [Finset.card_erase_of_mem hemp_mem, Finset.card_powerset,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    calc
      |∑ S ∈ Pne,
        (expect Pr₁ (fun π => (mobiusDivisorRow S π : ℝ)) -
         expect Pr₂ (fun π => (mobiusDivisorRow S π : ℝ)))|
          ≤ ∑ _S ∈ Pne, ε := htri.trans hterm
      _ = (Pne.card : ℝ) * ε := by simp
      _ = ((2 ^ (K - 1) - 1 : ℕ) : ℝ) * ε := by rw [hcard]

/-- Corollary: upper bound under the full admissible-product hypothesis. -/
theorem erasure_modulus_upper_bound_products {K : ℕ}
    (x : Fin K → ℝ) (i₀ : Fin K) (θ ε : ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin K, x i = 1)
    (hθ_lo : 1 - x i₀ ≤ θ)
    (Pr₁ Pr₂ : Setoid (Fin K) → ℝ)
    (hPr₁ : IsProbDist Pr₁) (hPr₂ : IsProbDist Pr₂)
    (hprod : ∀ L : List (Finset (Fin K)), ∑ i ∈ unionList L, x i ≤ θ →
      |expect Pr₁ (rowProduct L) - expect Pr₂ (rowProduct L)| ≤ ε) :
    |Pr₁ ⊤ - Pr₂ ⊤| ≤ min 1 (((2 ^ (K - 1) - 1 : ℕ) : ℝ) * ε) := by
  refine erasure_modulus_upper_bound x i₀ θ ε hx_nonneg hx_sum hθ_lo Pr₁ Pr₂ hPr₁ hPr₂ ?_
  intro S hS
  have hL : ∑ i ∈ unionList [S], x i ≤ θ := by simpa [unionList] using hS
  have hp := hprod [S] hL
  have hfun : rowProduct [S] = fun π => (mobiusDivisorRow S π : ℝ) := by
    funext π; simp [rowProduct]
  rwa [hfun] at hp

/-- **Lower bound / explicit extremal witness (all `K ≥ 2`)**:
`Pr₁ = diracTop` and `Pr₂ = witnessPr₂ (min 1 (N * ε))` are probability distributions
satisfying `|E₁[∏ r_S] - E₂[∏ r_S]| ≤ ε` on **every** admissible finite product `L`
(with union mass `≤ θ < 1`), while achieving `|Pr₁ ⊤ - Pr₂ ⊤| = min 1 (N * ε)`. -/
theorem erasure_modulus_witness {K : ℕ} (hK : 2 ≤ K)
    (x : Fin K → ℝ) (θ ε : ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin K, x i = 1)
    (hθ_hi : θ < 1) (hε : 0 ≤ ε) :
    let N : ℕ := 2 ^ (K - 1) - 1
    let t : ℝ := min 1 ((N : ℝ) * ε)
    IsProbDist (@diracTop K) ∧
    IsProbDist (@witnessPr₂ K t) ∧
    (∀ L : List (Finset (Fin K)), ∑ i ∈ unionList L, x i ≤ θ →
      |expect (@diracTop K) (rowProduct L) - expect (@witnessPr₂ K t) (rowProduct L)| ≤ ε) ∧
    |diracTop (⊤ : Setoid (Fin K)) - @witnessPr₂ K t ⊤| = t := by
  intro N t
  have i₀ : Fin K := ⟨0, by omega⟩
  have hcard_eq : (properBipartitions K).card = N := card_properBipartitions i₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [← hcard_eq]
    exact Nat.cast_pos.mpr (properBipartitions_card_pos hK)
  have ht0 : 0 ≤ t := le_min zero_le_one (mul_nonneg (le_of_lt hN_pos) hε)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hPr₁ : IsProbDist (@diracTop K) := isProbDist_diracTop K
  have hPr₂ : IsProbDist (@witnessPr₂ K t) := isProbDist_witnessPr₂ hK ht0 ht1
  refine ⟨hPr₁, hPr₂, ?_, ?_⟩
  · intro L hL
    by_cases hex : ∃ S ∈ L, S.Nonempty
    · obtain ⟨S₀, hS₀_mem, hS₀_ne⟩ := hex
      obtain ⟨hS₀_nu, htop0, hother0, hbound1⟩ :=
        rowProduct_bipartition_support hx_nonneg hx_sum hθ_hi hL hS₀_mem hS₀_ne
      rw [expect_diracTop, htop0, expect_witnessPr₂, htop0, mul_zero, zero_add, zero_sub, abs_neg]
      have hτ₀_mem : twoBlockPartition S₀ ∈ properBipartitions K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, S₀, hS₀_ne, hS₀_nu, rfl⟩
      have hsum_single :
          ∑ τ ∈ properBipartitions K,
            (t / ((properBipartitions K).card : ℝ)) * rowProduct L τ =
          (t / (N : ℝ)) * rowProduct L (twoBlockPartition S₀) := by
        rw [Finset.sum_eq_single (twoBlockPartition S₀)]
        · rw [hcard_eq]
        · intro τ hτ hne
          rw [hother0 τ hτ hne, mul_zero]
        · intro hnot
          exact False.elim (hnot hτ₀_mem)
      rw [hsum_single, abs_mul, abs_of_nonneg (div_nonneg ht0 (le_of_lt hN_pos))]
      have ht_div_le : t / (N : ℝ) ≤ ε := by
        have ht_le : t ≤ (N : ℝ) * ε := min_le_right _ _
        exact (div_le_iff₀ hN_pos).mpr (by linarith)
      calc
        (t / (N : ℝ)) * |rowProduct L (twoBlockPartition S₀)|
            ≤ (t / (N : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hbound1 (div_nonneg ht0 (le_of_lt hN_pos))
        _ = t / (N : ℝ) := mul_one _
        _ ≤ ε := ht_div_le
    · push Not at hex
      have hall : ∀ S ∈ L, S = ∅ := hex
      have hfun : rowProduct L = fun _ => (1 : ℝ) := funext (rowProduct_eq_one_of_all_empty hall)
      rw [hfun, expect_const_one hPr₁, expect_const_one hPr₂, sub_self, abs_zero]
      exact hε
  · simp only [diracTop, witnessPr₂, ↓reduceIte]
    have : (1 : ℝ) - (1 - t) = t := by ring
    rw [this, abs_of_nonneg ht0]

/-- Set of achievable gaps `|Pr₁ ⊤ - Pr₂ ⊤|` over all probability laws agreeing within `ε`
on every admissible finite product `L` (with union mass `≤ θ`). -/
def achievableGaps {K : ℕ} (x : Fin K → ℝ) (θ ε : ℝ) : Set ℝ :=
  { d : ℝ | ∃ Pr₁ Pr₂ : Setoid (Fin K) → ℝ,
      IsProbDist Pr₁ ∧ IsProbDist Pr₂ ∧
      (∀ L : List (Finset (Fin K)), ∑ i ∈ unionList L, x i ≤ θ →
        |expect Pr₁ (rowProduct L) - expect Pr₂ (rowProduct L)| ≤ ε) ∧
      d = |Pr₁ ⊤ - Pr₂ ⊤| }

/-- **Minimax Erasure Continuity Theorem (`IsGreatest` form)**:
for `K ≥ 2`, `x_i > 0`, `∑ x_i = 1`, `∀ i, x i ≤ x i₀`, `1 - x i₀ ≤ θ < 1`, `ε ≥ 0`,
the maximum achievable prime-probability gap is exactly `min 1 ((2^(K - 1) - 1) * ε)`. -/
theorem minimax_erasure_modulus_isGreatest {K : ℕ} (hK : 2 ≤ K)
    (x : Fin K → ℝ) (i₀ : Fin K) (θ ε : ℝ)
    (hx_pos : ∀ i, 0 < x i) (hx_sum : ∑ i : Fin K, x i = 1)
    (hθ_lo : 1 - x i₀ ≤ θ) (hθ_hi : θ < 1) (hε : 0 ≤ ε) :
    IsGreatest (achievableGaps x θ ε) (min 1 (((2 ^ (K - 1) - 1 : ℕ) : ℝ) * ε)) := by
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i => le_of_lt (hx_pos i)
  refine ⟨?_, ?_⟩
  · obtain ⟨hPr₁, hPr₂, hprod, hgap⟩ :=
      erasure_modulus_witness hK x θ ε hx_nonneg hx_sum hθ_hi hε
    exact ⟨diracTop, witnessPr₂ _, hPr₁, hPr₂, hprod, hgap.symm⟩
  · rintro d ⟨Pr₁, Pr₂, hPr₁, hPr₂, hprod, rfl⟩
    exact erasure_modulus_upper_bound_products x i₀ θ ε hx_nonneg hx_sum hθ_lo Pr₁ Pr₂ hPr₁ hPr₂ hprod

/-- **Minimax Erasure Continuity Theorem (`sSup` form)**:
`sSup (achievableGaps x θ ε) = min 1 ((2^(K - 1) - 1) * ε)`. -/
theorem minimax_erasure_modulus_sSup {K : ℕ} (hK : 2 ≤ K)
    (x : Fin K → ℝ) (i₀ : Fin K) (θ ε : ℝ)
    (hx_pos : ∀ i, 0 < x i) (hx_sum : ∑ i : Fin K, x i = 1)
    (hθ_lo : 1 - x i₀ ≤ θ) (hθ_hi : θ < 1) (hε : 0 ≤ ε) :
    sSup (achievableGaps x θ ε) = min 1 (((2 ^ (K - 1) - 1 : ℕ) : ℝ) * ε) :=
  (minimax_erasure_modulus_isGreatest hK x i₀ θ ε hx_pos hx_sum hθ_lo hθ_hi hε).csSup_eq

/-! ### 6. Corollaries: common sensor reading `±δ`, cut removal, restricted transport -/

/-- **Sensor error `±δ` corollary (`ε = 2 * δ`)**:
the extremal pair `(Pr₁, Pr₂)` sits within `±δ` of a common deterministic reading `m(L)`
on every admissible product `L`, while separating `Pr(⊤)` by `min 1 ((2^(K - 1) - 1) * (2 * δ))`. -/
theorem common_reading_sensor_error {K : ℕ} (hK : 2 ≤ K)
    (x : Fin K → ℝ) (θ δ : ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin K, x i = 1)
    (hθ_hi : θ < 1) (hδ : 0 ≤ δ) :
    let t : ℝ := min 1 (((2 ^ (K - 1) - 1 : ℕ) : ℝ) * (2 * δ))
    let m : List (Finset (Fin K)) → ℝ := fun L =>
      (expect (@diracTop K) (rowProduct L) + expect (@witnessPr₂ K t) (rowProduct L)) / 2
    IsProbDist (@diracTop K) ∧
    IsProbDist (@witnessPr₂ K t) ∧
    (∀ L : List (Finset (Fin K)), ∑ i ∈ unionList L, x i ≤ θ →
      |expect (@diracTop K) (rowProduct L) - m L| ≤ δ ∧
      |expect (@witnessPr₂ K t) (rowProduct L) - m L| ≤ δ) ∧
    |diracTop (⊤ : Setoid (Fin K)) - @witnessPr₂ K t ⊤| = t := by
  intro t m
  obtain ⟨hPr₁, hPr₂, hprod, hgap⟩ :=
    erasure_modulus_witness hK x θ (2 * δ) hx_nonneg hx_sum hθ_hi (by linarith)
  refine ⟨hPr₁, hPr₂, ?_, hgap⟩
  intro L hL
  have hle := hprod L hL
  have he1 : expect (@diracTop K) (rowProduct L) - m L =
      (expect (@diracTop K) (rowProduct L) - expect (@witnessPr₂ K t) (rowProduct L)) / 2 := by
    simp only [m]; ring
  have he2 : expect (@witnessPr₂ K t) (rowProduct L) - m L =
      -((expect (@diracTop K) (rowProduct L) - expect (@witnessPr₂ K t) (rowProduct L)) / 2) := by
    simp only [m]; ring
  constructor
  · rw [he1, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  · rw [he2, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith

/-- **Cut removal mimicry**:
removing both rows `r_A, r_{Aᶜ}` of a proper bipartition `τ = twoBlockPartition A` and all
products containing them makes `δ_τ` completely indistinguishable from `δ_⊤` (error `0`). -/
theorem cut_removal_indistinguishable {K : ℕ}
    (x : Fin K → ℝ) (θ : ℝ) (A : Finset (Fin K))
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin K, x i = 1) (hθ_hi : θ < 1)
    (L : List (Finset (Fin K))) (hL : ∑ i ∈ unionList L, x i ≤ θ)
    (hnoA : A ∉ L) (hnoAc : Aᶜ ∉ L) :
    rowProduct L (twoBlockPartition A) = rowProduct L ⊤ := by
  by_cases hex : ∃ S ∈ L, S.Nonempty
  · obtain ⟨S₀, hS₀_mem, hS₀_ne⟩ := hex
    have hS₀_le : ∑ i ∈ S₀, x i ≤ θ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (subset_unionList_of_mem hS₀_mem)
        fun i _ _ => hx_nonneg i).trans hL
    have hS₀_nu : S₀ ≠ Finset.univ := ne_univ_of_sum_le_theta hx_sum hθ_hi hS₀_le
    have htop0 : rowProduct L ⊤ = 0 :=
      rowProduct_eq_zero_of_mem_eq_zero hS₀_mem (mobiusDivisorRow_top_of_proper hS₀_ne hS₀_nu)
    have hnotbu : ¬ isBlockUnion (twoBlockPartition A) S₀ := by
      intro hbu
      rcases (isBlockUnion_twoBlockPartition_iff hS₀_ne hS₀_nu).mp hbu with heq | heq
      · exact hnoA (heq ▸ hS₀_mem)
      · exact hnoAc (heq ▸ hS₀_mem)
    have hτ0 : rowProduct L (twoBlockPartition A) = 0 :=
      rowProduct_eq_zero_of_mem_eq_zero hS₀_mem (by simp [mobiusDivisorRow, hnotbu])
    rw [hτ0, htop0]
  · push Not at hex
    have hall : ∀ S ∈ L, S = ∅ := hex
    rw [rowProduct_eq_one_of_all_empty hall, rowProduct_eq_one_of_all_empty hall]

/-- Distribution transporting mass `t` from `⊤` onto proper bipartitions according to `p`. -/
def transportPr₂ {K : ℕ} (t : ℝ) (p : Setoid (Fin K) → ℝ) (π : Setoid (Fin K)) : ℝ :=
  if π = ⊤ then 1 - t else p π

/-- **Restricted transport minimax cost**:
for any nonempty set `M ⊆ properBipartitions K` and mass `t ∈ [0, 1]`, any transport `p`
supported on `M` with `∑_{τ ∈ M} p τ = t` incurs max-norm error `≥ t / |M|` on some
admissible row `r_S`, and the uniform transport `p τ = t / |M|` attains error `≤ t / |M|`
on **every** admissible finite product `L`. -/
theorem restricted_transport_min_cost {K : ℕ}
    (x : Fin K → ℝ) (i₀ : Fin K) (θ t : ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin K, x i = 1)
    (hθ_lo : 1 - x i₀ ≤ θ) (hθ_hi : θ < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (M : Finset (Setoid (Fin K))) (hM_sub : M ⊆ properBipartitions K) (hM_ne : M.Nonempty) :
    (∀ p : Setoid (Fin K) → ℝ,
      (∀ τ ∈ M, 0 ≤ p τ) → (∀ π, π ∉ M → p π = 0) → (∑ τ ∈ M, p τ = t) →
      ∃ S : Finset (Fin K), ∑ i ∈ S, x i ≤ θ ∧
        t / (M.card : ℝ) ≤
          |expect (@diracTop K) (fun π => (mobiusDivisorRow S π : ℝ)) -
           expect (transportPr₂ t p) (fun π => (mobiusDivisorRow S π : ℝ))|) ∧
    (let punif : Setoid (Fin K) → ℝ := fun π => if π ∈ M then t / (M.card : ℝ) else 0
     IsProbDist (transportPr₂ t punif) ∧
     ∀ L : List (Finset (Fin K)), ∑ i ∈ unionList L, x i ≤ θ →
       |expect (@diracTop K) (rowProduct L) -
        expect (transportPr₂ t punif) (rowProduct L)| ≤ t / (M.card : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hM_ne.card_pos
  have hM_ne0 : (M.card : ℝ) ≠ 0 := ne_of_gt hM_pos
  constructor
  · intro p hp_nn hp_supp hp_sum
    have hex : ∃ τ ∈ M, t / (M.card : ℝ) ≤ p τ := by
      by_contra h
      push Not at h
      have hlt : ∑ τ ∈ M, p τ < ∑ _τ ∈ M, (t / (M.card : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hM_ne h
      rw [hp_sum, Finset.sum_const, nsmul_eq_mul] at hlt
      field_simp [hM_ne0] at hlt
      linarith
    obtain ⟨τ, hτM, hτge⟩ := hex
    have hτprop : τ ∈ properBipartitions K := hM_sub hτM
    rcases (Finset.mem_filter.mp hτprop).2 with ⟨C, hCne, hCnu, hτeq⟩
    obtain ⟨S, hSne, hSni₀, hSeq⟩ :
        ∃ S : Finset (Fin K), S.Nonempty ∧ i₀ ∉ S ∧ τ = twoBlockPartition S := by
      by_cases hi : i₀ ∈ C
      · refine ⟨Cᶜ, ?_, by simp [hi], by rw [hτeq, twoBlockPartition_compl]⟩
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot
        apply hCnu
        ext a
        simp only [Finset.mem_univ, iff_true]
        by_contra ha
        have : a ∈ Cᶜ := Finset.mem_compl.mpr ha
        rw [hnot] at this
        exact Finset.notMem_empty a this
      · exact ⟨C, hCne, hi, hτeq⟩
    have hS_sub : S ⊆ Finset.univ.erase i₀ := fun a ha =>
      Finset.mem_erase.mpr ⟨fun heq => hSni₀ (heq ▸ ha), Finset.mem_univ a⟩
    have hS_mass : ∑ i ∈ S, x i ≤ θ := by
      have h1 : ∑ i ∈ S, x i ≤ ∑ i ∈ Finset.univ.erase i₀, x i :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun i _ _ => hx_nonneg i
      have h2 : ∑ i ∈ Finset.univ.erase i₀, x i + x i₀ = ∑ i : Fin K, x i :=
        Finset.sum_erase_add Finset.univ x (Finset.mem_univ i₀)
      linarith
    have hS_nu : S ≠ Finset.univ := fun hu => hSni₀ (hu ▸ Finset.mem_univ i₀)
    refine ⟨S, hS_mass, ?_⟩
    rw [expect_diracTop, mobiusDivisorRow_top_of_proper hSne hS_nu, Int.cast_zero, zero_sub, abs_neg]
    have hexp :
        expect (transportPr₂ t p) (fun π => (mobiusDivisorRow S π : ℝ)) = -p τ := by
      unfold expect
      rw [Finset.sum_eq_single τ]
      · have hτntop : τ ≠ ⊤ := fun heq => top_not_mem_properBipartitions K (heq ▸ hτprop)
        have hm : mobiusDivisorRow S τ = -1 := by
          rw [hSeq]; exact mobiusDivisorRow_self_twoBlockPartition hSne
        simp [transportPr₂, hτntop, hm]
      · intro π _ hne
        by_cases htop : π = ⊤
        · simp [htop, mobiusDivisorRow_top_of_proper hSne hS_nu]
        · by_cases hπM : π ∈ M
          · have hπprop : π ∈ properBipartitions K := hM_sub hπM
            have hne' : π ≠ twoBlockPartition S := by rw [← hSeq]; exact hne
            simp [transportPr₂, htop,
              mobiusDivisorRow_eq_zero_of_ne_twoBlockPartition hπprop hSne hS_nu hne']
          · simp [transportPr₂, htop, hp_supp π hπM]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ τ))
    rw [hexp, abs_neg, abs_of_nonneg (hp_nn τ hτM)]
    exact hτge
  · intro punif
    have hPr₂ : IsProbDist (transportPr₂ t punif) := by
      refine ⟨fun π => ?_, ?_⟩
      · unfold transportPr₂
        split_ifs
        · linarith
        · dsimp only [punif]
          split_ifs
          · exact div_nonneg ht0 (le_of_lt hM_pos)
          · exact le_refl 0
      · have hsplit :
            (Finset.univ : Finset (Setoid (Fin K))) = insert ⊤ (Finset.univ.erase ⊤) := by
          ext π; simp
        rw [hsplit, Finset.sum_insert (Finset.notMem_erase ⊤ _)]
        simp only [transportPr₂, ↓reduceIte]
        have hrest :
            ∑ π ∈ Finset.univ.erase (⊤ : Setoid (Fin K)),
              (if π = ⊤ then 1 - t else punif π) =
            ∑ π ∈ M, t / (M.card : ℝ) := by
          have h1 :
              ∑ π ∈ Finset.univ.erase (⊤ : Setoid (Fin K)),
                (if π = ⊤ then 1 - t else punif π) =
              ∑ π ∈ (Finset.univ.erase (⊤ : Setoid (Fin K))).filter (fun π => π ∈ M),
                t / (M.card : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun π hπ => ?_
            have hne : π ≠ ⊤ := (Finset.mem_erase.mp hπ).1
            simp only [hne, ↓reduceIte, punif]
          rw [h1]
          congr 1
          ext π
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.2, fun h =>
            ⟨fun heq => top_not_mem_properBipartitions K (hM_sub (heq ▸ h)), h⟩⟩
        rw [hrest, Finset.sum_const, nsmul_eq_mul]
        field_simp [hM_ne0]
        ring
    refine ⟨hPr₂, ?_⟩
    intro L hL
    by_cases hex : ∃ S ∈ L, S.Nonempty
    · obtain ⟨S₀, hS₀_mem, hS₀_ne⟩ := hex
      obtain ⟨_, htop0, hother0, hbound1⟩ :=
        rowProduct_bipartition_support hx_nonneg hx_sum hθ_hi hL hS₀_mem hS₀_ne
      rw [expect_diracTop, htop0, zero_sub, abs_neg]
      have hsum_eq :
          expect (transportPr₂ t punif) (rowProduct L) =
            punif (twoBlockPartition S₀) * rowProduct L (twoBlockPartition S₀) := by
        unfold expect
        rw [Finset.sum_eq_single (twoBlockPartition S₀)]
        · have hntop : twoBlockPartition S₀ ≠ ⊤ :=
            twoBlockPartition_ne_top hS₀_ne
              (ne_univ_of_sum_le_theta hx_sum hθ_hi
                ((Finset.sum_le_sum_of_subset_of_nonneg (subset_unionList_of_mem hS₀_mem)
                  fun i _ _ => hx_nonneg i).trans hL))
          simp [transportPr₂, hntop]
        · intro π _ hne
          by_cases htop : π = ⊤
          · simp [htop, htop0]
          · by_cases hπM : π ∈ M
            · rw [hother0 π (hM_sub hπM) hne, mul_zero]
            · simp [transportPr₂, htop, punif, hπM]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hsum_eq, abs_mul]
      have hpunif_le : |punif (twoBlockPartition S₀)| ≤ t / (M.card : ℝ) := by
        dsimp only [punif]
        split_ifs
        · rw [abs_of_nonneg (div_nonneg ht0 (le_of_lt hM_pos))]
        · rw [abs_zero]; exact div_nonneg ht0 (le_of_lt hM_pos)
      calc
        |punif (twoBlockPartition S₀)| * |rowProduct L (twoBlockPartition S₀)|
            ≤ (t / (M.card : ℝ)) * 1 :=
          mul_le_mul hpunif_le hbound1 (abs_nonneg _) (div_nonneg ht0 (le_of_lt hM_pos))
        _ = t / (M.card : ℝ) := mul_one _
    · push Not at hex
      have hall : ∀ S ∈ L, S = ∅ := hex
      have hfun : rowProduct L = fun _ => (1 : ℝ) := funext (rowProduct_eq_one_of_all_empty hall)
      rw [hfun, expect_const_one (isProbDist_diracTop K), expect_const_one hPr₂, sub_self, abs_zero]
      exact div_nonneg ht0 (le_of_lt hM_pos)

/-! ### 7. Exact `K = 6` counts (`31 / 25 / 10`), `ε = 1/32` (`31/32`), and non-vacuity -/

/-- Exact count of canonical bipartition representatives `A ⊆ Fin 6 \ {0}` of size `k`. -/
lemma card_subsets_fin5_card (k : ℕ) :
    ((Finset.univ.erase (0 : Fin 6)).powersetCard k).card = Nat.choose 5 k := by
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 6)),
    Finset.card_univ, Fintype.card_fin]

/-- Exact `K = 6`, `x_i = 1/6` bipartition counts:
- `31` total proper bipartitions (`2^5 - 1`)
- `25` SMART bipartitions (small side mass `> 1/4.30` and `> 1/3.86`, i.e. `min a (6-a) ≥ 2`)
- `10` CORE bipartitions (small side mass `> 1/2.5`, i.e. `min a (6-a) = 3`). -/
theorem k6_bipartition_counts :
    let reps := (Finset.univ.erase (0 : Fin 6)).powerset.erase ∅
    (properBipartitions 6).card = 31 ∧
    (reps.filter fun A => (100 : ℚ) / 430 < ((min A.card (6 - A.card) : ℕ) : ℚ) / 6).card = 25 ∧
    (reps.filter fun A => (100 : ℚ) / 386 < ((min A.card (6 - A.card) : ℕ) : ℚ) / 6).card = 25 ∧
    (reps.filter fun A => (10 : ℚ) / 25 < ((min A.card (6 - A.card) : ℕ) : ℚ) / 6).card = 10 := by
  intro reps
  have hcard_tot : (properBipartitions 6).card = 31 := by
    rw [card_properBipartitions (0 : Fin 6)]
    norm_num
  have hsmart_set : ∀ {u : ℚ}, (1 : ℚ) / 6 < u → u < 2 / 6 →
      (reps.filter fun A => u < ((min A.card (6 - A.card) : ℕ) : ℚ) / 6) =
        (Finset.univ.erase (0 : Fin 6)).powersetCard 2 ∪
        ((Finset.univ.erase (0 : Fin 6)).powersetCard 3 ∪
         (Finset.univ.erase (0 : Fin 6)).powersetCard 4) := by
    intro u hlo hhi
    ext A
    simp only [reps, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hne, hsub⟩, hgt⟩
      have hcard_pos : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hcard_le5 : A.card ≤ 5 := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 6)),
          Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hmin_ge2 : 2 ≤ min A.card (6 - A.card) := by
        by_contra hlt
        have hm1 : min A.card (6 - A.card) ≤ 1 := by omega
        have hm_q : ((min A.card (6 - A.card) : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hm1
        linarith
      have hc : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
      rcases hc with h | h | h
      · exact Or.inl ⟨hsub, h⟩
      · exact Or.inr (Or.inl ⟨hsub, h⟩)
      · exact Or.inr (Or.inr ⟨hsub, h⟩)
    · rintro (⟨hsub, h⟩ | ⟨hsub, h⟩ | ⟨hsub, h⟩)
      · refine ⟨⟨fun hemp => by simp [hemp] at h, hsub⟩, ?_⟩
        rw [h]; norm_num; linarith
      · refine ⟨⟨fun hemp => by simp [hemp] at h, hsub⟩, ?_⟩
        rw [h]; norm_num; linarith
      · refine ⟨⟨fun hemp => by simp [hemp] at h, hsub⟩, ?_⟩
        rw [h]; norm_num; linarith
  have hsmart_card :
      ((Finset.univ.erase (0 : Fin 6)).powersetCard 2 ∪
       ((Finset.univ.erase (0 : Fin 6)).powersetCard 3 ∪
        (Finset.univ.erase (0 : Fin 6)).powersetCard 4)).card = 25 := by
    have hd1 : Disjoint ((Finset.univ.erase (0 : Fin 6)).powersetCard 2)
        ((Finset.univ.erase (0 : Fin 6)).powersetCard 3 ∪
         (Finset.univ.erase (0 : Fin 6)).powersetCard 4) := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      simp only [Finset.mem_union, Finset.mem_powersetCard] at h2
      rcases h2 with ⟨_, c2⟩ | ⟨_, c2⟩ <;> omega
    have hd2 : Disjoint ((Finset.univ.erase (0 : Fin 6)).powersetCard 3)
        ((Finset.univ.erase (0 : Fin 6)).powersetCard 4) := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      card_subsets_fin5_card 2, card_subsets_fin5_card 3, card_subsets_fin5_card 4]
    decide
  have hcore_set :
      (reps.filter fun A => (10 : ℚ) / 25 < ((min A.card (6 - A.card) : ℕ) : ℚ) / 6) =
        (Finset.univ.erase (0 : Fin 6)).powersetCard 3 := by
    ext A
    simp only [reps, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hsub⟩, hgt⟩
      have hmin_ge3 : 3 ≤ min A.card (6 - A.card) := by
        by_contra hlt
        have hm2 : min A.card (6 - A.card) ≤ 2 := by omega
        have hm_q : ((min A.card (6 - A.card) : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hm2
        linarith
      exact ⟨hsub, by omega⟩
    · rintro ⟨hsub, h⟩
      refine ⟨⟨fun hemp => by simp [hemp] at h, hsub⟩, ?_⟩
      rw [h]; norm_num
  refine ⟨hcard_tot, ?_, ?_, ?_⟩
  · rw [hsmart_set (by norm_num) (by norm_num), hsmart_card]
  · rw [hsmart_set (by norm_num) (by norm_num), hsmart_card]
  · rw [hcore_set, card_subsets_fin5_card 3]; decide

/-- Concrete non-vacuous instantiation: `K = 6`, `x_i = 1/6`, `θ = 5/6`, `ε = 1/32`
gives `sSup (achievableGaps x θ ε) = 31 / 32`. -/
theorem k6_epsilon_one_over_32 :
    sSup (achievableGaps (fun _ : Fin 6 => (1 / 6 : ℝ)) (5 / 6) (1 / 32)) = 31 / 32 := by
  have h := minimax_erasure_modulus_sSup (K := 6) (by norm_num)
    (fun _ : Fin 6 => (1 / 6 : ℝ)) (0 : Fin 6) (5 / 6) (1 / 32)
    (fun _ => by norm_num)
    (by simp)
    (by norm_num)
    (by norm_num)
    (by norm_num)
  rw [h]
  norm_num

#print axioms sum_mobiusDivisorRow_avoiding_eq_prime_indicator
#print axioms card_properBipartitions
#print axioms rowProduct_bipartition_support
#print axioms erasure_modulus_upper_bound
#print axioms erasure_modulus_upper_bound_products
#print axioms erasure_modulus_witness
#print axioms minimax_erasure_modulus_isGreatest
#print axioms minimax_erasure_modulus_sSup
#print axioms common_reading_sensor_error
#print axioms cut_removal_indistinguishable
#print axioms restricted_transport_min_cost
#print axioms k6_bipartition_counts
#print axioms k6_epsilon_one_over_32

end

end MinimaxErasureModulus
