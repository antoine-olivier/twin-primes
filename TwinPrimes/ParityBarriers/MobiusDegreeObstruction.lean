import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Logarithmic Rank Obstruction on the Partition Lattice `Π_K`

Formalizes the exact finite combinatorial obstruction for `r`-linear divisor tests
against the Möbius function `μ_{Π_K}(⊥, ·)` of the partition lattice `Π_K := Setoid (Fin K)`:

1. **Binary pigeonhole lemma (`partition_of_r_subsets_card_le`,
   `exists_same_signature_of_two_pow_lt`)**: any `r` subsets `S : Fin r → Finset (Fin K)`
   induce a binary signature `subsetSig S : Fin K → Fin r → Bool` whose equivalence
   relation `Setoid.ker (subsetSig S)` has at most `2 ^ r` classes; whenever `2 ^ r < K`,
   there exist two distinct elements `i ≠ j` in `Fin K` with the exact same membership
   signature `∀ a : Fin r, (i ∈ S a ↔ j ∈ S a)`.
2. **Partition-lattice consequence (`exists_merge_pair_of_two_pow_lt`,
   `sigPartition_ne_bot_of_two_pow_lt`)**: any partition `σ : Setoid (Fin K)` coarsening
   `sigPartition S` merges at least one distinct pair `i ≠ j` (block of size `≥ 2`),
   so `σ ≠ ⊥`.
3. **Exact Möbius vanishing (`mobiusBot`, `sum_mobiusBot_lowerSet`, `mobiusBot_unique`,
   `r_linear_divisor_vanishes_on_mobius`, `r_divisor_indicator_vanishes_on_mobius`,
   `weighted_r_linear_vanishes_on_mobius`)**: defining the unique poset Möbius function
   `mobiusBot : Π_K → ℤ` (with `mobiusBot ⊥ = 1`), every `r`-tuple of divisors and every
   weighted `r`-linear divisor functional pairs to `0` against `μ_{Π_K}(⊥, ·)` whenever
   `2 ^ r < K`.
4. **Rank-5 quadratic divisor obstruction (`quadratic_sieve_blind_to_rank5`,
   `quadratic_sieve_functional_blind_to_rank5`)**: since `2 ^ 2 = 4 < 5`, any pair of
   divisors `(S₁, S₂)` induces a partition `σ(S₁, S₂) > ⊥` that cannot separate the 5
   prime factors of `Π_5`, and every `π`-independent (size-only) quadratic divisor form
   (such as `τ_{≤θ}(n)²`) evaluates to `0` against `μ_{Π_5}(⊥, ·)`. Note: Selberg `Λ²`
   weights carry the quotient Möbius sign `(-1)^{|blocks_π(S)|}` which depends on `π`
   and are outside this class.

Scope: 100% finite combinatorics on `Setoid (Fin K)`; zero analytic assumptions,
`0 sorry`, `0 native_decide`, standard axioms only.

@domain ParityBarriers
@role obstruction
@status verified
@requires Mathlib.Data.Setoid.Basic, Mathlib.Data.Setoid.Partition, Mathlib.Data.Fintype.Pigeonhole, Mathlib.Data.Fintype.BigOperators, Mathlib.Data.Fintype.Pi, Mathlib.Data.Fintype.EquivFin, Mathlib.Data.Finite.Prod, Mathlib.Algebra.BigOperators.Ring.Finset
@provides subsetSig, sigPartition, isBlockUnion, partition_of_r_subsets_card_le, exists_same_signature_of_two_pow_lt, exists_merge_pair_of_two_pow_lt, sigPartition_ne_bot_of_two_pow_lt, mobiusBot, mobiusBot_bot, sum_mobiusBot_lowerSet, mobiusBot_unique, r_linear_divisor_vanishes_on_mobius, r_divisor_indicator_vanishes_on_mobius, weighted_r_linear_vanishes_on_mobius, quadratic_sieve_blind_to_rank5, quadratic_sieve_functional_blind_to_rank5
@combines-with TwinPrimes.ParityBarriers.Rank4DivisorTest, TwinPrimes.ParityBarriers.ParityObstruction, TwinPrimes.ParityBarriers.ConjugateBilateral
-/

namespace TwinPrimes.ParityBarriers.MobiusDegreeObstruction

open scoped BigOperators

/-! ### 1. Binary signature and pigeonhole lemma -/

/-- Binary signature induced by `r` subsets `S : Fin r → Finset (Fin K)`:
`subsetSig S i a = true` iff `i ∈ S a`. -/
def subsetSig {K r : ℕ} (S : Fin r → Finset (Fin K)) (i : Fin K) (a : Fin r) : Bool :=
  decide (i ∈ S a)

/-- Equivalence relation (partition in `Π_K`) induced by `r` subsets `S : Fin r → Finset (Fin K)`. -/
def sigPartition {K r : ℕ} (S : Fin r → Finset (Fin K)) : Setoid (Fin K) :=
  Setoid.ker (subsetSig S)

/-- A subset `T ⊆ Fin K` is a union of blocks of a partition `π : Setoid (Fin K)` iff
membership in `T` is invariant under `π`-equivalence. -/
def isBlockUnion {K : ℕ} (π : Setoid (Fin K)) (T : Finset (Fin K)) : Prop :=
  ∀ i j : Fin K, π i j → (i ∈ T ↔ j ∈ T)

lemma subsetSig_eq_iff {K r : ℕ} (S : Fin r → Finset (Fin K)) (i j : Fin K) :
    subsetSig S i = subsetSig S j ↔ ∀ a : Fin r, (i ∈ S a ↔ j ∈ S a) := by
  constructor
  · intro h a
    have ha : decide (i ∈ S a) = decide (j ∈ S a) := congrFun h a
    by_cases hi : i ∈ S a <;> by_cases hj : j ∈ S a <;> simp [hi, hj] at ha ⊢
  · intro h
    funext a
    unfold subsetSig
    by_cases hi : i ∈ S a
    · have hj : j ∈ S a := (h a).mp hi
      simp [hi, hj]
    · have hj : j ∉ S a := fun hj => hi ((h a).mpr hj)
      simp [hi, hj]

lemma sigPartition_rel_iff {K r : ℕ} (S : Fin r → Finset (Fin K)) (i j : Fin K) :
    sigPartition S i j ↔ ∀ a : Fin r, (i ∈ S a ↔ j ∈ S a) :=
  (Setoid.ker_def (f := subsetSig S)).trans (subsetSig_eq_iff S i j)

lemma all_isBlockUnion_iff_le_sigPartition {K r : ℕ}
    (π : Setoid (Fin K)) (S : Fin r → Finset (Fin K)) :
    (∀ a : Fin r, isBlockUnion π (S a)) ↔ π ≤ sigPartition S := by
  constructor
  · intro h i j hij
    exact (sigPartition_rel_iff S i j).mpr fun a => h a i j hij
  · intro h a i j hij
    exact (sigPartition_rel_iff S i j).mp (h hij) a

lemma card_binary_signatures (r : ℕ) : Fintype.card (Fin r → Bool) = 2 ^ r := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Binary pigeonhole class bound**: the equivalence relation `Setoid.ker sig`
induced by any binary signature `sig : Fin K → Fin r → Bool` has at most `2 ^ r`
equivalence classes. -/
theorem partition_of_r_subsets_card_le {K r : ℕ} (sig : Fin K → Fin r → Bool)
    [Fintype (Setoid.ker sig).classes] :
    Fintype.card (Setoid.ker sig).classes ≤ 2 ^ r := by
  calc
    Fintype.card (Setoid.ker sig).classes
        ≤ Fintype.card (Fin r → Bool) := Setoid.card_classes_ker_le sig
    _ = 2 ^ r := card_binary_signatures r

/-- **Binary pigeonhole collision lemma**: if `2 ^ r < K`, then for any `r` subsets
`S : Fin r → Finset (Fin K)`, there exist two distinct elements `i ≠ j` in `Fin K`
sharing the exact same membership signature across all `r` subsets. -/
theorem exists_same_signature_of_two_pow_lt {K r : ℕ} (h : 2 ^ r < K)
    (S : Fin r → Finset (Fin K)) :
    ∃ i j : Fin K, i ≠ j ∧ ∀ a : Fin r, (i ∈ S a ↔ j ∈ S a) := by
  have hcard : Fintype.card (Fin r → Bool) < Fintype.card (Fin K) := by
    rw [card_binary_signatures, Fintype.card_fin]
    exact h
  obtain ⟨i, j, hij, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt (subsetSig S) hcard
  exact ⟨i, j, hij, (subsetSig_eq_iff S i j).mp hsig⟩

/-! ### 2. Consequence on the partition lattice `Π_K := Setoid (Fin K)` -/

/-- **Partition-lattice collision**: if `2 ^ r < K` and `σ : Setoid (Fin K)` merges
every pair of elements with the same binary signature across `S` (`sigPartition S ≤ σ`),
then `σ` contains a merged distinct pair `i ≠ j` (a block of size `≥ 2`) and `σ ≠ ⊥`. -/
theorem exists_merge_pair_of_two_pow_lt {K r : ℕ} (h : 2 ^ r < K)
    (S : Fin r → Finset (Fin K)) (σ : Setoid (Fin K))
    (hσ : sigPartition S ≤ σ) :
    (∃ i j : Fin K, i ≠ j ∧ σ i j) ∧ σ ≠ ⊥ := by
  obtain ⟨i, j, hij, hsame⟩ := exists_same_signature_of_two_pow_lt h S
  have hrel : σ i j := hσ ((sigPartition_rel_iff S i j).mpr hsame)
  refine ⟨⟨i, j, hij, hrel⟩, ?_⟩
  intro hbot
  rw [hbot, Setoid.bot_def] at hrel
  exact hij hrel

/-- Corollary: `sigPartition S ≠ ⊥` (equivalently `⊥ < sigPartition S`) whenever `2 ^ r < K`. -/
theorem sigPartition_ne_bot_of_two_pow_lt {K r : ℕ} (h : 2 ^ r < K)
    (S : Fin r → Finset (Fin K)) :
    sigPartition S ≠ ⊥ :=
  (exists_merge_pair_of_two_pow_lt h S (sigPartition S) le_rfl).2

/-! ### 3. Poset Möbius function `μ(⊥, ·)` and exact vanishing on `Π_K` -/

open Classical

/-- `Setoid α` is finite whenever `α` is finite, via its injective coercion to binary relations. -/
instance instFiniteSetoid {α : Type*} [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α => (⇑r : α → α → Prop))
    (fun _ _ h => Setoid.eq_iff_rel_eq.mpr h)

/-- Classical `Fintype` instance on the partition lattice `Π_K := Setoid (Fin K)`. -/
noncomputable instance instFintypeSetoidFin (K : ℕ) : Fintype (Setoid (Fin K)) :=
  Fintype.ofFinite (Setoid (Fin K))

/-- Lower set `{π | π ≤ σ}` in a finite partial order. -/
noncomputable def lowerSet {P : Type*} [Fintype P] [PartialOrder P] (σ : P) : Finset P :=
  Finset.univ.filter (· ≤ σ)

/-- Strict lower set `{τ | τ < σ}` in a finite partial order. -/
noncomputable def strictLowerSet {P : Type*} [Fintype P] [PartialOrder P] (σ : P) : Finset P :=
  Finset.univ.filter (· < σ)

private lemma strictLowerSet_card_lt {P : Type*} [Fintype P] [PartialOrder P]
    {τ σ : P} (h : τ < σ) :
    (strictLowerSet τ).card < (strictLowerSet σ).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_exists_subset_erase.mpr ?_)
  refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, h⟩, ?_⟩
  intro x hx
  have hxτ : x < τ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_erase.mpr
    ⟨ne_of_lt hxτ, Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_trans hxτ h⟩⟩

private lemma wf_lt_finite {P : Type*} [Fintype P] [PartialOrder P] :
    WellFounded (fun τ σ : P => τ < σ) :=
  Subrelation.wf (fun {_ _} h => strictLowerSet_card_lt h)
    (InvImage.wf (fun σ : P => (strictLowerSet σ).card) Nat.lt_wfRel.wf)

private lemma self_notMem_strictLowerSet {P : Type*} [Fintype P] [PartialOrder P] (σ : P) :
    σ ∉ strictLowerSet σ := by
  intro h
  exact lt_irrefl σ (Finset.mem_filter.mp h).2

private lemma lowerSet_eq_insert_strictLowerSet {P : Type*} [Fintype P] [PartialOrder P] (σ : P) :
    lowerSet σ = insert σ (strictLowerSet σ) := by
  ext π
  simp only [lowerSet, strictLowerSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · exact le_rfl
    · exact le_of_lt hlt

private lemma strictLowerSet_bot {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] :
    strictLowerSet (⊥ : P) = ∅ := by
  ext π
  simp [strictLowerSet, not_lt_bot]

/-- Poset Möbius function `μ(⊥, σ)` on any finite partial order with bottom element `⊥`,
defined by well-founded recursion on `<`: `μ(⊥, ⊥) = 1` and
`μ(⊥, σ) = - ∑_{τ < σ} μ(⊥, τ)` for `σ ≠ ⊥`. -/
noncomputable def mobiusBot {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] : P → ℤ :=
  WellFounded.fix wf_lt_finite fun σ ih =>
    if σ = ⊥ then 1
    else - ∑ τ ∈ (strictLowerSet σ).attach, ih τ.1 (Finset.mem_filter.mp τ.2).2

/-- At the discrete partition `⊥`, the Möbius weight is `1` (hence non-trivial). -/
theorem mobiusBot_bot {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] :
    mobiusBot (⊥ : P) = 1 := by
  unfold mobiusBot
  rw [WellFounded.fix_eq]
  simp

/-- Recursive characterization of `mobiusBot` away from `⊥`. -/
theorem mobiusBot_of_ne_bot {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P]
    {σ : P} (hσ : σ ≠ ⊥) :
    mobiusBot σ = - ∑ τ ∈ strictLowerSet σ, mobiusBot τ := by
  conv_lhs => unfold mobiusBot; rw [WellFounded.fix_eq]
  rw [if_neg hσ]
  congr 1
  exact Finset.sum_attach (strictLowerSet σ) (fun τ => mobiusBot τ)

/-- Fundamental Möbius identity on any finite poset with bottom element `⊥`:
`∑_{π ≤ σ} μ(⊥, π) = 1` if `σ = ⊥`, and `0` if `σ ≠ ⊥`. -/
theorem sum_mobiusBot_lowerSet {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P] (σ : P) :
    ∑ π ∈ lowerSet σ, mobiusBot π = if σ = ⊥ then 1 else 0 := by
  rw [lowerSet_eq_insert_strictLowerSet, Finset.sum_insert (self_notMem_strictLowerSet σ)]
  by_cases hσ : σ = ⊥
  · subst hσ
    rw [mobiusBot_bot, strictLowerSet_bot, Finset.sum_empty, add_zero, if_pos rfl]
  · rw [mobiusBot_of_ne_bot hσ, if_neg hσ, neg_add_cancel]

/-- Uniqueness of the poset Möbius function: any `f : P → ℤ` satisfying
`∑_{π ≤ σ} f π = (if σ = ⊥ then 1 else 0)` for all `σ : P` equals `mobiusBot`. -/
theorem mobiusBot_unique {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P]
    (f : P → ℤ)
    (hf : ∀ σ : P, ∑ π ∈ lowerSet σ, f π = if σ = ⊥ then 1 else 0) :
    f = mobiusBot := by
  funext σ
  refine WellFounded.induction (C := fun τ => f τ = mobiusBot τ) wf_lt_finite σ fun σ ih => ?_
  have h1 := hf σ
  have h2 := sum_mobiusBot_lowerSet σ
  rw [lowerSet_eq_insert_strictLowerSet, Finset.sum_insert (self_notMem_strictLowerSet σ)] at h1 h2
  have hsum : ∑ τ ∈ strictLowerSet σ, f τ = ∑ τ ∈ strictLowerSet σ, mobiusBot τ := by
    refine Finset.sum_congr rfl fun τ hτ => ?_
    exact ih τ (Finset.mem_filter.mp hτ).2
  rw [hsum] at h1
  omega

/-- For any non-discrete partition `σ ≠ ⊥` in `Π_K`, the Möbius sum over all
refinements `π ≤ σ` vanishes identically. -/
theorem sum_mobiusBot_eq_zero_of_ne_bot {K : ℕ} {σ : Setoid (Fin K)} (hσ : σ ≠ ⊥) :
    ∑ π ∈ lowerSet σ, mobiusBot π = 0 := by
  rw [sum_mobiusBot_lowerSet, if_neg hσ]

/-- **Logarithmic Rank Theorem on `Π_K` (exact Möbius vanishing)**:
Whenever `2 ^ r < K`, for any `r` subsets `S : Fin r → Finset (Fin K)` and any
partition `σ : Setoid (Fin K)` coarsening `sigPartition S` (in particular
`σ = sigPartition S` itself), the Möbius sum over all refinements `π ≤ σ` vanishes:
`∑_{π ≤ σ} μ_{Π_K}(⊥, π) = 0`. -/
theorem r_linear_divisor_vanishes_on_mobius {K r : ℕ} (h : 2 ^ r < K)
    (S : Fin r → Finset (Fin K)) (σ : Setoid (Fin K))
    (hσ : sigPartition S ≤ σ) :
    ∑ π ∈ lowerSet σ, mobiusBot π = 0 :=
  sum_mobiusBot_eq_zero_of_ne_bot (exists_merge_pair_of_two_pow_lt h S σ hσ).2

/-- Indicator form of `r_linear_divisor_vanishes_on_mobius`:
summing `μ_{Π_K}(⊥, π)` over all partitions `π ∈ Π_K` for which all `r` divisors
`S 0, …, S (r - 1)` are unions of blocks of `π` equals `0` whenever `2 ^ r < K`. -/
theorem r_divisor_indicator_vanishes_on_mobius {K r : ℕ} (h : 2 ^ r < K)
    (S : Fin r → Finset (Fin K)) :
    ∑ π : Setoid (Fin K),
      (if ∀ a : Fin r, isBlockUnion π (S a) then mobiusBot π else 0) = 0 := by
  have hfilter :
      (∑ π : Setoid (Fin K),
        if ∀ a : Fin r, isBlockUnion π (S a) then mobiusBot π else 0)
      = ∑ π ∈ lowerSet (sigPartition S), mobiusBot π := by
    rw [lowerSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hbu : ∀ a : Fin r, isBlockUnion π (S a)
    · have hle : π ≤ sigPartition S := (all_isBlockUnion_iff_le_sigPartition π S).mp hbu
      simp [hbu, hle]
    · have hnle : ¬ (π ≤ sigPartition S) :=
        fun hle => hbu ((all_isBlockUnion_iff_le_sigPartition π S).mpr hle)
      simp [hbu, hnle]
  rw [hfilter]
  exact r_linear_divisor_vanishes_on_mobius h S (sigPartition S) le_rfl

/-- **Full `r`-linear divisor functional obstruction on `Π_K`**:
For any commutative ring `R` and any weight `w : (Fin r → Finset (Fin K)) → R` on
`r`-tuples of divisors, the weighted `r`-linear functional
`F(π) = ∑_S 1_{∀ a, isBlockUnion π (S a)} · w S` pairs to `0` against `μ_{Π_K}(⊥, π)`
whenever `2 ^ r < K`. -/
theorem weighted_r_linear_vanishes_on_mobius {K r : ℕ} {R : Type*} [CommRing R]
    (h : 2 ^ r < K) (w : (Fin r → Finset (Fin K)) → R) :
    ∑ π : Setoid (Fin K),
      (mobiusBot π : R) *
        (∑ S : Fin r → Finset (Fin K),
          if ∀ a : Fin r, isBlockUnion π (S a) then w S else 0) = 0 := by
  have hswap :
      (∑ π : Setoid (Fin K),
        (mobiusBot π : R) *
          (∑ S : Fin r → Finset (Fin K),
            if ∀ a : Fin r, isBlockUnion π (S a) then w S else 0))
      = ∑ S : Fin r → Finset (Fin K),
          (∑ π : Setoid (Fin K),
            if ∀ a : Fin r, isBlockUnion π (S a) then (mobiusBot π : R) else 0) * w S := by
    calc
      (∑ π : Setoid (Fin K),
          (mobiusBot π : R) *
            (∑ S : Fin r → Finset (Fin K),
              if ∀ a : Fin r, isBlockUnion π (S a) then w S else 0))
          = ∑ π : Setoid (Fin K), ∑ S : Fin r → Finset (Fin K),
              (mobiusBot π : R) *
                (if ∀ a : Fin r, isBlockUnion π (S a) then w S else 0) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ S : Fin r → Finset (Fin K), ∑ π : Setoid (Fin K),
              (mobiusBot π : R) *
                (if ∀ a : Fin r, isBlockUnion π (S a) then w S else 0) := by
            exact Finset.sum_comm
      _ = ∑ S : Fin r → Finset (Fin K),
            (∑ π : Setoid (Fin K),
              if ∀ a : Fin r, isBlockUnion π (S a) then (mobiusBot π : R) else 0) * w S := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun π _ => ?_
            by_cases hbu : ∀ a : Fin r, isBlockUnion π (S a) <;> simp [hbu]
  rw [hswap]
  refine Finset.sum_eq_zero fun S _ => ?_
  have hZ :
      (∑ π : Setoid (Fin K),
        if ∀ a : Fin r, isBlockUnion π (S a) then mobiusBot π else 0) = 0 :=
    r_divisor_indicator_vanishes_on_mobius h S
  have hcast :
      (∑ π : Setoid (Fin K),
        if ∀ a : Fin r, isBlockUnion π (S a) then (mobiusBot π : R) else 0)
      = ((∑ π : Setoid (Fin K),
          if ∀ a : Fin r, isBlockUnion π (S a) then mobiusBot π else 0 : ℤ) : R) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hbu : ∀ a : Fin r, isBlockUnion π (S a) <;> simp [hbu]
  rw [hcast, hZ, Int.cast_zero, zero_mul]

/-! ### 4. Specialized Rank-5 Quadratic Sieve Obstruction (`2^2 < 5`) -/

/-- Pair-to-family adapter `Fin 2 → Finset (Fin K)`. -/
def pairFamily {K : ℕ} (S₁ S₂ : Finset (Fin K)) : Fin 2 → Finset (Fin K) :=
  fun a => if a.1 = 0 then S₁ else S₂

/-- **Rank-5 Quadratic Sieve Obstruction (`2^2 < 5`)**:
For any pair of divisors `(S₁, S₂)` on a 5-prime-factor integer (`Π_5`), the induced
partition `σ = sigPartition (pairFamily S₁ S₂)` satisfies:
1. `⊥ < σ` (strictly coarser than the discrete partition — cannot separate the 5 primes),
2. `∃ i j : Fin 5, i ≠ j ∧ (i ∈ S₁ ↔ j ∈ S₁) ∧ (i ∈ S₂ ↔ j ∈ S₂)`,
3. `∑_{π ≤ σ} μ_{Π_5}(⊥, π) = 0`. -/
theorem quadratic_sieve_blind_to_rank5 (S₁ S₂ : Finset (Fin 5)) :
    let σ := sigPartition (pairFamily S₁ S₂)
    (⊥ < σ) ∧
    (∃ i j : Fin 5, i ≠ j ∧ (i ∈ S₁ ↔ j ∈ S₁) ∧ (i ∈ S₂ ↔ j ∈ S₂)) ∧
    (∑ π ∈ lowerSet σ, mobiusBot π = 0) := by
  intro σ
  have hlt : 2 ^ 2 < 5 := by decide
  have hmerge := exists_merge_pair_of_two_pow_lt hlt (pairFamily S₁ S₂) σ le_rfl
  refine ⟨bot_lt_iff_ne_bot.mpr hmerge.2, ?_, ?_⟩
  · obtain ⟨i, j, hij, hsame⟩ := exists_same_signature_of_two_pow_lt hlt (pairFamily S₁ S₂)
    have h0 : i ∈ S₁ ↔ j ∈ S₁ := by simpa [pairFamily] using hsame ⟨0, by decide⟩
    have h1 : i ∈ S₂ ↔ j ∈ S₂ := by simpa [pairFamily] using hsame ⟨1, by decide⟩
    exact ⟨i, j, hij, h0, h1⟩
  · exact r_linear_divisor_vanishes_on_mobius hlt (pairFamily S₁ S₂) σ le_rfl

/-- **Arbitrary `π`-independent (size-only) quadratic divisor functional blindness on `Π_5`**:
For any commutative ring `R` and any `π`-independent quadratic divisor weight
`w : Finset (Fin 5) → Finset (Fin 5) → R` (e.g. `τ_{≤θ}(n)²` or any size-only pair
weight), the quadratic divisor form
`Q(π) = ∑_{S₁, S₂} 1_{S₁, S₂ block-unions of π} · w S₁ S₂` pairs to `0` against
`μ_{Π_5}(⊥, ·)`. (Weights carrying `μ(d)` depend on `|blocks_π(S)|` and are excluded.) -/
theorem quadratic_sieve_functional_blind_to_rank5 {R : Type*} [CommRing R]
    (w : Finset (Fin 5) → Finset (Fin 5) → R) :
    ∑ π : Setoid (Fin 5),
      (mobiusBot π : R) *
        (∑ S₁ : Finset (Fin 5), ∑ S₂ : Finset (Fin 5),
          if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then w S₁ S₂ else 0) = 0 := by
  have hlt : 2 ^ 2 < 5 := by decide
  have hswap :
      (∑ π : Setoid (Fin 5),
        (mobiusBot π : R) *
          (∑ S₁ : Finset (Fin 5), ∑ S₂ : Finset (Fin 5),
            if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then w S₁ S₂ else 0))
      = ∑ S₁ : Finset (Fin 5), ∑ S₂ : Finset (Fin 5),
          (∑ π : Setoid (Fin 5),
            if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then (mobiusBot π : R) else 0) * w S₁ S₂ := by
    calc
      (∑ π : Setoid (Fin 5),
          (mobiusBot π : R) *
            (∑ S₁ : Finset (Fin 5), ∑ S₂ : Finset (Fin 5),
              if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then w S₁ S₂ else 0))
          = ∑ π : Setoid (Fin 5), ∑ S₁ : Finset (Fin 5), ∑ S₂ : Finset (Fin 5),
              (mobiusBot π : R) *
                (if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then w S₁ S₂ else 0) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ S₁ : Finset (Fin 5), ∑ π : Setoid (Fin 5), ∑ S₂ : Finset (Fin 5),
              (mobiusBot π : R) *
                (if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then w S₁ S₂ else 0) := by
            exact Finset.sum_comm
      _ = ∑ S₁ : Finset (Fin 5), ∑ S₂ : Finset (Fin 5), ∑ π : Setoid (Fin 5),
              (mobiusBot π : R) *
                (if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then w S₁ S₂ else 0) := by
            refine Finset.sum_congr rfl fun S₁ _ => ?_
            exact Finset.sum_comm
      _ = ∑ S₁ : Finset (Fin 5), ∑ S₂ : Finset (Fin 5),
            (∑ π : Setoid (Fin 5),
              if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then (mobiusBot π : R) else 0) * w S₁ S₂ := by
            refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun π _ => ?_
            by_cases hbu : isBlockUnion π S₁ ∧ isBlockUnion π S₂ <;> simp [hbu]
  rw [hswap]
  refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun S₂ _ => ?_
  have hpair :
      (∑ π : Setoid (Fin 5),
        if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then mobiusBot π else 0) = 0 := by
    have heq :
        (∑ π : Setoid (Fin 5),
          if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then mobiusBot π else 0)
        = ∑ π : Setoid (Fin 5),
            if ∀ a : Fin 2, isBlockUnion π (pairFamily S₁ S₂ a) then mobiusBot π else 0 := by
      refine Finset.sum_congr rfl fun π _ => ?_
      have hiff : (isBlockUnion π S₁ ∧ isBlockUnion π S₂) ↔
          (∀ a : Fin 2, isBlockUnion π (pairFamily S₁ S₂ a)) := by
        constructor
        · rintro ⟨h1, h2⟩ ⟨k, hk⟩
          match k, hk with
          | 0, _ => exact h1
          | 1, _ => exact h2
          | _ + 2, hk => exact False.elim (by omega)
        · intro hall
          exact ⟨by simpa [pairFamily] using hall ⟨0, by decide⟩,
                 by simpa [pairFamily] using hall ⟨1, by decide⟩⟩
      by_cases hbu : isBlockUnion π S₁ ∧ isBlockUnion π S₂
      · simp [hbu, hiff.mp hbu]
      · have hbu' : ¬ ∀ a : Fin 2, isBlockUnion π (pairFamily S₁ S₂ a) :=
          fun h' => hbu (hiff.mpr h')
        simp [hbu, hbu']
    rw [heq]
    exact r_divisor_indicator_vanishes_on_mobius hlt (pairFamily S₁ S₂)
  have hcast :
      (∑ π : Setoid (Fin 5),
        if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then (mobiusBot π : R) else 0)
      = ((∑ π : Setoid (Fin 5),
          if isBlockUnion π S₁ ∧ isBlockUnion π S₂ then mobiusBot π else 0 : ℤ) : R) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hbu : isBlockUnion π S₁ ∧ isBlockUnion π S₂ <;> simp [hbu]
  rw [hcast, hpair, Int.cast_zero, zero_mul]

#print axioms partition_of_r_subsets_card_le
#print axioms exists_same_signature_of_two_pow_lt
#print axioms exists_merge_pair_of_two_pow_lt
#print axioms sigPartition_ne_bot_of_two_pow_lt
#print axioms mobiusBot_bot
#print axioms sum_mobiusBot_lowerSet
#print axioms mobiusBot_unique
#print axioms r_linear_divisor_vanishes_on_mobius
#print axioms r_divisor_indicator_vanishes_on_mobius
#print axioms weighted_r_linear_vanishes_on_mobius
#print axioms quadratic_sieve_blind_to_rank5
#print axioms quadratic_sieve_functional_blind_to_rank5

end TwinPrimes.ParityBarriers.MobiusDegreeObstruction
