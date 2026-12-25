import TwinPrimes.ParityBarriers.MobiusDegreeObstruction
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Exact Phase Transition for `π`-Dependent Weights and Selberg `Λ²` on `Π_K`

Extends `MobiusDegreeObstruction` from `π`-independent (size-only) divisor tests to
**arbitrary `π`-dependent divisor functionals** — including the genuine Selberg sieve
`Λ²(n_π) = (∑_{d | n_π} μ(d) g(d))²` whose arithmetic Möbius sign
`μ(d) = (-1)^{|blocks_π(S)|}` depends on the partition `π`.

Main theorems (100% finite combinatorics + ordered-ring arithmetic, `0 sorry`,
`0 native_decide`, standard axioms only):

1. **Universal `U`-restricted Möbius vanishing (`fiber_mobius_sum_eq_zero`,
   `pi_dependent_vanishes_of_complement_ge_two`)**:
   Whenever a subset `U : Finset (Fin K)` leaves at least two elements outside
   (`∃ i j, i ≠ j ∧ i ∉ U ∧ j ∉ U`), the Möbius sum over every restriction fiber
   `{π ∈ Π_K : isBlockUnion π U ∧ π|_U = ρ}` vanishes identically. Consequently,
   **every** `π`-dependent functional `F : Π_K → R` supported on `isBlockUnion π U`
   whose value depends only on the restriction `π|_U` (including `(-1)^{|blocks_π(S)|}`,
   `|blocks_π(S)|`, and arbitrary multiplicative/Selberg weights on divisors supported
   in `U`) pairs to `0` against `μ_{Π_K}(⊥, ·)`.
2. **Sharp LCM / Selberg threshold (`complement_ge_two_of_sum_lt_one_sub_max`,
   `selberg_lcm_vanishes_below_threshold`, `selberg_individual_vanishes_below_half_threshold`)**:
   For log-sizes `x : Fin K → ℚ` with `∑ i, x i = 1` and `∀ i, x i ≤ x_max`:
   - Under the genuine Selberg LCM constraint `lcm(d₁, d₂) ≤ X^ϑ`
     (`∑_{i ∈ S₁ ∪ S₂} x i ≤ ϑ`), if `ϑ < 1 - x_max`, then `|(S₁ ∪ S₂)ᶜ| ≥ 2`, so
     **every** `π`-dependent quadratic divisor form (including Selberg `Λ²`) vanishes
     identically on `μ_{Π_K}`.
   - Under individual truncation `d₁, d₂ ≤ X^θ` (`∑_{S₁} x i ≤ θ`, `∑_{S₂} x i ≤ θ`)
     with `x i ≥ 0`, if `2 * θ < 1 - x_max` (in particular Bombieri–Vinogradov
     `θ = 1/4` whenever `x_max < 1/2`), **every** Selberg `Λ²` form vanishes
     identically on `μ_{Π_K}`.

3. **Sharp converse for all `K ≥ 1` (`sum_mobiusDivisorRow_avoiding_eq_prime_indicator`,
   `no_prime_erasure_at_or_above_threshold`)**:
   Fixing `i₀` with `x i₀ = x_max`, summing the Selberg `(S, ∅)` rows over all
   `S ⊆ [K] \ {i₀}` recovers the exact prime indicator `if π = ⊤ then 1 else 0`.
   Consequently, whenever `ϑ ≥ 1 - x_max`, every weight `w : Π_K → R` annihilating
   Selberg `Λ²` (or even signed linear rows) satisfies `w ⊤ = 0` (zero prime erasure).

4. **Semiprime isolation for all `K ≥ 2` (`sum_selbergPairRow_semiprime_eq_indicator`,
   `no_semiprime_erasure_untruncated`)**:
   For any proper bipartition `τ = twoBlockPartition B₁` (`i₁ ∈ B₁`, `i₂ ∈ B₁ᶜ`),
   summing the Selberg `Λ²` rows `(T₁ ∪ (B₁ᶜ \ T₂), B₁ᶜ)` over `T₁ ⊆ B₁ \ {i₁}` and
   `T₂ ⊆ B₁ᶜ \ {i₂}` recovers the exact indicator `if π = τ then 1 else 0`.
   Hence every vector `w` in the untruncated Selberg `Λ²` kernel satisfies `w τ = 0`
   on all primes (`|π| = 1`) AND all semiprimes (`|π| = 2`), confining any kernel
   (guaranteed for `K ≥ 12` by Burnside `B_K > 4^{K-1} + 2^{K-1}`) strictly to
   composites with `|π| ≥ 3` prime factors.

@domain ParityBarriers
@role obstruction
@status verified
@requires TwinPrimes.ParityBarriers.MobiusDegreeObstruction, Mathlib.Data.Rat.Defs, Mathlib.Algebra.Order.BigOperators.Group.Finset, Mathlib.Tactic.Linarith
@provides restrictU, collapseComplement, fiber_mobius_sum_eq_zero, pi_dependent_vanishes_of_complement_ge_two, complement_ge_two_of_sum_lt_one_sub_max, selberg_lcm_vanishes_below_threshold, selberg_individual_vanishes_below_half_threshold, sum_mobiusDivisorRow_avoiding_eq_prime_indicator, no_prime_erasure_at_or_above_threshold, selbergPairRow, twoBlockPartition, sum_selbergPairRow_semiprime_eq_indicator, no_semiprime_erasure_untruncated
@combines-with TwinPrimes.ParityBarriers.MobiusDegreeObstruction, TwinPrimes.ParityBarriers.RankKPeelingBound
-/

namespace TwinPrimes.ParityBarriers.MobiusSelbergThreshold

open scoped BigOperators
open TwinPrimes.ParityBarriers.MobiusDegreeObstruction
open Classical

noncomputable section

/-- Classical `Fintype` instance on `Setoid {a : Fin K // a ∈ U}`. -/
instance instFintypeSetoidSubtype {K : ℕ} (U : Finset (Fin K)) :
    Fintype (Setoid {a : Fin K // a ∈ U}) :=
  Fintype.ofFinite (Setoid {a : Fin K // a ∈ U})

/-! ### 1. Restriction to `U` and complement collapse on `Π_K` -/

/-- Restriction of a partition `π : Setoid (Fin K)` to the subtype `{a : Fin K // a ∈ U}`. -/
def restrictU {K : ℕ} (U : Finset (Fin K)) (π : Setoid (Fin K)) :
    Setoid {a : Fin K // a ∈ U} where
  r x y := π x.1 y.1
  iseqv := ⟨fun x => π.iseqv.refl x.1,
            fun h => π.iseqv.symm h,
            fun h1 h2 => π.iseqv.trans h1 h2⟩

/-- Given a partition `ρ` on `U`, extend it to `Fin K` by collapsing all of `Uᶜ` into a
single block. -/
def collapseComplement {K : ℕ} (U : Finset (Fin K)) (ρ : Setoid {a : Fin K // a ∈ U}) :
    Setoid (Fin K) where
  r a b :=
    (∃ (ha : a ∈ U) (hb : b ∈ U), ρ ⟨a, ha⟩ ⟨b, hb⟩) ∨ (a ∉ U ∧ b ∉ U)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      by_cases ha : a ∈ U
      · exact Or.inl ⟨ha, ha, ρ.iseqv.refl ⟨a, ha⟩⟩
      · exact Or.inr ⟨ha, ha⟩
    · intro a b hab
      rcases hab with ⟨ha, hb, h⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨hb, ha, ρ.iseqv.symm h⟩
      · exact Or.inr ⟨hb, ha⟩
    · intro a b c hab hbc
      rcases hab with ⟨ha, hb, h1⟩ | ⟨ha, hb⟩
      · rcases hbc with ⟨_, hc, h2⟩ | ⟨hnb, _⟩
        · exact Or.inl ⟨ha, hc, ρ.iseqv.trans h1 h2⟩
        · exact False.elim (hnb hb)
      · rcases hbc with ⟨hb', _, _⟩ | ⟨_, hc⟩
        · exact False.elim (hb hb')
        · exact Or.inr ⟨ha, hc⟩

lemma collapseComplement_ne_bot {K : ℕ} {U : Finset (Fin K)}
    (hcomp : ∃ i j : Fin K, i ≠ j ∧ i ∉ U ∧ j ∉ U)
    (ρ : Setoid {a : Fin K // a ∈ U}) :
    collapseComplement U ρ ≠ ⊥ := by
  obtain ⟨i, j, hij, hi, hj⟩ := hcomp
  intro hbot
  have hrel : collapseComplement U ρ i j := Or.inr ⟨hi, hj⟩
  rw [hbot] at hrel
  exact hij hrel

lemma le_collapseComplement_iff {K : ℕ} (U : Finset (Fin K))
    (π : Setoid (Fin K)) (ρ : Setoid {a : Fin K // a ∈ U}) :
    π ≤ collapseComplement U ρ ↔ isBlockUnion π U ∧ restrictU U π ≤ ρ := by
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · intro i j hij
      rcases hle hij with ⟨hi, hj, _⟩ | ⟨hi, hj⟩
      · exact ⟨fun _ => hj, fun _ => hi⟩
      · exact ⟨fun h => False.elim (hi h), fun h => False.elim (hj h)⟩
    · intro x y hxy
      rcases hle hxy with ⟨_, _, h⟩ | ⟨hx, _⟩
      · exact h
      · exact False.elim (hx x.2)
  · rintro ⟨hbu, hres⟩ a b hab
    by_cases ha : a ∈ U
    · have hb : b ∈ U := (hbu a b hab).mp ha
      exact Or.inl ⟨ha, hb, hres hab⟩
    · have hb : b ∉ U := fun hb => ha ((hbu a b hab).mpr hb)
      exact Or.inr ⟨ha, hb⟩

/-! ### 2. Universal `U`-restricted Möbius vanishing (arbitrary `π`-dependent weights) -/

/-- The restriction fiber `{π ∈ Π_K : isBlockUnion π U ∧ restrictU U π = ρ}`. -/
def restrictionFiber {K : ℕ} (U : Finset (Fin K)) (ρ : Setoid {a : Fin K // a ∈ U}) :
    Finset (Setoid (Fin K)) :=
  Finset.univ.filter fun π => isBlockUnion π U ∧ restrictU U π = ρ

/-- Möbius sum over the restriction fiber above `ρ`. -/
def fiberMobiusSum {K : ℕ} (U : Finset (Fin K)) (ρ : Setoid {a : Fin K // a ∈ U}) : ℤ :=
  ∑ π ∈ restrictionFiber U ρ, mobiusBot π

/-- The lower set `lowerSet (collapseComplement U ρ)` decomposes into the disjoint union
of restriction fibers over all `ρ' ≤ ρ`. -/
lemma sum_lowerSet_collapseComplement {K : ℕ} (U : Finset (Fin K))
    (ρ : Setoid {a : Fin K // a ∈ U}) :
    ∑ π ∈ lowerSet (collapseComplement U ρ), mobiusBot π =
      ∑ ρ' ∈ Finset.univ.filter (fun ρ' : Setoid {a : Fin K // a ∈ U} => ρ' ≤ ρ),
        fiberMobiusSum U ρ' := by
  unfold fiberMobiusSum restrictionFiber
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext π
    simp only [lowerSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, le_collapseComplement_iff]
    constructor
    · rintro ⟨hbu, hle⟩
      exact ⟨restrictU U π, hle, hbu, rfl⟩
    · rintro ⟨ρ', hle, hbu, rfl⟩
      exact ⟨hbu, hle⟩
  · intro ρ₁ _ ρ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- **Fiber Möbius Vanishing Theorem**:
If `U ⊆ Fin K` leaves at least two elements outside (`|Uᶜ| ≥ 2`), then for every
partition `ρ` of `U`, the Möbius sum over the entire fiber `{π : isBlockUnion π U ∧ π|_U = ρ}`
equals `0`. -/
theorem fiber_mobius_sum_eq_zero {K : ℕ} {U : Finset (Fin K)}
    (hcomp : ∃ i j : Fin K, i ≠ j ∧ i ∉ U ∧ j ∉ U)
    (ρ : Setoid {a : Fin K // a ∈ U}) :
    fiberMobiusSum U ρ = 0 := by
  -- Strong induction on the number of strict refinements of `ρ`
  have haux : ∀ n : ℕ, ∀ ρ : Setoid {a : Fin K // a ∈ U},
      (Finset.univ.filter (fun ρ' : Setoid {a : Fin K // a ∈ U} => ρ' < ρ)).card = n →
      fiberMobiusSum U ρ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ρ hcard
      have htot : ∑ π ∈ lowerSet (collapseComplement U ρ), mobiusBot π = 0 :=
        sum_mobiusBot_eq_zero_of_ne_bot (collapseComplement_ne_bot hcomp ρ)
      rw [sum_lowerSet_collapseComplement] at htot
      have hsplit :
          (Finset.univ.filter (fun ρ' : Setoid {a : Fin K // a ∈ U} => ρ' ≤ ρ))
          = insert ρ (Finset.univ.filter (fun ρ' : Setoid {a : Fin K // a ∈ U} => ρ' < ρ)) := by
        ext ρ'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      have hnotmem :
          ρ ∉ Finset.univ.filter (fun ρ' : Setoid {a : Fin K // a ∈ U} => ρ' < ρ) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem] at htot
      have hstrict :
          ∑ ρ' ∈ Finset.univ.filter (fun ρ' : Setoid {a : Fin K // a ∈ U} => ρ' < ρ),
            fiberMobiusSum U ρ' = 0 := by
        refine Finset.sum_eq_zero fun ρ' hρ' => ?_
        have hlt : ρ' < ρ := (Finset.mem_filter.mp hρ').2
        have hsub :
            Finset.univ.filter (fun τ : Setoid {a : Fin K // a ∈ U} => τ < ρ') ⊂
            Finset.univ.filter (fun τ : Setoid {a : Fin K // a ∈ U} => τ < ρ) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun τ hτ => ?_, fun heq => ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hτ).2 hlt⟩
          · have hmem : ρ' ∈ Finset.univ.filter (fun τ => τ < ρ) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            rw [← heq] at hmem
            exact lt_irrefl ρ' (Finset.mem_filter.mp hmem).2
        have hlt_card :
            (Finset.univ.filter (fun τ : Setoid {a : Fin K // a ∈ U} => τ < ρ')).card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        exact ih _ hlt_card ρ' rfl
      rw [hstrict, add_zero] at htot
      exact htot
  exact haux _ ρ rfl

/-- **Universal `π`-Dependent Vanishing Theorem on `Π_K`**:
Let `U ⊆ Fin K` satisfy `|Uᶜ| ≥ 2` and let `F : Π_K → R` be **any** function (possibly
`π`-dependent, e.g. carrying `(-1)^{|blocks_π(S)|}`, `|blocks_π(S)|`, or Selberg weights)
that vanishes outside `isBlockUnion π U` and depends only on `π|_U`
(`F π = g (restrictU U π)` whenever `isBlockUnion π U`). Then
`∑_{π ∈ Π_K} μ_{Π_K}(⊥, π) · F π = 0`. -/
theorem pi_dependent_vanishes_of_complement_ge_two {K : ℕ} {R : Type*} [CommRing R]
    {U : Finset (Fin K)} (hcomp : ∃ i j : Fin K, i ≠ j ∧ i ∉ U ∧ j ∉ U)
    (F : Setoid (Fin K) → R) (g : Setoid {a : Fin K // a ∈ U} → R)
    (hF_supp : ∀ π, ¬ isBlockUnion π U → F π = 0)
    (hF_dep : ∀ π, isBlockUnion π U → F π = g (restrictU U π)) :
    ∑ π : Setoid (Fin K), (mobiusBot π : R) * F π = 0 := by
  have hpart :
      (Finset.univ.filter (fun π : Setoid (Fin K) => isBlockUnion π U))
      = Finset.univ.biUnion (fun ρ : Setoid {a : Fin K // a ∈ U} => restrictionFiber U ρ) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, restrictionFiber]
    exact ⟨fun hbu => ⟨restrictU U π, hbu, rfl⟩, fun ⟨_, hbu, _⟩ => hbu⟩
  have hfilt :
      (∑ π : Setoid (Fin K), (mobiusBot π : R) * F π)
      = ∑ π ∈ Finset.univ.filter (fun π : Setoid (Fin K) => isBlockUnion π U),
          (mobiusBot π : R) * F π := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hbu : isBlockUnion π U
    · simp [hbu]
    · simp [hbu, hF_supp π hbu]
  rw [hfilt, hpart, Finset.sum_biUnion]
  · refine Finset.sum_eq_zero fun ρ _ => ?_
    have hconst :
        (∑ π ∈ restrictionFiber U ρ, (mobiusBot π : R) * F π)
        = (∑ π ∈ restrictionFiber U ρ, (mobiusBot π : R)) * g ρ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hmem := (Finset.mem_filter.mp hπ).2
      rw [hF_dep π hmem.1, hmem.2]
    rw [hconst]
    have hcast :
        (∑ π ∈ restrictionFiber U ρ, (mobiusBot π : R))
        = ((fiberMobiusSum U ρ : ℤ) : R) := by
      unfold fiberMobiusSum
      rw [Int.cast_sum]
    rw [hcast, fiber_mobius_sum_eq_zero hcomp ρ, Int.cast_zero, zero_mul]
  · intro ρ₁ _ ρ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [restrictionFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-! ### 3. Threshold arithmetic and Selberg `Λ²` vanishing below `1 - x_max` -/

/-- If log-sizes `x : Fin K → ℚ` sum to `1` with `∀ i, x i ≤ x_max`, and a subset `U`
has `∑_{i ∈ U} x i < 1 - x_max`, then `Uᶜ` contains at least two distinct elements. -/
theorem complement_ge_two_of_sum_lt_one_sub_max {K : ℕ}
    (x : Fin K → ℚ) (x_max : ℚ) (U : Finset (Fin K))
    (hsum : ∑ i : Fin K, x i = 1)
    (hmax : ∀ i : Fin K, x i ≤ x_max)
    (hU : ∑ i ∈ U, x i < 1 - x_max) :
    ∃ i j : Fin K, i ≠ j ∧ i ∉ U ∧ j ∉ U := by
  have hcomp_sum : ∑ i ∈ Uᶜ, x i = 1 - ∑ i ∈ U, x i := by
    have hadd : ∑ i ∈ U, x i + ∑ i ∈ Uᶜ, x i = ∑ i : Fin K, x i :=
      Finset.sum_add_sum_compl U x
    linarith
  have hgt : x_max < ∑ i ∈ Uᶜ, x i := by linarith
  have hcard_ge2 : 2 ≤ Uᶜ.card := by
    by_contra hlt
    have hle1 : Uᶜ.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hempty : Uᶜ = ∅ := Finset.card_eq_zero.mp h0
      rw [hempty, Finset.sum_empty] at hgt
      -- If Uᶜ = ∅, then U = univ so ∑_{i ∈ U} x i = 1, contradicting hU + hgt
      have hUuniv : U = Finset.univ := by
        ext a
        simp only [Finset.mem_univ, iff_true]
        by_contra ha
        have : a ∈ Uᶜ := Finset.mem_compl.mpr ha
        rw [hempty] at this
        exact Finset.notMem_empty a this
      rw [hUuniv, hsum] at hU
      have hxmax_lt : x_max < 0 := by linarith
      -- Since ∑ x i = 1 and all x i ≤ x_max < 0, impossible
      have hsum_le : ∑ i : Fin K, x i ≤ ∑ _i : Fin K, (0 : ℚ) := by
        refine Finset.sum_le_sum fun i _ => le_trans (hmax i) (le_of_lt hxmax_lt)
      simp only [Finset.sum_const_zero] at hsum_le
      linarith
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      rw [ha, Finset.sum_singleton] at hgt
      have hle := hmax a
      linarith
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < Uᶜ.card)
  exact ⟨i, j, hij, Finset.mem_compl.mp hi, Finset.mem_compl.mp hj⟩

/-- **Selberg `Λ²` (and general `π`-dependent quadratic) vanishing under LCM truncation**:
Let `x : Fin K → ℚ` satisfy `∑ x i = 1` and `∀ i, x i ≤ x_max`, and let `ϑ < 1 - x_max`.
For any `π`-dependent bilinear divisor kernel `W S₁ S₂ π` (such as genuine Selberg
`(-1)^{|blocks_π(S₁)| + |blocks_π(S₂)|} g(S₁) g(S₂)`) supported on
`isBlockUnion π (S₁ ∪ S₂)` and `∑_{i ∈ S₁ ∪ S₂} x i ≤ ϑ`, depending only on `π|_{S₁ ∪ S₂}`,
its pairing with `μ_{Π_K}(⊥, ·)` vanishes identically. -/
theorem selberg_lcm_vanishes_below_threshold {K : ℕ} {R : Type*} [CommRing R]
    (x : Fin K → ℚ) (x_max ϑ : ℚ)
    (hsum : ∑ i : Fin K, x i = 1)
    (hmax : ∀ i : Fin K, x i ≤ x_max)
    (hϑ : ϑ < 1 - x_max)
    (W : Finset (Fin K) → Finset (Fin K) → Setoid (Fin K) → R)
    (G : ∀ S₁ S₂ : Finset (Fin K), Setoid {a : Fin K // a ∈ S₁ ∪ S₂} → R)
    (hW_lcm : ∀ S₁ S₂ π, ϑ < ∑ i ∈ S₁ ∪ S₂, x i → W S₁ S₂ π = 0)
    (hW_supp : ∀ S₁ S₂ π, ¬ isBlockUnion π (S₁ ∪ S₂) → W S₁ S₂ π = 0)
    (hW_dep : ∀ S₁ S₂ π, isBlockUnion π (S₁ ∪ S₂) →
      W S₁ S₂ π = G S₁ S₂ (restrictU (S₁ ∪ S₂) π)) :
    ∑ π : Setoid (Fin K),
      (mobiusBot π : R) *
        (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K), W S₁ S₂ π) = 0 := by
  have hswap :
      (∑ π : Setoid (Fin K),
        (mobiusBot π : R) *
          (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K), W S₁ S₂ π))
      = ∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
          ∑ π : Setoid (Fin K), (mobiusBot π : R) * W S₁ S₂ π := by
    calc
      (∑ π : Setoid (Fin K),
          (mobiusBot π : R) *
            (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K), W S₁ S₂ π))
          = ∑ π : Setoid (Fin K), ∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
              (mobiusBot π : R) * W S₁ S₂ π := by
            simp_rw [Finset.mul_sum]
      _ = ∑ S₁ : Finset (Fin K), ∑ π : Setoid (Fin K), ∑ S₂ : Finset (Fin K),
              (mobiusBot π : R) * W S₁ S₂ π := Finset.sum_comm
      _ = ∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K), ∑ π : Setoid (Fin K),
              (mobiusBot π : R) * W S₁ S₂ π := by
            refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun S₂ _ => ?_
  by_cases hle : ∑ i ∈ S₁ ∪ S₂, x i ≤ ϑ
  · have hlt : ∑ i ∈ S₁ ∪ S₂, x i < 1 - x_max := lt_of_le_of_lt hle hϑ
    have hcomp := complement_ge_two_of_sum_lt_one_sub_max x x_max (S₁ ∪ S₂) hsum hmax hlt
    exact pi_dependent_vanishes_of_complement_ge_two hcomp (W S₁ S₂) (G S₁ S₂)
      (hW_supp S₁ S₂) (hW_dep S₁ S₂)
  · push Not at hle
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [hW_lcm S₁ S₂ π hle, mul_zero]

/-- **Selberg `Λ²` vanishing under individual truncation `d₁, d₂ ≤ X^θ`**:
If `0 ≤ x i ≤ x_max`, `∑ x i = 1`, and `2 * θ < 1 - x_max` (in particular Bombieri–Vinogradov
`θ = 1/4` whenever `x_max < 1/2`), then every `π`-dependent quadratic divisor form
supported on `∑_{S₁} x i ≤ θ` and `∑_{S₂} x i ≤ θ` vanishes identically on `μ_{Π_K}`. -/
theorem selberg_individual_vanishes_below_half_threshold {K : ℕ} {R : Type*} [CommRing R]
    (x : Fin K → ℚ) (x_max θ : ℚ)
    (hnonneg : ∀ i : Fin K, 0 ≤ x i)
    (hsum : ∑ i : Fin K, x i = 1)
    (hmax : ∀ i : Fin K, x i ≤ x_max)
    (hθ : 2 * θ < 1 - x_max)
    (W : Finset (Fin K) → Finset (Fin K) → Setoid (Fin K) → R)
    (G : ∀ S₁ S₂ : Finset (Fin K), Setoid {a : Fin K // a ∈ S₁ ∪ S₂} → R)
    (hW_ind : ∀ S₁ S₂ π, (θ < ∑ i ∈ S₁, x i ∨ θ < ∑ i ∈ S₂, x i) → W S₁ S₂ π = 0)
    (hW_supp : ∀ S₁ S₂ π, ¬ isBlockUnion π (S₁ ∪ S₂) → W S₁ S₂ π = 0)
    (hW_dep : ∀ S₁ S₂ π, isBlockUnion π (S₁ ∪ S₂) →
      W S₁ S₂ π = G S₁ S₂ (restrictU (S₁ ∪ S₂) π)) :
    ∑ π : Setoid (Fin K),
      (mobiusBot π : R) *
        (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K), W S₁ S₂ π) = 0 := by
  refine selberg_lcm_vanishes_below_threshold x x_max (2 * θ) hsum hmax hθ W G ?_ hW_supp hW_dep
  intro S₁ S₂ π hgt
  have hunion : ∑ i ∈ S₁ ∪ S₂, x i ≤ ∑ i ∈ S₁, x i + ∑ i ∈ S₂, x i := by
    have hEq : ∑ i ∈ S₁ ∪ S₂, x i + ∑ i ∈ S₁ ∩ S₂, x i = ∑ i ∈ S₁, x i + ∑ i ∈ S₂, x i :=
      Finset.sum_union_inter
    have hnn : 0 ≤ ∑ i ∈ S₁ ∩ S₂, x i := Finset.sum_nonneg fun i _ => hnonneg i
    linarith
  have hor : θ < ∑ i ∈ S₁, x i ∨ θ < ∑ i ∈ S₂, x i := by
    by_contra hnot
    push Not at hnot
    linarith
  exact hW_ind S₁ S₂ π hor

/-! ### 4. Sharp converse: exact prime indicator and no prime erasure at `ϑ ≥ 1 - x_max` (all `K`) -/

/-- Set of blocks of `π` (as elements of `Quotient π`) that meet `S`. -/
def blocksIn {K : ℕ} (π : Setoid (Fin K)) (S : Finset (Fin K)) : Finset (Quotient π) :=
  Finset.univ.filter fun q => ∃ a ∈ S, Quotient.mk π a = q

/-- Arithmetic Möbius sign `(-1)^{|blocks_π(S)|}` on a divisor `S` (zero if `S` is not a
union of blocks of `π`). This is the `(S, ∅)` row of the genuine Selberg `Λ²` matrix. -/
def mobiusDivisorRow {K : ℕ} (S : Finset (Fin K)) (π : Setoid (Fin K)) : ℤ :=
  if isBlockUnion π S then (-1 : ℤ) ^ (blocksIn π S).card else 0

/-- Alternating sum over the powerset of any finite set `A`: `1` if `A = ∅`, `0` otherwise. -/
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

/-- Union of all elements belonging to blocks in `C : Finset (Quotient π)`. -/
def unionOfBlocks {K : ℕ} (π : Setoid (Fin K)) (C : Finset (Quotient π)) : Finset (Fin K) :=
  Finset.univ.filter fun a => Quotient.mk π a ∈ C

lemma isBlockUnion_unionOfBlocks {K : ℕ} (π : Setoid (Fin K)) (C : Finset (Quotient π)) :
    isBlockUnion π (unionOfBlocks π C) := by
  intro i j hij
  simp only [unionOfBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  have hq : Quotient.mk π i = Quotient.mk π j := Quotient.sound hij
  rw [hq]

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
    have hab : π b a := Quotient.exact hq
    exact (hbu b a hab).mp hb
  · intro ha
    exact ⟨a, ha, rfl⟩

/-- **Exact prime-indicator identity on `Π_K` (all `K ≥ 1`)**:
Fixing any `i₀ : Fin K`, summing the Selberg `(S, ∅)` rows over all subsets `S ⊆ [K] \ {i₀}`
recovers the exact indicator of primes `π = ⊤`:
`∑_{S ⊆ [K] \ {i₀}} mobiusDivisorRow S π = if π = ⊤ then 1 else 0`. -/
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
    refine Finset.sum_congr rfl fun S _ => ?_
    rfl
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
      have hrel : π a i₀ := Quotient.exact heq
      have hi₀ : i₀ ∈ S := (hbu a i₀ hrel).mp ha
      have hsub := Finset.mem_powerset.mp hSpow hi₀
      exact (Finset.mem_erase.mp hsub).1 rfl
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← unionOfBlocks_blocksIn π h1, ← unionOfBlocks_blocksIn π h2, heq]
    · intro C hC
      refine ⟨unionOfBlocks π C, ?_, blocksIn_unionOfBlocks π C⟩
      refine Finset.mem_filter.mpr ⟨?_, isBlockUnion_unionOfBlocks π C⟩
      rw [Finset.mem_powerset]
      intro a ha
      simp only [unionOfBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      subst heq
      have hmem := Finset.mem_powerset.mp hC ha
      exact (Finset.mem_erase.mp hmem).1 rfl
    · intro S _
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
      simp only [Q', Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      apply Quotient.sound
      rw [htop]
      trivial
  by_cases htop : π = ⊤
  · simp [htop, hiff.mpr htop]
  · have hne : Q' ≠ ∅ := fun h => htop (hiff.mp h)
    simp [htop, hne]

/-- **No prime erasure at or above `ϑ = 1 - x_max` (all `K ≥ 1`, any commutative ring `R`)**:
If `x : Fin K → ℚ` has `x i ≥ 0`, `∑ x i = 1`, `x i₀ = x_max`, and `ϑ ≥ 1 - x_max`,
then **any** signed weight `w : Π_K → R` that vanishes against the Selberg `(S, ∅)` rows
for all `S` with `∑_{i ∈ S} x i ≤ ϑ` MUST satisfy `w ⊤ = 0` (cannot erase primes). -/
theorem no_prime_erasure_at_or_above_threshold {K : ℕ} {R : Type*} [CommRing R]
    (x : Fin K → ℚ) (i₀ : Fin K) (x_max ϑ : ℚ)
    (hnonneg : ∀ i : Fin K, 0 ≤ x i)
    (hsum : ∑ i : Fin K, x i = 1)
    (hi₀ : x i₀ = x_max)
    (hϑ : 1 - x_max ≤ ϑ)
    (w : Setoid (Fin K) → R)
    (hker : ∀ S : Finset (Fin K), ∑ i ∈ S, x i ≤ ϑ →
      ∑ π : Setoid (Fin K), w π * (mobiusDivisorRow S π : R) = 0) :
    w ⊤ = 0 := by
  have htop_sum :
      w ⊤ = ∑ π : Setoid (Fin K), w π * (if π = ⊤ then (1 : R) else 0) := by
    simp
  rw [htop_sum]
  have hind :
      ∀ π : Setoid (Fin K),
        (if π = ⊤ then (1 : R) else 0)
        = ∑ S ∈ (Finset.univ.erase i₀).powerset, (mobiusDivisorRow S π : R) := by
    intro π
    have hZ := sum_mobiusDivisorRow_avoiding_eq_prime_indicator i₀ π
    have hcast :
        (∑ S ∈ (Finset.univ.erase i₀).powerset, (mobiusDivisorRow S π : R))
        = ((∑ S ∈ (Finset.univ.erase i₀).powerset, mobiusDivisorRow S π : ℤ) : R) := by
      rw [Int.cast_sum]
    rw [hcast, hZ]
    by_cases h : π = ⊤ <;> simp [h]
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS_le : ∑ i ∈ S, x i ≤ ϑ := by
    have hsub : S ⊆ Finset.univ.erase i₀ := Finset.mem_powerset.mp hS
    have h1 : ∑ i ∈ S, x i ≤ ∑ i ∈ Finset.univ.erase i₀, x i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnonneg i
    have h2 : ∑ i ∈ Finset.univ.erase i₀, x i + x i₀ = ∑ i : Fin K, x i :=
      Finset.sum_erase_add Finset.univ x (Finset.mem_univ i₀)
    linarith
  exact hker S hS_le

/-! ### 5. Semiprime isolation (`|π| = 2`) by untruncated Selberg `Λ²` (all `K ≥ 2`) -/

/-- Genuine Selberg `Λ²` matrix row for a pair of divisors `(S₁, S₂)`:
`(-1)^{|blocks_π(S₁)| + |blocks_π(S₂)|}` when both `S₁` and `S₂` are block-unions of `π`,
and `0` otherwise. -/
def selbergPairRow {K : ℕ} (S₁ S₂ : Finset (Fin K)) (π : Setoid (Fin K)) : ℤ :=
  mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π

/-- The 2-block partition `{B₁, B₁ᶜ}` associated with a subset `B₁ : Finset (Fin K)`. -/
def twoBlockPartition {K : ℕ} (B₁ : Finset (Fin K)) : Setoid (Fin K) where
  r a b := a ∈ B₁ ↔ b ∈ B₁
  iseqv := ⟨fun _ => Iff.rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

lemma isBlockUnion_compl {K : ℕ} (π : Setoid (Fin K)) (B : Finset (Fin K)) :
    isBlockUnion π Bᶜ ↔ isBlockUnion π B := by
  constructor
  · intro h i j hij
    have hc := h i j hij
    simp only [Finset.mem_compl] at hc
    tauto
  · intro h i j hij
    simp only [Finset.mem_compl]
    exact not_congr (h i j hij)

lemma isBlockUnion_sdiff {K : ℕ} (π : Setoid (Fin K)) {A B : Finset (Fin K)}
    (hA : isBlockUnion π A) (hB : isBlockUnion π B) :
    isBlockUnion π (A \ B) := by
  intro i j hij
  simp only [Finset.mem_sdiff]
  exact and_congr (hA i j hij) (not_congr (hB i j hij))

lemma isBlockUnion_union {K : ℕ} (π : Setoid (Fin K)) {A B : Finset (Fin K)}
    (hA : isBlockUnion π A) (hB : isBlockUnion π B) :
    isBlockUnion π (A ∪ B) := by
  intro i j hij
  simp only [Finset.mem_union]
  exact or_congr (hA i j hij) (hB i j hij)

lemma isBlockUnion_inter {K : ℕ} (π : Setoid (Fin K)) {A B : Finset (Fin K)}
    (hA : isBlockUnion π A) (hB : isBlockUnion π B) :
    isBlockUnion π (A ∩ B) := by
  intro i j hij
  simp only [Finset.mem_inter]
  exact and_congr (hA i j hij) (hB i j hij)

lemma blocksIn_disjoint_of_blockUnion {K : ℕ} (π : Setoid (Fin K)) {A B : Finset (Fin K)}
    (hA : isBlockUnion π A) (hdisj : Disjoint A B) :
    Disjoint (blocksIn π A) (blocksIn π B) := by
  rw [Finset.disjoint_left]
  intro q hqA hqB
  simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and] at hqA hqB
  rcases hqA with ⟨a, ha, rfl⟩
  rcases hqB with ⟨b, hb, hq⟩
  have hrel : π a b := Quotient.exact hq.symm
  have hbA : b ∈ A := (hA a b hrel).mp ha
  exact Finset.disjoint_left.mp hdisj hbA hb

lemma blocksIn_union {K : ℕ} (π : Setoid (Fin K)) (A B : Finset (Fin K)) :
    blocksIn π (A ∪ B) = blocksIn π A ∪ blocksIn π B := by
  ext q
  simp only [blocksIn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha | hb, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

/-- Factorization of the Selberg pair row `(T₁ ∪ (B₁ᶜ \ T₂), B₁ᶜ)` on any `π`. -/
lemma selbergPairRow_semiprime_factor {K : ℕ} (π : Setoid (Fin K))
    (B₁ T₁ T₂ : Finset (Fin K)) (hT₁ : T₁ ⊆ B₁) (hT₂ : T₂ ⊆ B₁ᶜ) :
    selbergPairRow (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ π =
      (if isBlockUnion π B₁ then 1 else 0) *
        mobiusDivisorRow T₁ π * mobiusDivisorRow T₂ π := by
  unfold selbergPairRow mobiusDivisorRow
  by_cases hB₁ : isBlockUnion π B₁
  · have hB₂ : isBlockUnion π B₁ᶜ := (isBlockUnion_compl π B₁).mpr hB₁
    have hiff :
        isBlockUnion π (T₁ ∪ (B₁ᶜ \ T₂)) ↔ isBlockUnion π T₁ ∧ isBlockUnion π T₂ := by
      constructor
      · intro hU
        have hT₁_eq : (T₁ ∪ (B₁ᶜ \ T₂)) ∩ B₁ = T₁ := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
          constructor
          · rintro ⟨h1 | ⟨hna, _⟩, ha⟩
            · exact h1
            · exact False.elim (hna ha)
          · intro ha
            exact ⟨Or.inl ha, hT₁ ha⟩
        have hS₂_eq : (T₁ ∪ (B₁ᶜ \ T₂)) ∩ B₁ᶜ = B₁ᶜ \ T₂ := by
          ext a
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
          constructor
          · rintro ⟨h1 | h2, hna⟩
            · exact False.elim (hna (hT₁ h1))
            · exact h2
          · rintro ⟨hna, hnt⟩
            exact ⟨Or.inr ⟨hna, hnt⟩, hna⟩
        have hT₁_bu : isBlockUnion π T₁ := by
          rw [← hT₁_eq]
          exact isBlockUnion_inter π hU hB₁
        have hS₂_bu : isBlockUnion π (B₁ᶜ \ T₂) := by
          rw [← hS₂_eq]
          exact isBlockUnion_inter π hU hB₂
        have hT₂_eq : B₁ᶜ \ (B₁ᶜ \ T₂) = T₂ := by
          ext a
          simp only [Finset.mem_sdiff, Finset.mem_compl]
          constructor
          · rintro ⟨hna, hnot⟩
            by_contra hnt
            exact hnot ⟨hna, hnt⟩
          · intro ha
            have hna : a ∉ B₁ := Finset.mem_compl.mp (hT₂ ha)
            exact ⟨hna, fun h => h.2 ha⟩
        have hT₂_bu : isBlockUnion π T₂ := by
          rw [← hT₂_eq]
          exact isBlockUnion_sdiff π hB₂ hS₂_bu
        exact ⟨hT₁_bu, hT₂_bu⟩
      · rintro ⟨h1, h2⟩
        exact isBlockUnion_union π h1 (isBlockUnion_sdiff π hB₂ h2)
    by_cases h12 : isBlockUnion π T₁ ∧ isBlockUnion π T₂
    · have hU : isBlockUnion π (T₁ ∪ (B₁ᶜ \ T₂)) := hiff.mpr h12
      simp only [hB₁, hB₂, hU, h12.1, h12.2, ↓reduceIte, one_mul]
      have hdisj1 : Disjoint T₁ (B₁ᶜ \ T₂) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp ha2).1) (hT₁ ha1)
      have hcard1 :
          (blocksIn π (T₁ ∪ (B₁ᶜ \ T₂))).card
          = (blocksIn π T₁).card + (blocksIn π (B₁ᶜ \ T₂)).card := by
        rw [blocksIn_union, Finset.card_union_of_disjoint
          (blocksIn_disjoint_of_blockUnion π h12.1 hdisj1)]
      have hB₂_eq : B₁ᶜ = T₂ ∪ (B₁ᶜ \ T₂) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
        by_cases ha : a ∈ T₂
        · exact ⟨fun _ => Or.inl ha, fun _ => Finset.mem_compl.mp (hT₂ ha)⟩
        · exact ⟨fun h => Or.inr ⟨h, ha⟩, fun h => by rcases h with h1 | h2; exact False.elim (ha h1); exact h2.1⟩
      have hdisj2 : Disjoint T₂ (B₁ᶜ \ T₂) := Finset.disjoint_sdiff
      have hcard2 :
          (blocksIn π B₁ᶜ).card
          = (blocksIn π T₂).card + (blocksIn π (B₁ᶜ \ T₂)).card := by
        conv_lhs => rw [hB₂_eq]
        rw [blocksIn_union, Finset.card_union_of_disjoint
          (blocksIn_disjoint_of_blockUnion π h12.2 hdisj2)]
      rw [hcard1, hcard2, pow_add, pow_add]
      have hsq : ((-1 : ℤ) ^ (blocksIn π (B₁ᶜ \ T₂)).card) *
          ((-1 : ℤ) ^ (blocksIn π (B₁ᶜ \ T₂)).card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      calc
        (-1 : ℤ) ^ (blocksIn π T₁).card * (-1 : ℤ) ^ (blocksIn π (B₁ᶜ \ T₂)).card *
            ((-1 : ℤ) ^ (blocksIn π T₂).card * (-1 : ℤ) ^ (blocksIn π (B₁ᶜ \ T₂)).card)
            = (-1 : ℤ) ^ (blocksIn π T₁).card * (-1 : ℤ) ^ (blocksIn π T₂).card *
              (((-1 : ℤ) ^ (blocksIn π (B₁ᶜ \ T₂)).card) *
                ((-1 : ℤ) ^ (blocksIn π (B₁ᶜ \ T₂)).card)) := by
              rw [mul_mul_mul_comm]
        _ = (-1 : ℤ) ^ (blocksIn π T₁).card * (-1 : ℤ) ^ (blocksIn π T₂).card := by
              rw [hsq, mul_one]
    · have hnU : ¬ isBlockUnion π (T₁ ∪ (B₁ᶜ \ T₂)) := fun h => h12 (hiff.mp h)
      by_cases h1 : isBlockUnion π T₁
      · have h2 : ¬ isBlockUnion π T₂ := fun h2 => h12 ⟨h1, h2⟩
        simp [hB₁, hB₂, hnU, h1, h2]
      · simp [hB₁, hB₂, hnU, h1]
  · have hnB₂ : ¬ isBlockUnion π B₁ᶜ := fun h => hB₁ ((isBlockUnion_compl π B₁).mp h)
    simp [hB₁, hnB₂]

/-- Restricted prime-indicator sum inside a block-union `B`:
summing `mobiusDivisorRow T π` over all `T ⊆ B \ {i₀}` equals `1` iff all elements of `B`
lie in the same `π`-block as `i₀`, and `0` otherwise. -/
lemma sum_mobiusDivisorRow_in_block {K : ℕ} (π : Setoid (Fin K))
    (B : Finset (Fin K)) (i₀ : Fin K) (hi₀ : i₀ ∈ B) (hB : isBlockUnion π B) :
    ∑ T ∈ (B.erase i₀).powerset, mobiusDivisorRow T π =
      if (blocksIn π B).erase (Quotient.mk π i₀) = ∅ then 1 else 0 := by
  let Q' : Finset (Quotient π) := (blocksIn π B).erase (Quotient.mk π i₀)
  have hfilter :
      (∑ T ∈ (B.erase i₀).powerset, mobiusDivisorRow T π)
      = ∑ T ∈ (B.erase i₀).powerset.filter (fun T => isBlockUnion π T),
          (-1 : ℤ) ^ (blocksIn π T).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => rfl
  rw [hfilter]
  have hbij :
      (∑ T ∈ (B.erase i₀).powerset.filter (fun T => isBlockUnion π T),
        (-1 : ℤ) ^ (blocksIn π T).card)
      = ∑ C ∈ Q'.powerset, (-1 : ℤ) ^ C.card := by
    refine Finset.sum_bij (fun T _ => blocksIn π T) ?_ ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTpow, hbu⟩
      rw [Finset.mem_powerset]
      intro q hq
      simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨a, ha, rfl⟩
      have haB : a ∈ B := (Finset.mem_erase.mp (Finset.mem_powerset.mp hTpow ha)).2
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro heq
        have hrel : π a i₀ := Quotient.exact heq
        have hi₀T : i₀ ∈ T := (hbu a i₀ hrel).mp ha
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hTpow hi₀T)).1 rfl
      · simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, haB, rfl⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [← unionOfBlocks_blocksIn π (Finset.mem_filter.mp hT₁).2,
          ← unionOfBlocks_blocksIn π (Finset.mem_filter.mp hT₂).2, heq]
    · intro C hC
      refine ⟨unionOfBlocks π C, ?_, blocksIn_unionOfBlocks π C⟩
      refine Finset.mem_filter.mpr ⟨?_, isBlockUnion_unionOfBlocks π C⟩
      rw [Finset.mem_powerset]
      intro a ha
      simp only [unionOfBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hmem := Finset.mem_erase.mp (Finset.mem_powerset.mp hC ha)
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro heq; subst heq; exact hmem.1 rfl
      · simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem.2 with ⟨b, hbB, hq⟩
        exact (hB b a (Quotient.exact hq)).mp hbB
    · intro _ _
      rfl
  rw [hbij, sum_powerset_neg_one_pow]

/-- **Exact semiprime-indicator identity on `Π_K` (all `K ≥ 2`)**:
For any proper bipartition `twoBlockPartition B₁` (`i₁ ∈ B₁`, `i₂ ∈ B₁ᶜ`), summing the
Selberg `Λ²` rows `(T₁ ∪ (B₁ᶜ \ T₂), B₁ᶜ)` over all `T₁ ⊆ B₁ \ {i₁}` and `T₂ ⊆ B₁ᶜ \ {i₂}`
recovers the exact indicator of `twoBlockPartition B₁`. -/
theorem sum_selbergPairRow_semiprime_eq_indicator {K : ℕ}
    (B₁ : Finset (Fin K)) (i₁ i₂ : Fin K) (hi₁ : i₁ ∈ B₁) (hi₂ : i₂ ∈ B₁ᶜ)
    (π : Setoid (Fin K)) :
    ∑ T₁ ∈ (B₁.erase i₁).powerset, ∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset,
      selbergPairRow (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ π =
        if π = twoBlockPartition B₁ then 1 else 0 := by
  have hfac :
      (∑ T₁ ∈ (B₁.erase i₁).powerset, ∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset,
        selbergPairRow (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ π)
      = (if isBlockUnion π B₁ then 1 else 0) *
          (∑ T₁ ∈ (B₁.erase i₁).powerset, mobiusDivisorRow T₁ π) *
          (∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset, mobiusDivisorRow T₂ π) := by
    calc
      (∑ T₁ ∈ (B₁.erase i₁).powerset, ∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset,
          selbergPairRow (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ π)
          = ∑ T₁ ∈ (B₁.erase i₁).powerset, ∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset,
              ((if isBlockUnion π B₁ then 1 else 0) * mobiusDivisorRow T₁ π) *
                mobiusDivisorRow T₂ π := by
            refine Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => ?_
            have hsub1 : T₁ ⊆ B₁ :=
              (Finset.mem_powerset.mp hT₁).trans (Finset.erase_subset i₁ B₁)
            have hsub2 : T₂ ⊆ B₁ᶜ :=
              (Finset.mem_powerset.mp hT₂).trans (Finset.erase_subset i₂ B₁ᶜ)
            exact selbergPairRow_semiprime_factor π B₁ T₁ T₂ hsub1 hsub2
      _ = ∑ T₁ ∈ (B₁.erase i₁).powerset,
            ((if isBlockUnion π B₁ then 1 else 0) * mobiusDivisorRow T₁ π) *
              (∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset, mobiusDivisorRow T₂ π) := by
            refine Finset.sum_congr rfl fun T₁ _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ T₁ ∈ (B₁.erase i₁).powerset,
            (if isBlockUnion π B₁ then 1 else 0) * mobiusDivisorRow T₁ π) *
              (∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset, mobiusDivisorRow T₂ π) :=
            (Finset.sum_mul _ _ _).symm
      _ = (if isBlockUnion π B₁ then 1 else 0) *
            (∑ T₁ ∈ (B₁.erase i₁).powerset, mobiusDivisorRow T₁ π) *
            (∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset, mobiusDivisorRow T₂ π) := by
            rw [← Finset.mul_sum]
  rw [hfac]
  by_cases hB₁ : isBlockUnion π B₁
  · have hB₂ : isBlockUnion π B₁ᶜ := (isBlockUnion_compl π B₁).mpr hB₁
    rw [if_pos hB₁, one_mul,
      sum_mobiusDivisorRow_in_block π B₁ i₁ hi₁ hB₁,
      sum_mobiusDivisorRow_in_block π B₁ᶜ i₂ hi₂ hB₂]
    have hiff :
        ((blocksIn π B₁).erase (Quotient.mk π i₁) = ∅ ∧
         (blocksIn π B₁ᶜ).erase (Quotient.mk π i₂) = ∅) ↔
        π = twoBlockPartition B₁ := by
      constructor
      · rintro ⟨hQ₁, hQ₂⟩
        apply Setoid.ext
        intro a b
        change π a b ↔ (a ∈ B₁ ↔ b ∈ B₁)
        constructor
        · exact hB₁ a b
        · intro hmem
          by_cases ha : a ∈ B₁
          · have hb : b ∈ B₁ := hmem.mp ha
            have hqa : Quotient.mk π a = Quotient.mk π i₁ := by
              by_contra hne
              have hm : Quotient.mk π a ∈ (blocksIn π B₁).erase (Quotient.mk π i₁) :=
                Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, rfl⟩⟩
              rw [hQ₁] at hm; exact Finset.notMem_empty _ hm
            have hqb : Quotient.mk π b = Quotient.mk π i₁ := by
              by_contra hne
              have hm : Quotient.mk π b ∈ (blocksIn π B₁).erase (Quotient.mk π i₁) :=
                Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb, rfl⟩⟩
              rw [hQ₁] at hm; exact Finset.notMem_empty _ hm
            exact Quotient.exact (hqa.trans hqb.symm)
          · have hb : b ∉ B₁ := fun hb => ha (hmem.mpr hb)
            have ha' : a ∈ B₁ᶜ := Finset.mem_compl.mpr ha
            have hb' : b ∈ B₁ᶜ := Finset.mem_compl.mpr hb
            have hqa : Quotient.mk π a = Quotient.mk π i₂ := by
              by_contra hne
              have hm : Quotient.mk π a ∈ (blocksIn π B₁ᶜ).erase (Quotient.mk π i₂) :=
                Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha', rfl⟩⟩
              rw [hQ₂] at hm; exact Finset.notMem_empty _ hm
            have hqb : Quotient.mk π b = Quotient.mk π i₂ := by
              by_contra hne
              have hm : Quotient.mk π b ∈ (blocksIn π B₁ᶜ).erase (Quotient.mk π i₂) :=
                Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hb', rfl⟩⟩
              rw [hQ₂] at hm; exact Finset.notMem_empty _ hm
            exact Quotient.exact (hqa.trans hqb.symm)
      · intro heq
        subst heq
        constructor <;> (
          ext q
          simp only [Finset.mem_erase, blocksIn, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and, not_not]
          rintro hne ⟨a, ha, rfl⟩
          exact hne (Quotient.sound (by
            change a ∈ B₁ ↔ _ ∈ B₁
            try simp [ha, hi₁]
            try simp [Finset.mem_compl.mp ha, Finset.mem_compl.mp hi₂])))
    by_cases htop : π = twoBlockPartition B₁
    · obtain ⟨h1, h2⟩ := hiff.mpr htop
      simp [htop, h1, h2]
    · have hnot : ¬ ((blocksIn π B₁).erase (Quotient.mk π i₁) = ∅ ∧
          (blocksIn π B₁ᶜ).erase (Quotient.mk π i₂) = ∅) :=
        fun h => htop (hiff.mp h)
      by_cases h1 : (blocksIn π B₁).erase (Quotient.mk π i₁) = ∅
      · have h2 : (blocksIn π B₁ᶜ).erase (Quotient.mk π i₂) ≠ ∅ := fun h2 => hnot ⟨h1, h2⟩
        simp [htop, h1, h2]
      · simp [htop, h1]
  · have hne : π ≠ twoBlockPartition B₁ := by
      intro heq
      subst heq
      exact hB₁ (fun i j hij => hij)
    simp [hB₁, hne]

/-- **No semiprime erasure by untruncated Selberg `Λ²` (all `K ≥ 2`, any commutative ring `R`)**:
If `w : Π_K → R` annihilates every Selberg `Λ²` pair row `selbergPairRow S₁ S₂`, then
`w (twoBlockPartition B₁) = 0` for every proper 2-block partition (`|π| = 2`).
Combined with `no_prime_erasure_at_or_above_threshold`, any kernel vector (such as those
forced by Burnside for `K ≥ 12`) is strictly supported on composites with `|π| ≥ 3`. -/
theorem no_semiprime_erasure_untruncated {K : ℕ} {R : Type*} [CommRing R]
    (B₁ : Finset (Fin K)) (i₁ i₂ : Fin K) (hi₁ : i₁ ∈ B₁) (hi₂ : i₂ ∈ B₁ᶜ)
    (w : Setoid (Fin K) → R)
    (hker : ∀ S₁ S₂ : Finset (Fin K),
      ∑ π : Setoid (Fin K), w π * (selbergPairRow S₁ S₂ π : R) = 0) :
    w (twoBlockPartition B₁) = 0 := by
  have hsum_eq :
      w (twoBlockPartition B₁) =
        ∑ π : Setoid (Fin K), w π * (if π = twoBlockPartition B₁ then (1 : R) else 0) := by
    simp
  rw [hsum_eq]
  have hind :
      ∀ π : Setoid (Fin K),
        (if π = twoBlockPartition B₁ then (1 : R) else 0) =
        ∑ T₁ ∈ (B₁.erase i₁).powerset, ∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset,
          (selbergPairRow (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ π : R) := by
    intro π
    have hZ := sum_selbergPairRow_semiprime_eq_indicator B₁ i₁ i₂ hi₁ hi₂ π
    have hcast :
        (∑ T₁ ∈ (B₁.erase i₁).powerset, ∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset,
          (selbergPairRow (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ π : R))
        = ((∑ T₁ ∈ (B₁.erase i₁).powerset, ∑ T₂ ∈ (B₁ᶜ.erase i₂).powerset,
          selbergPairRow (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ π : ℤ) : R) := by
      simp_rw [Int.cast_sum]
    rw [hcast, hZ]
    by_cases h : π = twoBlockPartition B₁ <;> simp [h]
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T₂ _ => ?_
  exact hker (T₁ ∪ (B₁ᶜ \ T₂)) B₁ᶜ

#print axioms collapseComplement_ne_bot
#print axioms le_collapseComplement_iff
#print axioms sum_lowerSet_collapseComplement
#print axioms fiber_mobius_sum_eq_zero
#print axioms pi_dependent_vanishes_of_complement_ge_two
#print axioms complement_ge_two_of_sum_lt_one_sub_max
#print axioms selberg_lcm_vanishes_below_threshold
#print axioms selberg_individual_vanishes_below_half_threshold
#print axioms sum_mobiusDivisorRow_avoiding_eq_prime_indicator
#print axioms no_prime_erasure_at_or_above_threshold
#print axioms selbergPairRow_semiprime_factor
#print axioms sum_selbergPairRow_semiprime_eq_indicator
#print axioms no_semiprime_erasure_untruncated

end

end TwinPrimes.ParityBarriers.MobiusSelbergThreshold
