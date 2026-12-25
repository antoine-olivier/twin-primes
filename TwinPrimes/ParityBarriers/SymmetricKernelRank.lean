import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exact Rank and Kernel Dimension Theorem on Integer Partitions (`S_K`)

Formalizes the exact kernel dimension formula for the integer-partition divisor-incidence
matrix `M_{K, S_max}` over `ℚ`:

$$\dim_{\mathbb{Q}} \ker(M_{K, S_{\max}}) = p_{\text{parts} \le K - 1 - S_{\max}}(K)
  \qquad (\forall K \ge 2,\; 0 \le S_{\max} \le K - 1).$$

Architecture of the proof (`0 sorry`, `0 native_decide`, standard axioms only):

1. **Exact incidence matrix (`SubPartition`, `multisetBinom`, `partIncidence`,
   `partIncidenceLin`)**:
   rows are indexed by sub-partitions `ν` of total sum `s ≤ S_max`
   (`Σ s : Fin (S_max + 1), Nat.Partition s.1`), columns by `lam : Nat.Partition K`, with
   entry `(M_{K, S_max})_{ν, lam} = ∏_{j ∈ ν.toFinset} C(m_j(lam), m_j(ν)) ∈ ℚ`.
2. **Upper bound `dim ker ≤ |smallPartPartitions K S_max|` (`multisetBinom_ne_zero_iff`,
   `multisetBinom_erase_self`, `card_lt_of_erase_le_of_ne`,
   `ker_eq_zero_of_eq_zero_on_small`, `symmetric_kernel_finrank_le`)**:
   split `Nat.Partition K` into `smallPartPartitions K S_max` (all parts `≤ K - 1 - S_max`)
   and `largePartPartitions K S_max` (some part `m ≥ K - S_max`). For `lam` with a part
   `m ≥ K - S_max`, removing one copy of `m` yields a valid row `ν = lam \ {m}` of sum
   `K - m ≤ S_max` with diagonal entry `M_{ν, lam} = m_m(lam) ≥ 1`, and every `μ ≠ lam`
   with `M_{ν, μ} ≠ 0` satisfies `lam.parts.card < μ.parts.card`. Downward induction on
   `lam.parts.card` shows the restriction `ker M → (smallPartPartitions K S_max → ℚ)` is
   injective, giving `finrank ℚ (ker M) ≤ (smallPartPartitions K S_max).card`.
3. **Lower bound `dim ker ≥ |smallPartPartitions K S_max|` (`permParts`, `permPartition`,
   `cycleVec`, `cycleVec_self`, `cycleVec_eq_zero_of_card_le_of_ne`, `cycleVec_mem_ker`,
   `cycleVec_linearIndependent`, `symmetric_kernel_finrank_ge`)**:
   for each `μ ∈ smallPartPartitions K S_max` with parts `a : Fin r → ℕ`, define
   `cycleVec μ = ∑_{σ ∈ S_r} sgn(σ) e_{permPartition σ a}`. Using the exact fiberwise
   counting identity `multisetBinom (univ.map f) nu = |{T | T.map f = nu}|` and the
   correspondence between subsets of cycles of `σ` and `σ`-invariant subsets `I ⊆ Fin r`,
   any `I` with `∑_{i ∈ I} a_i ≤ S_max` has complement `|Iᶜ| ≥ 2`, so left-multiplication
   by a transposition `swap x y` in `Iᶜ` cancels the inner sum and yields `M (cycleVec μ) = 0`.
   Strict length monotonicity (`card(permPartition σ a) < r` for `σ ≠ 1`, `= μ` for `σ = 1`)
   gives unitriangularity `cycleVec μ μ = 1` and linear independence over `ℚ`.
4. **Main theorem and corollaries (`symmetric_kernel_finrank_eq`,
   `symmetric_kernel_trivial_at_K_sub_one`, `symmetric_kernel_unique_at_K_sub_two`)**:
   - `Module.finrank ℚ (LinearMap.ker (partIncidenceLin K S_max)) = (smallPartPartitions K S_max).card`
   - `S_max = K - 1`: kernel is trivial (`finrank = 0`)
   - `S_max = K - 2`: kernel is 1-dimensional (`finrank = 1`), spanned by `cycleVec (allOnesPartition K)`
     (uniqueness of the `S_K` alternating gadget `x_λ` for every `K ≥ 2`).

Scope: 100% finite combinatorics, permutation group theory, and rational linear algebra;
zero analytic assumptions, `0 sorry`, `0 native_decide`, standard axioms only.

@domain ParityBarriers
@role obstruction
@status verified
@requires Mathlib.Combinatorics.Enumerative.Partition.Basic, Mathlib.GroupTheory.Perm.Cycle.Basic, Mathlib.GroupTheory.Perm.Sign, Mathlib.Data.Finset.Powerset, Mathlib.Data.Finset.Pi, Mathlib.Data.Fintype.BigOperators, Mathlib.Data.Fintype.Fin, Mathlib.Algebra.BigOperators.GroupWithZero.Finset, Mathlib.Algebra.BigOperators.Group.Multiset.Basic, Mathlib.Algebra.Field.Rat, Mathlib.Algebra.Order.Field.Rat, Mathlib.Data.Rat.Cast.CharZero, Mathlib.LinearAlgebra.Dimension.Constructions, Mathlib.LinearAlgebra.Dimension.Finite, Mathlib.LinearAlgebra.Dimension.Free, Mathlib.LinearAlgebra.FiniteDimensional.Defs, Mathlib.LinearAlgebra.LinearIndependent.Defs, Mathlib.Tactic.Ring, Mathlib.Tactic.NormNum
@provides SubPartition, multisetBinom, partIncidence, partIncidenceLin, smallPartPartitions, largePartPartitions, multisetBinom_ne_zero_iff, multisetBinom_erase_self, card_lt_of_erase_le_of_ne, ker_eq_zero_of_eq_zero_on_small, symmetric_kernel_finrank_le, permParts, permPartition, cycleVec, cycleVec_self, cycleVec_eq_zero_of_card_le_of_ne, cycleVec_mem_ker, cycleVec_linearIndependent, symmetric_kernel_finrank_ge, symmetric_kernel_finrank_eq_of_pos, symmetric_kernel_finrank_eq, symmetric_kernel_trivial_at_K_sub_one, allOnesPartition, symmetric_kernel_unique_at_K_sub_two, allOnes_cycleVec_mem_ker_and_ne_zero
@combines-with TwinPrimes.ParityBarriers.RankKPeelingBound, TwinPrimes.ParityBarriers.MobiusDegreeObstruction, TwinPrimes.ParityBarriers.MobiusSelbergThreshold, TwinPrimes.ParityBarriers.SelbergPiKObstruction
-/

namespace TwinPrimes.ParityBarriers.SymmetricKernelRank

open scoped BigOperators
open Classical

noncomputable section

/-! ### Section 1: Exact Partition Incidence Matrix `M_{K, S_max}` -/

/-- Row index type for `M_{K, S_max}`: all integer partitions `ν` of total sum `s ≤ S_max`.
Note that every `ν` with `s ≤ S_max ≤ K - 1` automatically satisfies `ν.2.parts.card ≤ K - 1`. -/
abbrev SubPartition (S_max : ℕ) := Σ s : Fin (S_max + 1), Nat.Partition s.1

/-- Multiset binomial coefficient `∏_{j ∈ nu.toFinset} C(lam.count j, nu.count j)`. -/
def multisetBinom (lam nu : Multiset ℕ) : ℕ :=
  ∏ j ∈ nu.toFinset, (lam.count j).choose (nu.count j)

/-- Exact rational entry `(M_{K, S_max})_{ν, lam}` of the symmetric partition incidence matrix. -/
def partIncidence (K S_max : ℕ) (ν : SubPartition S_max) (lam : Nat.Partition K) : ℚ :=
  (multisetBinom lam.parts ν.2.parts : ℚ)

/-- The `ℚ`-linear map `M_{K, S_max} : (Nat.Partition K → ℚ) →ₗ[ℚ] (SubPartition S_max → ℚ)`. -/
def partIncidenceLin (K S_max : ℕ) :
    (Nat.Partition K → ℚ) →ₗ[ℚ] (SubPartition S_max → ℚ) where
  toFun x ν := ∑ lam : Nat.Partition K, partIncidence K S_max ν lam * x lam
  map_add' x y := by
    ext ν
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext ν
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    ring

/-- The set `B_{K, S_max}` of partitions of `K` with all parts `≤ K - 1 - S_max`. -/
def smallPartPartitions (K S_max : ℕ) : Finset (Nat.Partition K) :=
  Finset.univ.filter fun lam => ∀ p ∈ lam.parts, p ≤ K - 1 - S_max

/-- The complementary set `A_{K, S_max}` of partitions of `K` having a part `≥ K - S_max`. -/
def largePartPartitions (K S_max : ℕ) : Finset (Nat.Partition K) :=
  Finset.univ.filter fun lam => ∃ p ∈ lam.parts, K - S_max ≤ p

/-! ### Section 2: Upper Bound `dim ker(M_{K, S_max}) ≤ |B_{K, S_max}|` (Triangularity in Length) -/

private lemma multiset_card_le_sum {s : Multiset ℕ} (hpos : ∀ p ∈ s, 0 < p) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
    have hs : s.card ≤ s.sum := ih (fun p hp => hpos p (Multiset.mem_cons_of_mem hp))
    omega

lemma partition_card_le {K : ℕ} (lam : Nat.Partition K) : lam.parts.card ≤ K := by
  have h := multiset_card_le_sum (fun _ h => lam.parts_pos h)
  rwa [lam.parts_sum] at h

/-- `multisetBinom lam nu ≠ 0` if and only if `nu ≤ lam` as multisets. -/
lemma multisetBinom_ne_zero_iff (lam nu : Multiset ℕ) :
    multisetBinom lam nu ≠ 0 ↔ nu ≤ lam := by
  unfold multisetBinom
  rw [Finset.prod_ne_zero_iff, Multiset.le_iff_count]
  constructor
  · intro h j
    by_cases hj : j ∈ nu
    · exact Nat.choose_ne_zero_iff.mp (h j (Multiset.mem_toFinset.mpr hj))
    · rw [Multiset.count_eq_zero_of_notMem hj]
      exact Nat.zero_le _
  · intro h j _
    exact Nat.choose_ne_zero (h j)

/-- Diagonal entry formula: removing one copy of `m ∈ lam` gives `multisetBinom lam (lam.erase m) = lam.count m`. -/
lemma multisetBinom_erase_self (lam : Multiset ℕ) {m : ℕ} (hm : m ∈ lam) :
    multisetBinom lam (lam.erase m) = lam.count m := by
  unfold multisetBinom
  have hpos : 1 ≤ lam.count m := Multiset.one_le_count_iff_mem.mpr hm
  by_cases hmem : m ∈ (lam.erase m).toFinset
  · rw [Finset.prod_eq_single_of_mem m hmem]
    · rw [Multiset.count_erase_self]
      have hle : lam.count m - 1 ≤ lam.count m := Nat.sub_le _ _
      rw [← Nat.choose_symm hle]
      have h1 : lam.count m - (lam.count m - 1) = 1 := by omega
      rw [h1, Nat.choose_one_right]
    · intro j _ hjm
      rw [Multiset.count_erase_of_ne hjm, Nat.choose_self]
  · have hcnt0 : (lam.erase m).count m = 0 :=
      Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hmem)
    rw [Multiset.count_erase_self] at hcnt0
    have hc1 : lam.count m = 1 := by omega
    rw [hc1]
    refine Finset.prod_eq_one fun j hj => ?_
    have hjm : j ≠ m := fun h => hmem (h ▸ hj)
    rw [Multiset.count_erase_of_ne hjm, Nat.choose_self]

/-- **Strict length triangularity**: if `lam \ {m} ⊆ μ` for a part `m ∈ lam` and `μ ≠ lam`,
then `μ` has strictly more parts than `lam`. -/
lemma card_lt_of_erase_le_of_ne {K : ℕ} {lam μ : Nat.Partition K} {m : ℕ}
    (hm : m ∈ lam.parts) (hle : lam.parts.erase m ≤ μ.parts) (hne : μ ≠ lam) :
    lam.parts.card < μ.parts.card := by
  set δ : Multiset ℕ := μ.parts - lam.parts.erase m
  have hdecomp : δ + lam.parts.erase m = μ.parts := Multiset.sub_add_cancel hle
  have hsum_erase : m + (lam.parts.erase m).sum = K := by
    have h := Multiset.sum_erase hm
    rwa [lam.parts_sum] at h
  have hsum_δ : δ.sum = m := by
    have h := congrArg Multiset.sum hdecomp
    rw [Multiset.sum_add, μ.parts_sum] at h
    omega
  have hm_pos : 0 < m := lam.parts_pos hm
  have hδ_card_ge_two : 2 ≤ δ.card := by
    by_contra hlt
    have hcases : δ.card = 0 ∨ δ.card = 1 := by omega
    rcases hcases with h0 | h1
    · have hδ0 : δ = 0 := Multiset.card_eq_zero.mp h0
      rw [hδ0, Multiset.sum_zero] at hsum_δ
      omega
    · obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp h1
      rw [hp, Multiset.sum_singleton] at hsum_δ
      have hμeq : μ.parts = lam.parts := by
        rw [← hdecomp, hp, hsum_δ, Multiset.singleton_add, Multiset.cons_erase hm]
      exact hne (Nat.Partition.ext hμeq)
  have hcard_μ : μ.parts.card = δ.card + (lam.parts.erase m).card := by
    rw [← hdecomp, Multiset.card_add]
  have hcard_lam : (lam.parts.erase m).card + 1 = lam.parts.card :=
    Multiset.card_erase_add_one hm
  omega

/-- Any vector `x ∈ ker(M_{K, S_max})` vanishing on `smallPartPartitions K S_max` vanishes identically. -/
theorem ker_eq_zero_of_eq_zero_on_small {K S_max : ℕ} (hK : 1 ≤ K) (hS : S_max ≤ K - 1)
    (x : Nat.Partition K → ℚ)
    (hker : partIncidenceLin K S_max x = 0)
    (hsmall : ∀ μ ∈ smallPartPartitions K S_max, x μ = 0) :
    x = 0 := by
  have _ : S_max < K := Nat.lt_of_le_of_lt hS (Nat.sub_lt hK Nat.zero_lt_one)
  suffices h : ∀ d : ℕ, ∀ lam : Nat.Partition K, K - lam.parts.card = d → x lam = 0 by
    funext lam
    exact h (K - lam.parts.card) lam rfl
  intro d
  refine Nat.strong_induction_on
    (p := fun d => ∀ lam : Nat.Partition K, K - lam.parts.card = d → x lam = 0) d ?_
  intro d ih lam hd
  by_cases hlam : lam ∈ smallPartPartitions K S_max
  · exact hsmall lam hlam
  · have hnotall : ∃ p ∈ lam.parts, K - 1 - S_max < p := by
      simpa [smallPartPartitions, not_forall, not_le] using hlam
    obtain ⟨m, hm_mem, hm_gt⟩ := hnotall
    have hm_ge : K - S_max ≤ m := by omega
    have hm_le : m ≤ K := Nat.Partition.le_of_mem_parts hm_mem
    have hsum_erase : (lam.parts.erase m).sum = K - m := by
      have h := Multiset.sum_erase hm_mem
      rw [lam.parts_sum] at h
      omega
    have hKm_lt : K - m < S_max + 1 := by omega
    let νPart : Nat.Partition (K - m) :=
      { parts := lam.parts.erase m
        parts_pos := fun hi => lam.parts_pos (Multiset.erase_subset m lam.parts hi)
        parts_sum := hsum_erase }
    let ν : SubPartition S_max := ⟨⟨K - m, hKm_lt⟩, νPart⟩
    have hrow : ∑ μ : Nat.Partition K, partIncidence K S_max ν μ * x μ = 0 := by
      have h0 := congrFun hker ν
      simpa [partIncidenceLin] using h0
    have hsingle :
        ∑ μ : Nat.Partition K, partIncidence K S_max ν μ * x μ =
          partIncidence K S_max ν lam * x lam := by
      refine Finset.sum_eq_single_of_mem lam (Finset.mem_univ lam) ?_
      intro μ _ hμne
      by_cases hle : lam.parts.erase m ≤ μ.parts
      · have hcard_lt : lam.parts.card < μ.parts.card :=
          card_lt_of_erase_le_of_ne hm_mem hle hμne
        have hμ_le : μ.parts.card ≤ K := partition_card_le μ
        have hd_lt : K - μ.parts.card < d := by omega
        have hxμ : x μ = 0 := ih (K - μ.parts.card) hd_lt μ rfl
        rw [hxμ, mul_zero]
      · have hzero : multisetBinom μ.parts (lam.parts.erase m) = 0 := by
          by_contra hnz
          exact hle ((multisetBinom_ne_zero_iff μ.parts (lam.parts.erase m)).mp hnz)
        change ((multisetBinom μ.parts (lam.parts.erase m) : ℕ) : ℚ) * x μ = 0
        rw [hzero, Nat.cast_zero, zero_mul]
    rw [hsingle] at hrow
    have hdiag_nat : multisetBinom lam.parts (lam.parts.erase m) = lam.parts.count m :=
      multisetBinom_erase_self lam.parts hm_mem
    have hcnt_pos : 0 < lam.parts.count m := Multiset.count_pos.mpr hm_mem
    have hdiag_ne : partIncidence K S_max ν lam ≠ 0 := by
      change ((multisetBinom lam.parts (lam.parts.erase m) : ℕ) : ℚ) ≠ 0
      rw [hdiag_nat]
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcnt_pos)
    exact (mul_eq_zero.mp hrow).resolve_left hdiag_ne

/-- Restriction of `ker(M_{K, S_max})` to the coordinates in `smallPartPartitions K S_max`. -/
def restrictKerToSmall (K S_max : ℕ) :
    LinearMap.ker (partIncidenceLin K S_max) →ₗ[ℚ] (smallPartPartitions K S_max → ℚ) where
  toFun x μ := x.1 μ.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrictKerToSmall_injective {K S_max : ℕ} (hK : 1 ≤ K) (hS : S_max ≤ K - 1) :
    Function.Injective (restrictKerToSmall K S_max) := by
  intro x y hxy
  apply Subtype.ext
  have hdiff : x.1 - y.1 = 0 := by
    refine ker_eq_zero_of_eq_zero_on_small hK hS (x.1 - y.1) ?_ ?_
    · rw [map_sub, LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2, sub_self]
    · intro μ hμ
      have hcoord : x.1 μ = y.1 μ := congrFun hxy ⟨μ, hμ⟩
      simp [Pi.sub_apply, hcoord]
  exact sub_eq_zero.mp hdiff

/-- **Upper bound on kernel dimension**: `dim_ℚ ker(M_{K, S_max}) ≤ |smallPartPartitions K S_max|`. -/
theorem symmetric_kernel_finrank_le {K S_max : ℕ} (hK : 1 ≤ K) (hS : S_max ≤ K - 1) :
    Module.finrank ℚ (LinearMap.ker (partIncidenceLin K S_max)) ≤
      (smallPartPartitions K S_max).card := by
  have hle :
      Module.finrank ℚ (LinearMap.ker (partIncidenceLin K S_max)) ≤
        Module.finrank ℚ (smallPartPartitions K S_max → ℚ) :=
    finrank_le_iff_exists_linearMap.mpr
      ⟨restrictKerToSmall K S_max, restrictKerToSmall_injective hK hS⟩
  rw [Module.finrank_fintype_fun_eq_card ℚ, Fintype.card_coe] at hle
  exact hle

/-! ### Section 3: Lower Bound `dim ker(M_{K, S_max}) ≥ |B_{K, S_max}|` (Signed Cycle Basis) -/

/-- The cycle block of `c : Quotient (SameCycle.setoid σ)` inside `α`. -/
def cycleBlock {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : Finset α :=
  Finset.univ.filter fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c

/-- The weight sum of a cycle `c` of `σ` under `a : α → ℕ`. -/
def cycleWeight {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (a : α → ℕ)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : ℕ :=
  ∑ i ∈ cycleBlock σ c, a i

/-- The multiset of cycle weight sums induced by a permutation `σ : Equiv.Perm α`. -/
def permParts {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (a : α → ℕ) :
    Multiset ℕ :=
  (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))).val.map (cycleWeight σ a)

lemma permParts_card {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (a : α → ℕ) :
    (permParts σ a).card = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  simp [permParts]

lemma permParts_sum {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (a : α → ℕ) :
    (permParts σ a).sum = ∑ i : α, a i := by
  change ∑ c : Quotient (Equiv.Perm.SameCycle.setoid σ), ∑ i ∈ cycleBlock σ c, a i = ∑ i : α, a i
  exact Finset.sum_fiberwise Finset.univ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) a

lemma permParts_pos {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (a : α → ℕ)
    (ha_pos : ∀ i, 0 < a i) : ∀ {p}, p ∈ permParts σ a → 0 < p := by
  intro p hp
  obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  have hi : i ∈ cycleBlock σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) := by
    simp [cycleBlock]
  have hle : a i ≤ cycleWeight σ a (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  exact lt_of_lt_of_le (ha_pos i) hle

/-- The integer partition of `K` formed by the cycle weight sums of `σ : Equiv.Perm α`. -/
def permPartition {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}
    (σ : Equiv.Perm α) (a : α → ℕ) (ha_pos : ∀ i, 0 < a i) (ha_sum : ∑ i, a i = K) :
    Nat.Partition K where
  parts := permParts σ a
  parts_pos := permParts_pos σ a ha_pos
  parts_sum := (permParts_sum σ a).trans ha_sum

private lemma univ_val_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (Finset.univ : Finset α).val.map e = (Finset.univ : Finset β).val := by
  have h : (Finset.univ : Finset α).map e.toEmbedding = Finset.univ := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩
  rw [← h]
  rfl

private lemma finset_val_map_subtype {β : Type*} (T : Finset β) (g : β → ℕ) :
    T.val.map g = (Finset.univ : Finset {x : β // x ∈ T}).val.map (fun x => g x.1) := by
  have h : (Finset.univ : Finset {x : β // x ∈ T}).map (Function.Embedding.subtype (· ∈ T)) = T := by
    ext y
    simp
  have hval : (Finset.univ : Finset {x : β // x ∈ T}).val.map Subtype.val = T.val := by
    simpa [Finset.map_val] using congrArg Finset.val h
  rw [← hval, Multiset.map_map]
  rfl

lemma permParts_one {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℕ) :
    permParts (1 : Equiv.Perm α) a = (Finset.univ : Finset α).val.map a := by
  have hbij : Function.Bijective (Quotient.mk (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm α))) := by
    refine ⟨fun i j hij => ?_, Quotient.exists_rep⟩
    exact Equiv.Perm.sameCycle_one.mp (Quotient.exact hij)
  let e : α ≃ Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm α)) :=
    Equiv.ofBijective _ hbij
  have hcw : ∀ i : α, cycleWeight (1 : Equiv.Perm α) a (e i) = a i := by
    intro i
    have hblk : cycleBlock (1 : Equiv.Perm α) (e i) = {i} := by
      ext j
      simp only [cycleBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Equiv.Perm.sameCycle_one.mp (Quotient.exact h), fun h => by rw [h]; rfl⟩
    simp [cycleWeight, hblk]
  unfold permParts
  rw [← univ_val_map_equiv e, Multiset.map_map]
  exact Multiset.map_congr rfl (fun i _ => hcw i)

lemma permParts_card_le {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (a : α → ℕ) :
    (permParts σ a).card ≤ Fintype.card α := by
  rw [permParts_card]
  exact Fintype.card_le_of_surjective _ Quotient.exists_rep

lemma perm_eq_one_of_permParts_card_ge {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (a : α → ℕ) (hge : Fintype.card α ≤ (permParts σ a).card) :
    σ = 1 := by
  rw [permParts_card] at hge
  have hsurj : Set.SurjOn (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
      (Finset.univ : Finset α)
      (Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
    intro q _
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have hinj := Finset.injOn_of_surjOn_of_card_le
    (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
    (fun _ _ => Finset.mem_univ _) hsurj (by simpa using hge)
  ext i
  have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ i) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i :=
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  exact hinj (Finset.mem_univ (σ i)) (Finset.mem_univ i) hmk

/-! #### Counting Sub-Multisets via Fibers -/

private lemma count_val_map_eq_card_filter {γ : Type*} [DecidableEq γ]
    (s : Finset γ) (f : γ → ℕ) (j : ℕ) :
    (s.val.map f).count j = (s.filter (fun c => f c = j)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : f a = j
    · simp [h, Finset.card_insert_of_notMem, ha, ih]
    · have h' : j ≠ f a := Ne.symm h
      simp [h, h', ih]

/-- Exact fiberwise counting identity:
`multisetBinom (Finset.univ.val.map f) nu` counts subsets `T : Finset γ` with `T.val.map f = nu`. -/
private lemma card_filter_val_map_eq {γ : Type*} [Fintype γ] [DecidableEq γ]
    (f : γ → ℕ) (nu : Multiset ℕ) :
    (Finset.univ.filter fun T : Finset γ => T.val.map f = nu).card =
      multisetBinom (Finset.univ.val.map f) nu := by
  let fiber : ℕ → Finset γ := fun j => Finset.univ.filter (fun c => f c = j)
  let P : Finset (∀ j ∈ nu.toFinset, Finset γ) :=
    nu.toFinset.pi (fun j => (fiber j).powersetCard (nu.count j))
  have hPcard : P.card = multisetBinom (Finset.univ.val.map f) nu := by
    unfold P multisetBinom
    rw [Finset.card_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, count_val_map_eq_card_filter]
  rw [← hPcard]
  refine Finset.card_bij'
    (fun T _ j _ => T.filter (fun c => f c = j))
    (fun g _ => nu.toFinset.attach.biUnion (fun j => g j.1 j.2))
    ?_ ?_ ?_ ?_
  · intro T hT
    have hTeq : T.val.map f = nu := (Finset.mem_filter.mp hT).2
    rw [Finset.mem_pi]
    intro j _
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩
    · rw [← count_val_map_eq_card_filter, hTeq]
  · intro g hg
    rw [Finset.mem_pi] at hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    apply Multiset.ext.mpr
    intro k
    rw [count_val_map_eq_card_filter]
    by_cases hk : k ∈ nu.toFinset
    · have hfilt : (nu.toFinset.attach.biUnion (fun j => g j.1 j.2)).filter (fun c => f c = k) =
          g k hk := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists]
        constructor
        · rintro ⟨⟨j, hj, hcj⟩, hfc⟩
          have hsub : g j hj ⊆ fiber j := (Finset.mem_powersetCard.mp (hg j hj)).1
          have hfj : f c = j := (Finset.mem_filter.mp (hsub hcj)).2
          have hjk : j = k := hfj.symm.trans hfc
          subst hjk
          exact hcj
        · intro hck
          have hsub : g k hk ⊆ fiber k := (Finset.mem_powersetCard.mp (hg k hk)).1
          have hfk : f c = k := (Finset.mem_filter.mp (hsub hck)).2
          exact ⟨⟨k, hk, hck⟩, hfk⟩
      rw [hfilt, (Finset.mem_powersetCard.mp (hg k hk)).2]
    · have hfilt : (nu.toFinset.attach.biUnion (fun j => g j.1 j.2)).filter (fun c => f c = k) =
          ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Subtype.exists, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨j, hj, hcj⟩ hfc
        have hsub : g j hj ⊆ fiber j := (Finset.mem_powersetCard.mp (hg j hj)).1
        have hfj : f c = j := (Finset.mem_filter.mp (hsub hcj)).2
        exact hk (hfj.symm.trans hfc ▸ hj)
      rw [hfilt, Finset.card_empty,
        Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hk)]
  · intro T hT
    have hTeq : T.val.map f = nu := (Finset.mem_filter.mp hT).2
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hcT, _⟩
      exact hcT
    · intro hcT
      have hfc_mem : f c ∈ nu.toFinset := by
        rw [Multiset.mem_toFinset, ← hTeq]
        exact Multiset.mem_map_of_mem f hcT
      exact ⟨f c, hfc_mem, hcT, rfl⟩
  · intro g hg
    rw [Finset.mem_pi] at hg
    funext k hk
    ext c
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨⟨j, hj, hcj⟩, hfc⟩
      have hsub : g j hj ⊆ fiber j := (Finset.mem_powersetCard.mp (hg j hj)).1
      have hfj : f c = j := (Finset.mem_filter.mp (hsub hcj)).2
      have hjk : j = k := hfj.symm.trans hfc
      subst hjk
      exact hcj
    · intro hck
      have hsub : g k hk ⊆ fiber k := (Finset.mem_powersetCard.mp (hg k hk)).1
      have hfk : f c = k := (Finset.mem_filter.mp (hsub hck)).2
      exact ⟨⟨k, hk, hck⟩, hfk⟩

/-! #### Cycle Subsets ↔ `σ`-Invariant Subsets -/

/-- A subset `I : Finset α` is invariant under `σ : Equiv.Perm α`. -/
def IsPermInv {α : Type*} (σ : Equiv.Perm α) (I : Finset α) : Prop :=
  ∀ i : α, σ i ∈ I ↔ i ∈ I

private lemma mem_of_isPermInv_pow {α : Type*} {σ : Equiv.Perm α} {I : Finset α}
    (hI : IsPermInv σ I) : ∀ (n : ℕ) (x : α), (σ ^ n) x ∈ I ↔ x ∈ I
  | 0, _ => Iff.rfl
  | n + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, hI, mem_of_isPermInv_pow hI n x]

private lemma mem_of_isPermInv_zpow {α : Type*} {σ : Equiv.Perm α} {I : Finset α}
    (hI : IsPermInv σ I) : ∀ (n : ℤ) (x : α), (σ ^ n) x ∈ I ↔ x ∈ I
  | Int.ofNat n, x => mem_of_isPermInv_pow hI n x
  | Int.negSucc n, x => by
    rw [zpow_negSucc]
    have h := mem_of_isPermInv_pow hI (n + 1) ((σ ^ (n + 1))⁻¹ x)
    simpa using h.symm

private lemma mem_image_mk_iff_of_isPermInv {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {I : Finset α} (hI : IsPermInv σ I) (i : α) :
    i ∈ I ↔ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i ∈
      I.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) := by
  constructor
  · exact Finset.mem_image_of_mem _
  · intro hi
    obtain ⟨j, hjI, hji⟩ := Finset.mem_image.mp hi
    obtain ⟨n, rfl⟩ := Quotient.exact hji
    exact (mem_of_isPermInv_zpow hI n j).mpr hjI

private lemma image_mk_val_map_eq_permParts_subtypePerm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (a : α → ℕ) (I : Finset α) (hI : IsPermInv σ I) :
    (I.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))).val.map (cycleWeight σ a) =
      permParts (σ.subtypePerm hI) (fun x : {i : α // i ∈ I} => a x.1) := by
  let T : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    I.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
  let σI : Equiv.Perm {i : α // i ∈ I} := σ.subtypePerm hI
  let e : {c : Quotient (Equiv.Perm.SameCycle.setoid σ) // c ∈ T} ≃
      Quotient (Equiv.Perm.SameCycle.setoid σI) :=
    Equiv.subtypeQuotientEquivQuotientSubtype (fun i : α => i ∈ I)
      (s₁ := Equiv.Perm.SameCycle.setoid σ)
      (s₂ := Equiv.Perm.SameCycle.setoid σI)
      (fun c => c ∈ T)
      (mem_image_mk_iff_of_isPermInv hI)
      (fun _ _ => Equiv.Perm.sameCycle_subtypePerm)
  have hcw : ∀ c : {c : Quotient (Equiv.Perm.SameCycle.setoid σ) // c ∈ T},
      cycleWeight σI (fun x : {i : α // i ∈ I} => a x.1) (e c) = cycleWeight σ a c.1 := by
    intro c
    unfold cycleWeight
    refine Finset.sum_bij'
      (fun x _ => x.1)
      (fun i hi => ⟨i, (mem_image_mk_iff_of_isPermInv hI i).mpr
        ((Finset.mem_filter.mp hi).2.symm ▸ c.2)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hxe : Quotient.mk (Equiv.Perm.SameCycle.setoid σI) x = e c :=
        (Finset.mem_filter.mp hx).2
      have hsymm : e.symm (Quotient.mk (Equiv.Perm.SameCycle.setoid σI) x) = c := by
        rw [hxe, Equiv.symm_apply_apply]
      have hsymm_mk : e.symm (Quotient.mk (Equiv.Perm.SameCycle.setoid σI) x) =
          ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.1,
            (mem_image_mk_iff_of_isPermInv hI x.1).mp x.2⟩ := rfl
      have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.1 = c.1 := by
        rw [hsymm_mk] at hsymm
        exact congrArg Subtype.val hsymm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩
    · intro i hi
      have himk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c.1 :=
        (Finset.mem_filter.mp hi).2
      have hiI : i ∈ I := (mem_image_mk_iff_of_isPermInv hI i).mpr (himk.symm ▸ c.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsub : (⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i,
          (mem_image_mk_iff_of_isPermInv hI i).mp hiI⟩ :
          {q : Quotient (Equiv.Perm.SameCycle.setoid σ) // q ∈ T}) = c :=
        Subtype.ext himk
      have heq : e ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i,
          (mem_image_mk_iff_of_isPermInv hI i).mp hiI⟩ =
          Quotient.mk (Equiv.Perm.SameCycle.setoid σI) ⟨i, hiI⟩ := rfl
      exact heq.symm.trans (congrArg e hsub)
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  change T.val.map (cycleWeight σ a) = permParts σI (fun x : {i : α // i ∈ I} => a x.1)
  rw [finset_val_map_subtype T (cycleWeight σ a)]
  unfold permParts
  rw [← univ_val_map_equiv e, Multiset.map_map]
  exact Multiset.map_congr rfl (fun c _ => (hcw c).symm)

/-- For any fixed `σ : Equiv.Perm α`, `multisetBinom (permParts σ a) nu` counts the
`σ`-invariant subsets `I : Finset α` whose restricted cycle-weight multiset equals `nu`. -/
private lemma multisetBinom_permParts_eq_card_inv {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (a : α → ℕ) (nu : Multiset ℕ) :
    multisetBinom (permParts σ a) nu =
      (Finset.univ.filter fun I : Finset α =>
        ∃ hI : IsPermInv σ I,
          permParts (σ.subtypePerm hI) (fun x : {i : α // i ∈ I} => a x.1) = nu).card := by
  change multisetBinom
      ((Finset.univ : Finset (Quotient (Equiv.Perm.SameCycle.setoid σ))).val.map (cycleWeight σ a))
      nu = _
  rw [← card_filter_val_map_eq (cycleWeight σ a) nu]
  refine Finset.card_bij'
    (fun T _ => Finset.univ.filter fun i : α =>
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i ∈ T)
    (fun I _ => I.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)))
    ?_ ?_ ?_ ?_
  · intro T hT
    have hTeq : T.val.map (cycleWeight σ a) = nu := (Finset.mem_filter.mp hT).2
    let I : Finset α :=
      Finset.univ.filter fun i : α => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i ∈ T
    have hI : IsPermInv σ I := by
      intro i
      have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ i) =
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i :=
        Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
      simp [I, hmk]
    have hImg : I.image (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) = T := by
      ext c
      simp only [Finset.mem_image, I, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hc
        obtain ⟨i, rfl⟩ := Quotient.exists_rep c
        exact ⟨i, hc, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ I, ⟨hI, ?_⟩⟩
    exact (image_mk_val_map_eq_permParts_subtypePerm σ a I hI).symm.trans (by rw [hImg, hTeq])
  · intro I hI_mem
    obtain ⟨hI, hparts⟩ := (Finset.mem_filter.mp hI_mem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (image_mk_val_map_eq_permParts_subtypePerm σ a I hI).trans hparts
  · intro T _
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hc
      obtain ⟨i, rfl⟩ := Quotient.exists_rep c
      exact ⟨i, hc, rfl⟩
  · intro I hI_mem
    obtain ⟨hI, _⟩ := (Finset.mem_filter.mp hI_mem).2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_image_mk_iff_of_isPermInv hI i).symm

/-! #### Explicit Signed Cycle Vector `cycleVec μ` -/

private lemma list_getElem_val_map (l : List ℕ) :
    (Finset.univ : Finset (Fin l.length)).val.map (fun i : Fin l.length => l[i.1]'i.2) =
      (l : Multiset ℕ) := by
  induction l with
  | nil =>
    have h0 : (Finset.univ : Finset (Fin 0)) = ∅ := by ext i; exact Fin.elim0 i
    rw [h0]
    rfl
  | cons x xs ih =>
    have huniv : (Finset.univ : Finset (Fin (xs.length + 1))) =
        Finset.cons (0 : Fin (xs.length + 1))
          ((Finset.univ : Finset (Fin xs.length)).map (Fin.succEmb xs.length))
          (by simp) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    change (Finset.univ : Finset (Fin (xs.length + 1))).val.map
        (fun i : Fin (xs.length + 1) => (x :: xs)[i.1]'i.2) = x ::ₘ (xs : Multiset ℕ)
    rw [huniv, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    congr 1

/-- Indexed parts of a partition `μ : Nat.Partition K`. -/
def partAt {K : ℕ} (μ : Nat.Partition K) : Fin μ.parts.toList.length → ℕ :=
  fun i => μ.parts.toList[i.1]'i.2

lemma partAt_val_map {K : ℕ} (μ : Nat.Partition K) :
    (Finset.univ : Finset (Fin μ.parts.toList.length)).val.map (partAt μ) = μ.parts := by
  unfold partAt
  rw [list_getElem_val_map, Multiset.coe_toList]

lemma partAt_mem {K : ℕ} (μ : Nat.Partition K) (i : Fin μ.parts.toList.length) :
    partAt μ i ∈ μ.parts := by
  rw [← partAt_val_map μ]
  exact Multiset.mem_map_of_mem (partAt μ) (Finset.mem_univ i)

lemma partAt_pos {K : ℕ} (μ : Nat.Partition K) (i : Fin μ.parts.toList.length) :
    0 < partAt μ i :=
  μ.parts_pos (partAt_mem μ i)

lemma partAt_sum {K : ℕ} (μ : Nat.Partition K) :
    ∑ i : Fin μ.parts.toList.length, partAt μ i = K := by
  change ((Finset.univ : Finset (Fin μ.parts.toList.length)).val.map (partAt μ)).sum = K
  rw [partAt_val_map μ, μ.parts_sum]

/-- The signed cycle basis vector `w^(μ) = ∑_{σ ∈ S_r} sgn(σ) e_{permPartition σ (partAt μ)}`. -/
def cycleVec {K : ℕ} (μ : Nat.Partition K) : Nat.Partition K → ℚ :=
  fun lam =>
    ∑ σ : Equiv.Perm (Fin μ.parts.toList.length),
      if permPartition σ (partAt μ) (partAt_pos μ) (partAt_sum μ) = lam then
        ((Equiv.Perm.sign σ : ℤ) : ℚ)
      else 0

/-- Unitriangularity in length: `cycleVec μ μ = 1`. -/
theorem cycleVec_self {K : ℕ} (μ : Nat.Partition K) : cycleVec μ μ = 1 := by
  unfold cycleVec
  have hone : permPartition (1 : Equiv.Perm (Fin μ.parts.toList.length))
      (partAt μ) (partAt_pos μ) (partAt_sum μ) = μ := by
    apply Nat.Partition.ext
    change permParts (1 : Equiv.Perm (Fin μ.parts.toList.length)) (partAt μ) = μ.parts
    rw [permParts_one, partAt_val_map]
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Fin μ.parts.toList.length)) (Finset.mem_univ _)]
  · simp [hone]
  · intro σ _ hσ
    have hne : permPartition σ (partAt μ) (partAt_pos μ) (partAt_sum μ) ≠ μ := by
      intro heq
      have hcard : Fintype.card (Fin μ.parts.toList.length) ≤ (permParts σ (partAt μ)).card := by
        have hc := congrArg (fun p : Nat.Partition K => p.parts.card) heq
        change (permParts σ (partAt μ)).card = μ.parts.card at hc
        rw [hc, Fintype.card_fin, Multiset.length_toList]
      exact hσ (perm_eq_one_of_permParts_card_ge σ (partAt μ) hcard)
    simp [hne]

/-- Unitriangularity in length: `cycleVec μ lam = 0` whenever `lam ≠ μ` and `μ.parts.card ≤ lam.parts.card`. -/
theorem cycleVec_eq_zero_of_card_le_of_ne {K : ℕ} {μ lam : Nat.Partition K}
    (hcard : μ.parts.card ≤ lam.parts.card) (hne : lam ≠ μ) :
    cycleVec μ lam = 0 := by
  unfold cycleVec
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hne_σ : permPartition σ (partAt μ) (partAt_pos μ) (partAt_sum μ) ≠ lam := by
    intro heq
    have hge : Fintype.card (Fin μ.parts.toList.length) ≤ (permParts σ (partAt μ)).card := by
      have hc := congrArg (fun p : Nat.Partition K => p.parts.card) heq
      change (permParts σ (partAt μ)).card = lam.parts.card at hc
      rw [hc, Fintype.card_fin, Multiset.length_toList]
      exact hcard
    have hσ1 : σ = 1 := perm_eq_one_of_permParts_card_ge σ (partAt μ) hge
    subst hσ1
    have hone : permPartition (1 : Equiv.Perm (Fin μ.parts.toList.length))
        (partAt μ) (partAt_pos μ) (partAt_sum μ) = μ := by
      apply Nat.Partition.ext
      change permParts (1 : Equiv.Perm (Fin μ.parts.toList.length)) (partAt μ) = μ.parts
      rw [permParts_one, partAt_val_map]
    exact hne (heq.symm.trans hone)
  simp [hne_σ]

/-- **Kernel membership**: for every `μ ∈ smallPartPartitions K S_max`, `cycleVec μ ∈ ker(M_{K, S_max})`. -/
theorem cycleVec_mem_ker {K S_max : ℕ} (hK : 1 ≤ K) (hS : S_max ≤ K - 1)
    {μ : Nat.Partition K} (hμ : μ ∈ smallPartPartitions K S_max) :
    cycleVec μ ∈ LinearMap.ker (partIncidenceLin K S_max) := by
  have _ : S_max < K := Nat.lt_of_le_of_lt hS (Nat.sub_lt hK Nat.zero_lt_one)
  rw [LinearMap.mem_ker]
  ext ν
  change ∑ lam : Nat.Partition K, partIncidence K S_max ν lam * cycleVec μ lam = 0
  let r := μ.parts.toList.length
  let a : Fin r → ℕ := partAt μ
  have ha_le : ∀ i : Fin r, a i ≤ K - 1 - S_max :=
    fun i => (Finset.mem_filter.mp hμ).2 (a i) (partAt_mem μ i)
  have hstep1 :
      (∑ lam : Nat.Partition K, partIncidence K S_max ν lam * cycleVec μ lam) =
        ∑ σ : Equiv.Perm (Fin r),
          (multisetBinom (permParts σ a) ν.2.parts : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
    simp_rw [cycleVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single_of_mem (permPartition σ a (partAt_pos μ) (partAt_sum μ))
      (Finset.mem_univ _)]
    · rw [ite_eq_left rfl]
      rfl
    · intro lam _ hlam
      have hne : permPartition σ (partAt μ) (partAt_pos μ) (partAt_sum μ) ≠ lam := hlam.symm
      rw [ite_eq_right hne, mul_zero]
  rw [hstep1]
  have hstep2 :
      (∑ σ : Equiv.Perm (Fin r),
          (multisetBinom (permParts σ a) ν.2.parts : ℚ) * ((Equiv.Perm.sign σ : ℤ) : ℚ)) =
        ∑ I : Finset (Fin r),
          ∑ σ : Equiv.Perm (Fin r),
            if (∃ hI : IsPermInv σ I,
                permParts (σ.subtypePerm hI) (fun x : {i : Fin r // i ∈ I} => a x.1) = ν.2.parts)
            then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [multisetBinom_permParts_eq_card_inv σ a ν.2.parts]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hstep2]
  refine Finset.sum_eq_zero fun I _ => ?_
  by_cases hsumI : ∑ i ∈ I, a i = ν.1.1
  · have hcompl_sum : ∑ i ∈ Iᶜ, a i = K - ν.1.1 := by
      have htot : (∑ i ∈ I, a i) + (∑ i ∈ Iᶜ, a i) = ∑ i : Fin r, a i :=
        Finset.sum_add_sum_compl I a
      rw [hsumI, partAt_sum μ] at htot
      omega
    have hνle : ν.1.1 ≤ S_max := Nat.lt_succ_iff.mp ν.1.2
    have hcompl_card : 1 < Iᶜ.card := by
      by_contra hle1
      have hcases : Iᶜ.card = 0 ∨ Iᶜ.card = 1 := by omega
      rcases hcases with h0 | h1
      · have hempty : Iᶜ = ∅ := Finset.card_eq_zero.mp h0
        rw [hempty, Finset.sum_empty] at hcompl_sum
        omega
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        rw [hi₀, Finset.sum_singleton] at hcompl_sum
        have hle_i₀ : a i₀ ≤ K - 1 - S_max := ha_le i₀
        omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcompl_card
    have hxI : x ∉ I := Finset.mem_compl.mp hx
    have hyI : y ∉ I := Finset.mem_compl.mp hy
    let s : Equiv.Perm (Fin r) := Equiv.swap x y
    have hs_mem : ∀ z : Fin r, s z ∈ I ↔ z ∈ I := by
      intro z
      by_cases hzx : z = x
      · subst hzx
        simp [s, hxI, hyI]
      · by_cases hzy : z = y
        · subst hzy
          simp [s, hxI, hyI]
        · simp [s, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    let f : Equiv.Perm (Fin r) → ℚ := fun σ =>
      if (∃ hI : IsPermInv σ I,
          permParts (σ.subtypePerm hI) (fun u : {i : Fin r // i ∈ I} => a u.1) = ν.2.parts)
      then ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0
    have hP_iff : ∀ σ : Equiv.Perm (Fin r),
        (∃ hI : IsPermInv (s * σ) I,
          permParts ((s * σ).subtypePerm hI) (fun u : {i : Fin r // i ∈ I} => a u.1) = ν.2.parts) ↔
        (∃ hI : IsPermInv σ I,
          permParts (σ.subtypePerm hI) (fun u : {i : Fin r // i ∈ I} => a u.1) = ν.2.parts) := by
      intro σ
      have hinv_iff : IsPermInv (s * σ) I ↔ IsPermInv σ I := by
        constructor <;> intro h i
        · have := h i
          simpa [Equiv.Perm.mul_apply, hs_mem] using this
        · simp [Equiv.Perm.mul_apply, hs_mem, h i]
      have hsub_eq : ∀ (hI : IsPermInv σ I) (hI' : IsPermInv (s * σ) I),
          (s * σ).subtypePerm hI' = σ.subtypePerm hI := by
        intro hI hI'
        apply Equiv.ext
        rintro ⟨i, hi⟩
        apply Subtype.ext
        have hσi : σ i ∈ I := (hI i).mpr hi
        have hne_x : σ i ≠ x := fun h => hxI (h ▸ hσi)
        have hne_y : σ i ≠ y := fun h => hyI (h ▸ hσi)
        change (s * σ) i = σ i
        rw [Equiv.Perm.mul_apply]
        exact Equiv.swap_apply_of_ne_of_ne hne_x hne_y
      constructor
      · rintro ⟨hI', hparts⟩
        have hI : IsPermInv σ I := hinv_iff.mp hI'
        exact ⟨hI, by rwa [← hsub_eq hI hI']⟩
      · rintro ⟨hI, hparts⟩
        have hI' : IsPermInv (s * σ) I := hinv_iff.mpr hI
        exact ⟨hI', by rwa [hsub_eq hI hI']⟩
    have hf_neg : ∀ σ : Equiv.Perm (Fin r), f (s * σ) = -f σ := by
      intro σ
      dsimp only [f]
      by_cases hP : ∃ hI : IsPermInv σ I,
          permParts (σ.subtypePerm hI) (fun u : {i : Fin r // i ∈ I} => a u.1) = ν.2.parts
      · rw [ite_eq_left ((hP_iff σ).mpr hP), ite_eq_left hP, Equiv.Perm.sign_mul,
          Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one]
        push_cast
        ring
      · rw [ite_eq_right (mt (hP_iff σ).mp hP), ite_eq_right hP, neg_zero]
    change ∑ σ : Equiv.Perm (Fin r), f σ = 0
    have hreidx : (∑ σ : Equiv.Perm (Fin r), f σ) = ∑ σ : Equiv.Perm (Fin r), f (s * σ) :=
      (Equiv.sum_comp (Equiv.mulLeft s) f).symm
    have hneg_sum : (∑ σ : Equiv.Perm (Fin r), f σ) = -(∑ σ : Equiv.Perm (Fin r), f σ) := by
      calc (∑ σ : Equiv.Perm (Fin r), f σ)
          = ∑ σ : Equiv.Perm (Fin r), f (s * σ) := hreidx
        _ = ∑ σ : Equiv.Perm (Fin r), (-f σ) := Finset.sum_congr rfl (fun σ _ => hf_neg σ)
        _ = -(∑ σ : Equiv.Perm (Fin r), f σ) := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℚ) * (∑ σ : Equiv.Perm (Fin r), f σ) = 0 := by
      calc (2 : ℚ) * (∑ σ : Equiv.Perm (Fin r), f σ)
          = (∑ σ : Equiv.Perm (Fin r), f σ) + (∑ σ : Equiv.Perm (Fin r), f σ) := by ring
        _ = (∑ σ : Equiv.Perm (Fin r), f σ) + -(∑ σ : Equiv.Perm (Fin r), f σ) := by
            nth_rw 2 [hneg_sum]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · refine Finset.sum_eq_zero fun σ _ => ?_
    have hnot : ¬ (∃ hI : IsPermInv σ I,
        permParts (σ.subtypePerm hI) (fun u : {i : Fin r // i ∈ I} => a u.1) = ν.2.parts) := by
      rintro ⟨hI, hparts⟩
      have hsum_eq := congrArg Multiset.sum hparts
      rw [permParts_sum, ν.2.parts_sum] at hsum_eq
      have hsub_sum : (∑ u : {i : Fin r // i ∈ I}, a u.1) = ∑ i ∈ I, a i := by
        have huniv : (Finset.univ : Finset {i : Fin r // i ∈ I}) = I.attach := by
          ext u
          simp
        change ∑ u ∈ (Finset.univ : Finset {i : Fin r // i ∈ I}), a u.1 = ∑ i ∈ I, a i
        rw [huniv, Finset.sum_attach]
      exact hsumI (hsub_sum.symm.trans hsum_eq)
    rw [ite_eq_right hnot]

/-- The family `{cycleVec μ | μ ∈ smallPartPartitions K S_max}` is `ℚ`-linearly independent
inside `ker(M_{K, S_max})`. -/
theorem cycleVec_linearIndependent {K S_max : ℕ} (hK : 1 ≤ K) (hS : S_max ≤ K - 1) :
    LinearIndependent ℚ
      (fun μ : smallPartPartitions K S_max =>
        (⟨cycleVec μ.1, cycleVec_mem_ker hK hS μ.2⟩ :
          LinearMap.ker (partIncidenceLin K S_max))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ lam : Nat.Partition K,
      ∑ μ : smallPartPartitions K S_max, g μ * cycleVec μ.1 lam = 0 := by
    intro lam
    have hval : ((LinearMap.ker (partIncidenceLin K S_max)).subtype
        (∑ μ : smallPartPartitions K S_max,
          g μ • (⟨cycleVec μ.1, cycleVec_mem_ker hK hS μ.2⟩ :
            LinearMap.ker (partIncidenceLin K S_max)))) lam = 0 := by
      rw [hg, map_zero]; rfl
    rw [map_sum] at hval
    simp only [map_smul, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    exact hval
  suffices h : ∀ d : ℕ, ∀ μ : smallPartPartitions K S_max, K - μ.1.parts.card = d → g μ = 0 by
    intro μ
    exact h (K - μ.1.parts.card) μ rfl
  intro d
  refine Nat.strong_induction_on
    (p := fun d => ∀ μ : smallPartPartitions K S_max, K - μ.1.parts.card = d → g μ = 0) d ?_
  intro d ih μ hd
  have hrow := hcoord μ.1
  have hsingle :
      (∑ ν : smallPartPartitions K S_max, g ν * cycleVec ν.1 μ.1) = g μ * cycleVec μ.1 μ.1 := by
    refine Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ) ?_
    intro ν _ hνne
    by_cases hcard : ν.1.parts.card ≤ μ.1.parts.card
    · have hvalne : μ.1 ≠ ν.1 := fun h => hνne (Subtype.ext h.symm)
      rw [cycleVec_eq_zero_of_card_le_of_ne hcard hvalne, mul_zero]
    · have hνle : ν.1.parts.card ≤ K := partition_card_le ν.1
      have hd_lt : K - ν.1.parts.card < d := by omega
      rw [ih (K - ν.1.parts.card) hd_lt ν rfl, zero_mul]
  rw [hsingle, cycleVec_self, mul_one] at hrow
  exact hrow

/-- **Lower bound on kernel dimension**: `|smallPartPartitions K S_max| ≤ dim_ℚ ker(M_{K, S_max})`. -/
theorem symmetric_kernel_finrank_ge {K S_max : ℕ} (hK : 1 ≤ K) (hS : S_max ≤ K - 1) :
    (smallPartPartitions K S_max).card ≤
      Module.finrank ℚ (LinearMap.ker (partIncidenceLin K S_max)) := by
  have hle := (cycleVec_linearIndependent hK hS).fintype_card_le_finrank
  rwa [Fintype.card_coe] at hle

/-! ### Section 4: Main Theorem & Sharp Corollaries -/

/-- Exact kernel dimension theorem for all `K ≥ 1` and `S_max ≤ K - 1`. -/
theorem symmetric_kernel_finrank_eq_of_pos {K S_max : ℕ} (hK : 1 ≤ K) (hS : S_max ≤ K - 1) :
    Module.finrank ℚ (LinearMap.ker (partIncidenceLin K S_max)) =
      (smallPartPartitions K S_max).card :=
  le_antisymm (symmetric_kernel_finrank_le hK hS) (symmetric_kernel_finrank_ge hK hS)

/-- **Main Theorem (Exact `S_K` Partition Kernel Dimension)**:
for every `K ≥ 2` and every `0 ≤ S_max ≤ K - 1`,
`dim_ℚ ker(M_{K, S_max}) = p_{parts ≤ K - 1 - S_max}(K)`. -/
theorem symmetric_kernel_finrank_eq {K S_max : ℕ} (hK : 2 ≤ K) (hS : S_max ≤ K - 1) :
    Module.finrank ℚ (LinearMap.ker (partIncidenceLin K S_max)) =
      (smallPartPartitions K S_max).card :=
  symmetric_kernel_finrank_eq_of_pos (by omega) hS

/-- **Corollary 1 (Trivial kernel at `S_max = K - 1`)**:
for every `K ≥ 2`, `dim_ℚ ker(M_{K, K - 1}) = 0`. -/
theorem symmetric_kernel_trivial_at_K_sub_one {K : ℕ} (hK : 2 ≤ K) :
    Module.finrank ℚ (LinearMap.ker (partIncidenceLin K (K - 1))) = 0 := by
  rw [symmetric_kernel_finrank_eq hK le_rfl]
  have hempty : smallPartPartitions K (K - 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro lam hlam
    have hparts_le : ∀ p ∈ lam.parts, p ≤ 0 := by
      intro p hp
      have h := (Finset.mem_filter.mp hlam).2 p hp
      omega
    have hne0 : lam.parts ≠ 0 := by
      intro h0
      have hs := lam.parts_sum
      rw [h0, Multiset.sum_zero] at hs
      omega
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne0
    have hpos : 0 < p := lam.parts_pos hp
    have hle0 : p ≤ 0 := hparts_le p hp
    omega
  rw [hempty, Finset.card_empty]

/-- The all-ones partition `(1^K)` of `K`. -/
def allOnesPartition (K : ℕ) : Nat.Partition K where
  parts := Multiset.replicate K 1
  parts_pos := by
    intro i hi
    have h1 : i = 1 := (Multiset.mem_replicate.mp hi).2
    omega
  parts_sum := by simp

lemma smallPartPartitions_at_K_sub_two {K : ℕ} (hK : 2 ≤ K) :
    smallPartPartitions K (K - 2) = {allOnesPartition K} := by
  ext lam
  simp only [smallPartPartitions, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  have hbound : K - 1 - (K - 2) = 1 := by omega
  rw [hbound]
  constructor
  · intro hall
    apply Nat.Partition.ext
    have hall1 : ∀ p ∈ lam.parts, p = 1 := by
      intro p hp
      have hpos : 0 < p := lam.parts_pos hp
      have hle1 : p ≤ 1 := hall p hp
      omega
    have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
      Multiset.eq_replicate_card.mpr hall1
    have hcardK : lam.parts.card = K := by
      have hsum := congrArg Multiset.sum hrep
      rw [lam.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum.symm
    rw [hrep, hcardK]
    rfl
  · rintro rfl p hp
    have h1 : p = 1 := (Multiset.mem_replicate.mp hp).2
    omega

/-- **Corollary 2 (Uniqueness of the `S_K` alternating gadget at `S_max = K - 2`)**:
for every `K ≥ 2`, `dim_ℚ ker(M_{K, K - 2}) = 1`. -/
theorem symmetric_kernel_unique_at_K_sub_two {K : ℕ} (hK : 2 ≤ K) :
    Module.finrank ℚ (LinearMap.ker (partIncidenceLin K (K - 2))) = 1 := by
  rw [symmetric_kernel_finrank_eq hK (by omega), smallPartPartitions_at_K_sub_two hK,
    Finset.card_singleton]

/-- Explicit nonzero generator of the 1-dimensional kernel at `S_max = K - 2`:
`cycleVec (allOnesPartition K)` lies in `ker(M_{K, K - 2})` and is nonzero. -/
theorem allOnes_cycleVec_mem_ker_and_ne_zero {K : ℕ} (hK : 2 ≤ K) :
    cycleVec (allOnesPartition K) ∈ LinearMap.ker (partIncidenceLin K (K - 2)) ∧
      cycleVec (allOnesPartition K) ≠ 0 := by
  refine ⟨cycleVec_mem_ker (by omega) (by omega) ?_, ?_⟩
  · rw [smallPartPartitions_at_K_sub_two hK]
    exact Finset.mem_singleton_self _
  · intro h0
    have h1 := cycleVec_self (allOnesPartition K)
    rw [h0, Pi.zero_apply] at h1
    exact zero_ne_one h1

#print axioms multisetBinom_ne_zero_iff
#print axioms multisetBinom_erase_self
#print axioms card_lt_of_erase_le_of_ne
#print axioms ker_eq_zero_of_eq_zero_on_small
#print axioms symmetric_kernel_finrank_le
#print axioms cycleVec_self
#print axioms cycleVec_eq_zero_of_card_le_of_ne
#print axioms cycleVec_mem_ker
#print axioms cycleVec_linearIndependent
#print axioms symmetric_kernel_finrank_ge
#print axioms symmetric_kernel_finrank_eq_of_pos
#print axioms symmetric_kernel_finrank_eq
#print axioms symmetric_kernel_trivial_at_K_sub_one
#print axioms symmetric_kernel_unique_at_K_sub_two
#print axioms allOnes_cycleVec_mem_ker_and_ne_zero

end

end TwinPrimes.ParityBarriers.SymmetricKernelRank
