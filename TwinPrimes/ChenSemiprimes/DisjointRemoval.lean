import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Disjoint Removal Ribbon Count

Formal Lean 4 certification that for a finite set `P` of primes `p` with `b ≤ p + 2`,
the eligible set (`(p + 2).primeFactorsList.length ≤ 2`) partitions into `kept P b` and
`removed P b`, and `removed P b` counts the ribbon of distinct-factor semiprimes and
prime squares with least prime factor `< b`.

@domain ChenSemiprimes
@role reduction
@status verified
@requires Mathlib.Data.Nat.Factors, Mathlib.Order.Interval.Finset.Nat, Mathlib.Algebra.BigOperators.Group.Finset.Basic
@provides eligible, kept, removed, ribbon, solution
@combines-with TwinPrimes.ChenSemiprimes.PascadiReturn, TwinPrimes.ChenSemiprimes.IntegratedEnvelope
-/

namespace TwinPrimes.ChenSemiprimes.DisjointRemoval

def eligible (P : Finset ℕ) : Finset ℕ :=
  P.filter fun p => (p + 2).primeFactorsList.length ≤ 2

def kept (P : Finset ℕ) (z : ℕ) : Finset ℕ :=
  (eligible P).filter fun p => z ≤ (p + 2).minFac

def removed (P : Finset ℕ) (z : ℕ) : Finset ℕ :=
  P.filter fun p => (p + 2).primeFactorsList.length = 2 ∧ (p + 2).minFac < z

def fiber (P : Finset ℕ) (q : ℕ) : Finset ℕ :=
  P.filter fun p => (p + 2).primeFactorsList.length = 2 ∧ (p + 2).minFac = q

def distinctPairs (P : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (fiber P q).filter fun p => q < (p + 2) / q

def squares (P : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (fiber P q).filter fun p => q = (p + 2) / q

def ribbon (P : Finset ℕ) (a b : ℕ) : ℕ :=
  ∑ q ∈ Finset.Ico a b, ((distinctPairs P q).card + (squares P q).card)

def Goal : Prop :=
  ∀ (P : Finset ℕ) (a b : ℕ), a ≤ b →
    (∀ p ∈ P, p.Prime ∧ b ≤ p + 2) →
    (kept P b).card + (removed P b).card = (eligible P).card ∧
    (removed P b).card = ribbon P 0 b ∧
    (removed P b).card = (removed P a).card + ribbon P a b

private theorem kept_partition (P : Finset ℕ) (b : ℕ)
    (bound : ∀ p ∈ P, b ≤ p + 2) :
    (kept P b).card + (removed P b).card = (eligible P).card := by
  have complement : removed P b =
      (eligible P).filter (fun p => ¬ b ≤ (p + 2).minFac) := by
    ext p
    simp only [removed, eligible, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨hp, hlen, hlt⟩
      exact ⟨⟨hp, hlen.le⟩, hlt⟩
    · rintro ⟨⟨hp, hlen⟩, hlt⟩
      refine ⟨hp, ?_, hlt⟩
      have hprod := Nat.prod_primeFactorsList (n := p + 2) (by omega)
      have hbound := bound p hp
      rw [Nat.primeFactorsList_add_two, List.length_cons] at hlen ⊢
      by_contra hne
      have empty : ((p + 2) / (p + 2).minFac).primeFactorsList = [] :=
        List.length_eq_zero_iff.mp (by omega)
      rw [Nat.primeFactorsList_add_two, empty, List.prod_singleton] at hprod
      omega
  rw [complement]
  exact Finset.card_filter_add_card_filter_not (s := eligible P) (fun p => b ≤ (p + 2).minFac)

private theorem fiber_partition (P : Finset ℕ) (q : ℕ) :
    (distinctPairs P q).card + (squares P q).card = (fiber P q).card := by
  have complement : squares P q =
      (fiber P q).filter (fun p => ¬ q < (p + 2) / q) := by
    ext p
    simp only [squares, Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨hp, heq⟩
      exact ⟨hp, heq.ge⟩
    · rintro ⟨hp, hle⟩
      refine ⟨hp, le_antisymm ?_ hle⟩
      obtain ⟨_, hlen, hq⟩ := Finset.mem_filter.mp hp
      rw [← hq]
      apply Nat.minFac_le_div (by omega)
      intro hprime
      simp [Nat.primeFactorsList_prime hprime] at hlen
  rw [complement]
  exact Finset.card_filter_add_card_filter_not (s := fiber P q) (fun p => q < (p + 2) / q)

private theorem ribbon_count (P : Finset ℕ) (a b : ℕ) :
    ribbon P a b = ((removed P b).filter (fun p => ¬ (p + 2).minFac < a)).card := by
  let S := P.filter (fun p => (p + 2).primeFactorsList.length = 2)
  calc
    ribbon P a b = ∑ q ∈ Finset.Ico a b, (fiber P q).card :=
      Finset.sum_congr rfl fun q _ => fiber_partition P q
    _ = ∑ q ∈ Finset.Ico a b, (S.filter fun p => (p + 2).minFac = q).card := by
      simp only [S, fiber, Finset.filter_filter]
    _ = (S.filter fun p => (p + 2).minFac ∈ Finset.Ico a b).card :=
      Finset.sum_card_fiberwise_eq_card_filter S (Finset.Ico a b) (fun p => (p + 2).minFac)
    _ = _ := by
      congr 1
      ext p
      simp only [S, removed, Finset.mem_filter, Finset.mem_Ico, not_lt]
      exact ⟨fun ⟨⟨hp, hlen⟩, ha, hb⟩ => ⟨⟨hp, hlen, hb⟩, ha⟩,
        fun ⟨⟨hp, hlen, hb⟩, ha⟩ => ⟨⟨hp, hlen⟩, ha, hb⟩⟩

theorem solution : Goal := by
  intro P a b hab hP
  refine ⟨kept_partition P b (fun p hp => (hP p hp).2), ?_, ?_⟩
  · simp [ribbon_count]
  · have lower : removed P a = (removed P b).filter (fun p => (p + 2).minFac < a) := by
      ext p
      simp only [removed, Finset.mem_filter]
      exact ⟨fun ⟨hp, hlen, ha⟩ => ⟨⟨hp, hlen, ha.trans_le hab⟩, ha⟩,
        fun ⟨⟨hp, hlen, _⟩, ha⟩ => ⟨hp, hlen, ha⟩⟩
    rw [lower, ribbon_count]
    exact (Finset.card_filter_add_card_filter_not (s := removed P b)
      (fun p => (p + 2).minFac < a)).symm

#print axioms solution

end TwinPrimes.ChenSemiprimes.DisjointRemoval
