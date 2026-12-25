import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Data.Nat.Prime.Basic, Mathlib.Order.Interval.Finset.Nat, Mathlib.Data.Finset.Sigma, Mathlib.Algebra.BigOperators.Intervals, Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@provides: fiber, allPairs, pairs, exceptional, fiber_bound, step, telescope, allPairs_bound, pairs_bound, exceptional_bound
@combines-with: SignedWindowIdentity, DyadicWindowing
-/

open Finset
namespace TwinSquares

/-! Finite repeated-prime error in Proof.md, §§2–4.
The prime being shifted is p. Its translate p+2 need not be prime.
All divisions below are natural-number divisions. -/

/-- The fibre for one possible repeated prime q. -/
def fiber (N q : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun p => q.Prime ∧ q ^ 2 ∣ p + 2

/-- Witnesses for all shifted integers m=p+2, without a prime test on p. -/
def allPairs (N Z : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ico Z (N + 3)).sigma (fiber N)

/-- Count a prime p once for each eligible repeated prime q. -/
def pairs (N Z : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (allPairs N Z).filter fun w => w.snd.Prime

/-- Count each exceptional prime p just once. -/
def exceptional (N Z : ℕ) : Finset ℕ :=
  (pairs N Z).image Sigma.snd

theorem mem_allPairs {N Z p q : ℕ} :
    (⟨q, p⟩ : Σ _ : ℕ, ℕ) ∈ allPairs N Z ↔
      p ≤ N ∧ Z ≤ q ∧ q.Prime ∧ q ^ 2 ∣ p + 2 := by
  simp only [allPairs, mem_sigma, mem_Ico, fiber, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨hz, _⟩, hp, hq, hd⟩
    exact ⟨by omega, hz, hq, hd⟩
  · rintro ⟨hp, hz, hq, hd⟩
    have h := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans
      (Nat.le_of_dvd (by omega) hd)
    exact ⟨⟨hz, by omega⟩, by omega, hq, hd⟩

theorem mem_pairs {N Z p q : ℕ} :
    (⟨q, p⟩ : Σ _ : ℕ, ℕ) ∈ pairs N Z ↔
      p ≤ N ∧ p.Prime ∧ Z ≤ q ∧ q.Prime ∧ q ^ 2 ∣ p + 2 := by
  rw [pairs, mem_filter, mem_allPairs]
  exact ⟨fun ⟨⟨h, r⟩, hp⟩ => ⟨h, hp, r⟩, fun ⟨h, hp, r⟩ => ⟨⟨h, r⟩, hp⟩⟩

theorem mem_exceptional {N Z p : ℕ} :
    p ∈ exceptional N Z ↔
      p ≤ N ∧ p.Prime ∧ ∃ q : ℕ, Z ≤ q ∧ q.Prime ∧ q ^ 2 ∣ p + 2 := by
  rw [exceptional, mem_image]
  constructor
  · rintro ⟨⟨q, r⟩, h, rfl⟩
    obtain ⟨hr, hr', rest⟩ := mem_pairs.mp h
    exact ⟨hr, hr', q, rest⟩
  · rintro ⟨hp, hp', q, rest⟩
    exact ⟨⟨q, p⟩, mem_pairs.mpr ⟨hp, hp', rest⟩, rfl⟩

/-- Map p to the positive quotient (p+2)/q². -/
theorem fiber_bound (N q : ℕ) :
    (fiber N q).card ≤ (N + 2) / q ^ 2 := by
  have aux : (fiber N q).card ≤ (Icc 1 ((N + 2) / q ^ 2)).card := by
    refine card_le_card_of_injOn (fun p => (p + 2) / q ^ 2) ?_ ?_
    · intro p hp
      obtain ⟨hr, hq, hd⟩ := mem_filter.mp hp
      have hn := mem_range.mp hr
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd)
        (by rw [sq]; exact Nat.mul_pos hq.pos hq.pos), Nat.div_le_div_right (by omega)⟩
    · intro p hp r hr heq
      have hd := (mem_filter.mp hp).2.2
      have hd' := (mem_filter.mp hr).2.2
      have h := congrArg (fun t : ℕ => t * q ^ 2) heq
      dsimp only at h
      rw [Nat.div_mul_cancel hd, Nat.div_mul_cancel hd'] at h
      exact Nat.add_right_cancel h
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using aux

/-- One step of the telescoping bound, with floors retained. -/
theorem step (M q : ℕ) (hq : 2 ≤ q) :
    M / q ^ 2 + M / q ≤ M / (q - 1) := by
  have h : M / q ^ 2 * q ≤ M / q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    rw [Nat.mul_assoc, ← sq]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le (by omega : 0 < q - 1)).mpr
  calc
    _ = M / q ^ 2 * (q - 1) + M / q * (q - 1) := Nat.add_mul _ _ _
    _ ≤ M / q + M / q * (q - 1) :=
      Nat.add_le_add_right ((Nat.mul_le_mul_left _ (Nat.sub_le q 1)).trans h) _
    _ = M / q * q := by
      rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    _ ≤ M := Nat.div_mul_le_self _ _

theorem telescope (N Z U : ℕ) (hz : 2 ≤ Z) (hu : Z ≤ U) :
    (∑ q ∈ Ico Z U, (fiber N q).card) + (N + 2) / (U - 1) ≤
      (N + 2) / (Z - 1) := by
  induction U, hu using Nat.le_induction with
  | base => simp
  | succ U hu ih =>
    rw [sum_Ico_succ_top hu, Nat.add_sub_cancel, Nat.add_assoc]
    have h := (Nat.add_le_add_right (fiber_bound N U) ((N + 2) / U)).trans
      (step (N + 2) U (hz.trans hu))
    exact (Nat.add_le_add_left h _).trans ih

/-- Uniform estimate including all witnesses, even when Z > N+2. -/
theorem allPairs_bound (N Z : ℕ) (hz : 2 ≤ Z) :
    (allPairs N Z).card ≤ (N + 2) / (Z - 1) := by
  rw [allPairs, card_sigma]
  by_cases hu : Z ≤ N + 3
  · exact (Nat.le_add_right _ _).trans (telescope N Z (N + 3) hz hu)
  · simp [Ico_eq_empty_of_le (le_of_not_ge hu)]

theorem pairs_bound (N Z : ℕ) (hz : 2 ≤ Z) :
    (pairs N Z).card ≤ (N + 2) / (Z - 1) :=
  (card_filter_le _ _).trans (allPairs_bound N Z hz)

theorem exceptional_bound (N Z : ℕ) (hz : 2 ≤ Z) :
    (exceptional N Z).card ≤ (N + 2) / (Z - 1) :=
  card_image_le.trans (pairs_bound N Z hz)

#print axioms TwinSquares.mem_allPairs
#print axioms TwinSquares.allPairs_bound
#print axioms TwinSquares.mem_pairs
#print axioms TwinSquares.mem_exceptional
#print axioms TwinSquares.pairs_bound
#print axioms TwinSquares.exceptional_bound

end TwinSquares

