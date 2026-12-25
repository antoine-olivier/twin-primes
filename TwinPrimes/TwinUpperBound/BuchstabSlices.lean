import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card

/-!
@domain: TwinUpperBound
@role: theorem
@status: unconditional
@requires: Mathlib.Data.Nat.Prime.Basic, Mathlib.Algebra.BigOperators.Intervals, Mathlib.Data.Finset.Card
@provides: Rough, sift, slice, mem_sift, rough_div, mem_slice, separated, slices_disjoint, step, buchstab
@combines-with: DyadicWindowing, DelayScanMonotone, SignedWindowIdentity
-/

namespace TwinPrimes.TwinUpperBound.BuchstabSlices
open Finset
open scoped BigOperators

noncomputable section
open scoped Classical

def Rough (z m : ℕ) : Prop := ∀ p : ℕ, p.Prime → p < z → ¬ p ∣ m

/-- The window is open at both ends. M is the product of previous marks. -/
def sift (X M z : ℕ) : Finset ℕ :=
  (range X).filter fun n => n.Prime ∧ X < 2*n ∧ n+2 < X ∧ M ∣ n+2 ∧ Rough z ((n+2)/M)

def slice (X M q : ℕ) : Finset ℕ :=
  if q.Prime then sift X (M*q) q else ∅

theorem mem_sift {X M z n : ℕ} :
    n ∈ sift X M z ↔ n.Prime ∧ X < 2*n ∧ n+2 < X ∧ M ∣ n+2 ∧ Rough z ((n+2)/M) := by
  rw [sift, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨by have := h.2.2.1; omega, h⟩⟩

theorem rough_div {q m : ℕ} (hq : q.Prime) (hd : q ∣ m) :
    Rough q (m/q) ↔ Rough q m := by
  constructor
  · intro h p hp hl hpm
    rw [← Nat.mul_div_cancel' hd] at hpm
    rcases hp.dvd_mul.mp hpm with h' | h'
    · rcases hq.eq_one_or_self_of_dvd p h' with e | e
      · exact hp.ne_one e
      · omega
    · exact h p hp hl h'
  · intro h p hp hl hpm
    apply h p hp hl
    rw [← Nat.mul_div_cancel' hd]
    exact dvd_mul_of_dvd_right hpm _

theorem mem_slice {X M q n : ℕ} :
    n ∈ slice X M q ↔ n ∈ sift X M q ∧ q.Prime ∧ q ∣ (n+2)/M := by
  by_cases hq : q.Prime
  · rw [slice, ite_eq_left hq, mem_sift, mem_sift, ← Nat.div_div_eq_div_mul]
    constructor
    · rintro ⟨hp, hl, hu, hd, hr⟩
      have hm := dvd_trans (Nat.dvd_mul_right M q) hd
      have h := (Nat.dvd_div_iff_mul_dvd hm).mpr hd
      exact ⟨⟨hp,hl,hu,hm,(rough_div hq h).mp hr⟩,hq,h⟩
    · rintro ⟨⟨hp,hl,hu,hm,hr⟩,_,h⟩
      exact ⟨hp,hl,hu,(Nat.dvd_div_iff_mul_dvd hm).mp h,(rough_div hq h).mpr hr⟩
  · simp [slice,hq]

theorem separated {X M q z : ℕ} (h : q < z) :
    Disjoint (sift X M z) (slice X M q) := by
  apply disjoint_left.mpr
  intro n hn hs
  obtain ⟨_,hp,hd⟩ := mem_slice.mp hs
  exact (mem_sift.mp hn).2.2.2.2 q hp h hd

theorem slices_disjoint {X M q r : ℕ} (h : q ≠ r) :
    Disjoint (slice X M q) (slice X M r) := by
  apply disjoint_left.mpr
  intro n hn hs
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact disjoint_left.mp (separated h') (mem_slice.mp hs).1 hn
  · exact disjoint_left.mp (separated h') (mem_slice.mp hn).1 hs

theorem step (X M q : ℕ) :
    sift X M q = sift X M (q+1) ∪ slice X M q := by
  ext n
  rw [mem_union, mem_slice, mem_sift, mem_sift]
  constructor
  · intro hn
    by_cases h : q.Prime ∧ q ∣ (n+2)/M
    · exact Or.inr ⟨hn,h⟩
    · obtain ⟨hp,hl,hu,hm,hr⟩ := hn
      refine Or.inl ⟨hp,hl,hu,hm,?_⟩
      intro p hpr hlt hd
      by_cases he : p = q
      · subst p
        exact h ⟨hpr,hd⟩
      · exact hr p hpr (by omega) hd
  · rintro (⟨hp,hl,hu,hm,hr⟩ | h)
    · exact ⟨hp,hl,hu,hm,fun p hpr hlt => hr p hpr (by omega)⟩
    · exact h.1

theorem buchstab (X M : ℕ) {a b : ℕ} (h : a ≤ b) :
    (sift X M a).card = (sift X M b).card + ∑ q ∈ Ico a b, (slice X M q).card := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hs := congrArg Finset.card (step X M b)
    rw [card_union_of_disjoint (separated (Nat.lt_succ_self b))] at hs
    rw [sum_Ico_succ_top hab, ih, hs, Nat.add_assoc, Nat.add_comm (slice X M b).card]

end
#print axioms buchstab
#print axioms slices_disjoint
end TwinPrimes.TwinUpperBound.BuchstabSlices

