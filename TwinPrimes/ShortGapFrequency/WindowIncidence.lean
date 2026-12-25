import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Window Incidence Lower Bound for Short Gaps

Pure combinatorial window-incidence bound (`sum_good_le_tail_add_windows`,
`sub_le_windows`) isolating windows with `0 < G w` and `T w < k + u`.

@domain ShortGapFrequency
@role window-incidence-combinatorics
@status proved
@requires none
@provides sum_good_le_tail_add_windows, sub_le_windows
@combines-with SmallGapTransfer, Freq47Core
-/

open scoped BigOperators

namespace PrimeC

theorem sum_good_le_tail_add_windows {ι : Type*} (s : Finset ι)
    (T G : ι → ℕ) (k u : ℕ) (hu : 0 < u)
    (hG : ∀ w ∈ s, G w ≤ Nat.choose (T w) k) :
    (∑ w ∈ s, G w) ≤
      (∑ w ∈ s.filter (fun w => k + u ≤ T w), G w) +
        Nat.choose (k + u - 1) k *
          (s.filter (fun w => 0 < G w ∧ T w < k + u)).card := by
  have hcut : (k + u - 1).succ = k + u := by omega
  calc
    _ ≤ (∑ w ∈ s.filter (fun w => k + u ≤ T w), G w) +
        ∑ _w ∈ s.filter (fun w => 0 < G w ∧ T w < k + u), Nat.choose (k + u - 1) k := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w hw => ?_
      by_cases ht : k + u ≤ T w
      · simp [ht, Nat.not_lt_of_ge ht]
      · have hlt := Nat.lt_of_not_ge ht
        by_cases hg : 0 < G w
        · simp only [ht, hlt, hg, and_self, ite_false, ite_true, zero_add]
          apply (hG w hw).trans
          exact Nat.choose_le_choose k (Nat.le_of_lt_succ (by rw [hcut]; exact hlt))
        · simp [Nat.eq_zero_of_not_pos hg]
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

theorem sub_le_windows {ι : Type*} (s : Finset ι)
    (T G : ι → ℕ) (k u A B : ℕ) (hu : 0 < u)
    (hG : ∀ w ∈ s, G w ≤ Nat.choose (T w) k)
    (hA : A ≤ ∑ w ∈ s, G w)
    (hB : (∑ w ∈ s.filter (fun w => k + u ≤ T w), G w) ≤ B) :
    A - B ≤ Nat.choose (k + u - 1) k *
      (s.filter (fun w => 0 < G w ∧ T w < k + u)).card := by
  have h := sum_good_le_tail_add_windows s T G k u hu hG
  omega

end PrimeC

#print axioms PrimeC.sum_good_le_tail_add_windows
#print axioms PrimeC.sub_le_windows
