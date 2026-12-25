import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pair Strict Kernel

Identity for the strict indicator kernel `K F t = F t - 1_{0 < t}` under the
reflection symmetry `F (-t) = 1 - F t`, showing that strictness leaves `1 / 2`
at the origin.

@domain GapInteriors
@role lemma
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Tactic.Ring, Mathlib.Tactic.NormNum, Mathlib.Algebra.BigOperators.Group.Finset.Basic
@provides K, pair_strict_kernel
@combines-with TwinPrimes.GapInteriors.GapInteriorUniform, TwinPrimes.GapInteriors.EmptyGridBlock
-/

namespace TwinPrimes.GapInteriors.PairStrictKernel

noncomputable def K (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F t - (if 0 < t then 1 else 0)

/-- In the coordinate `(H - p) / w` with `w` positive, a point left of `H`
has argument `t` and a point right of `H` has argument `-t`. -/
theorem pair_strict_kernel (F : ℝ → ℝ) (hF : ∀ t : ℝ, F (-t) = 1 - F t)
    (D : Finset ℝ) (hD : ∀ t ∈ D, 0 < t)
    (left right : ℝ → ℕ) (c : ℕ) :
    (c : ℝ) * K F 0 +
      (∑ t ∈ D, ((left t : ℝ) * K F t + (right t : ℝ) * K F (-t))) =
    (c : ℝ) / 2 +
      ∑ t ∈ D.filter (fun t => right t ≠ left t),
        ((right t : ℝ) - (left t : ℝ)) * (1 - F t) := by
  have center : K F 0 = 1 / 2 := by
    have hz := hF 0
    rw [neg_zero] at hz
    rw [K, ite_eq_right (lt_irrefl _), sub_zero, eq_div_iff two_ne_zero, mul_two]
    exact eq_sub_iff_add_eq.mp hz
  rw [center, ← mul_div_assoc, mul_one]
  apply congrArg ((c : ℝ) / 2 + ·)
  rw [Finset.sum_filter_of_ne]
  · refine Finset.sum_congr rfl ?_
    intro t ht
    have h := hD t ht
    rw [K, K, ite_eq_left h, ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le)), hF t, sub_zero]
    ring
  · intro t _ hne heq
    exact hne (by simp [heq])

-- Strictness leaves half a unit at the origin.
example (F : ℝ → ℝ) (hF : ∀ t : ℝ, F (-t) = 1 - F t) : K F 0 = 1 / 2 := by
  simpa using pair_strict_kernel F hF ∅ (by simp) (fun _ => 0) (fun _ => 0) 1

-- A single point on the right refutes unconditional cancellation
-- even when the profile satisfies the reflection identity.
example : ∃ F : ℝ → ℝ, (∀ t : ℝ, F (-t) = 1 - F t) ∧
    (∑ t ∈ ({1} : Finset ℝ), ((0 : ℝ) * K F t + 1 * K F (-t))) ≠ 0 := by
  refine ⟨fun _ => 1 / 2, fun _ => ?_, ?_⟩
  · norm_num
  · norm_num [K]

#print axioms pair_strict_kernel

end TwinPrimes.GapInteriors.PairStrictKernel
