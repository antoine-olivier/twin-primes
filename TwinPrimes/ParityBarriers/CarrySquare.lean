import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short-product carry square rigidity

Integer algebraic core from the `h1-2` campaign: if `(1 + B * u) * (1 + B * v) = 1 + σ * B^2 * t`
with `B ≥ 2`, `u, v ≠ 0`, `σ ∈ {1, -1}`, and `0 < t < B - 2`, then necessarily
`σ = -1`, `v = -u`, and `t = u^2`.

Scope: exact integer identity and inequality; primality and order tests are separate.

@domain ParityBarriers
@role carry-square-rigidity
@status proved
@requires none
@provides carry_bound, square_of_short_product, witness_boundary_B54
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.CarrySquare

private theorem abs_one_le {u : ℤ} (h : u ≠ 0) : 1 ≤ |u| := by
  rcases le_total 0 u with h₁ | h₁
  · rw [abs_of_nonneg h₁]
    omega
  · rw [abs_of_nonpos h₁]
    omega

theorem carry_bound {B u v r : ℤ}
    (hB : 2 ≤ B) (hu : u ≠ 0) (hv : v ≠ 0) (hr : r ≠ 0)
    (hs : u + v = B * r) : B - 2 ≤ |r + u * v| := by
  have ha := mul_nonneg (sub_nonneg.mpr (abs_one_le hu))
                        (sub_nonneg.mpr (abs_one_le hv))
  have hb := mul_nonneg (show 0 ≤ B - 1 by omega)
                        (sub_nonneg.mpr (abs_one_le hr))
  have hc := abs_add_le u v
  rw [hs, abs_mul, abs_of_nonneg (show 0 ≤ B by omega)] at hc
  have hd := abs_add_le (r + u * v) (-r)
  rw [show r + u * v + -r = u * v by ring, abs_neg, abs_mul] at hd
  nlinarith only [ha, hb, hc, hd]

theorem square_of_short_product {B u v t σ : ℤ}
    (hB : 2 ≤ B) (hu : u ≠ 0) (hv : v ≠ 0)
    (ht : 0 < t) (hshort : t < B - 2) (hs : σ = 1 ∨ σ = -1)
    (hprod : (1 + B * u) * (1 + B * v) = 1 + σ * B ^ 2 * t) :
    σ = -1 ∧ v = -u ∧ t = u ^ 2 := by
  let r := σ * t - u * v
  have he : u + v = B * r := by
    apply mul_left_cancel₀ (show B ≠ 0 by omega)
    dsimp [r]
    linear_combination hprod
  have hab : |r + u * v| = t := by
    change |σ * t - u * v + u * v| = t
    rw [sub_add_cancel, abs_mul, abs_of_pos ht]
    rcases hs with h | h <;> simp [h]
  have hr : r = 0 := by
    by_contra hn
    have := carry_bound hB hu hv hn he
    omega
  rw [hr, mul_zero] at he
  have hvu : v = -u := by omega
  have hst : σ * t = -(u ^ 2) := by
    dsimp [r] at hr
    rw [hvu] at hr
    linear_combination hr
  rcases hs with h | h
  · rw [h, one_mul] at hst
    have := sq_nonneg u
    omega
  · rw [h, neg_one_mul] at hst
    exact ⟨h, hvu, by omega⟩

theorem witness_boundary_B54 :
    (1 + (54 : ℤ) * (-1)) * (1 + 54 * (-53)) = 1 + 54 ^ 2 * 52 := by
  norm_num

#print axioms carry_bound
#print axioms square_of_short_product
#print axioms witness_boundary_B54

end TwinPrimes.ParityBarriers.CarrySquare
