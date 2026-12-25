import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@provides: F, fraction, cube, cast_fraction, grid, partial_rounding
@combines-with: AffineCellCover, Corners

Exact volume of the sufficient cut for a partial cell with k = 4.
Coordinates are offsets in a unit cell. No sieve estimates enter. -/
noncomputable section
namespace KernelVolume
open MeasureTheory Set

private def tp (n : ℕ) (x : ℝ) : ℝ := if 0 < x then x^n else 0

private theorem tp_int (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (tp n) volume a b := by
  have h := (continuous_id.pow n).intervalIntegrable a b (μ := volume)
  apply intervalIntegrable_iff.mpr
  have heq : tp n = (Ioi (0 : ℝ)).indicator (id ^ n) := by
    funext x
    simp [tp, indicator]
  rw [heq]
  exact (intervalIntegrable_iff.mp h).indicator measurableSet_Ioi

private theorem tp_prim (n : ℕ) (t : ℝ) :
    (∫ x in (0 : ℝ)..t, tp n x) = max t 0 ^ (n + 1) / (n + 1 : ℝ) := by
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
    have h : (∫ x in (0 : ℝ)..t, tp n x) = ∫ x in (0 : ℝ)..t, x ^ n := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro x hx
      simp only [tp, hx.1, ↓reduceIte]
    rw [h, integral_pow]
    simp
  · rw [max_eq_right ht, intervalIntegral.integral_symm]
    have h : (∫ x in t..0, tp n x) = ∫ _ in t..0, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro x hx
      simp only [tp, not_lt.mpr hx.2.le, ↓reduceIte]
    rw [h]
    simp

private theorem slice (n : ℕ) (t c : ℝ) (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..1, tp n (t - c*x)) =
      c⁻¹ * (max t 0 ^ (n+1) / (n+1 : ℝ) - max (t-c) 0 ^ (n+1) / (n+1 : ℝ)) := by
  rw [intervalIntegral.integral_comp_sub_mul (tp n) hc t, mul_one, mul_zero, sub_zero,
    smul_eq_mul, ← intervalIntegral.integral_add_adjacent_intervals
      (tp_int n (t-c) 0) (tp_int n 0 t), intervalIntegral.integral_symm (b := t-c),
      tp_prim, tp_prim]
  ring

private theorem posPow (n : ℕ) (x : ℝ) :
    max x 0 ^ (n+1) = tp (n+1) x := by
  by_cases hx : 0 < x
  · simp [tp, hx, max_eq_left hx.le]
  · simp [tp, hx, max_eq_right (not_lt.mp hx)]

private theorem first (d : ℝ) :
    (∫ z in (0 : ℝ)..1, if 6*z < d then (1 : ℝ) else 0) =
      (max d 0 - max (d-6) 0) / 6 := by
  have h := slice 0 d 6 (by norm_num)
  simp only [tp, sub_pos, pow_zero, pow_one, Nat.cast_zero,
    zero_add, div_one] at h
  rw [h]
  ring

private theorem linear (d : ℝ) :
    (∫ x in (0 : ℝ)..1, max (d - 2*x) 0) =
      (max d 0 ^ 2 - max (d-2) 0 ^ 2) / 4 := by
  have h := slice 1 d 2 (by norm_num)
  simp only [← posPow 0, Nat.zero_add, pow_one, Nat.cast_one] at h
  rw [h]
  ring

private theorem quadratic (d : ℝ) :
    (∫ x in (0 : ℝ)..1, max (d - 2*x) 0 ^ 2) =
      (max d 0 ^ 3 - max (d-2) 0 ^ 3) / 6 := by
  have h := slice 2 d 2 (by norm_num)
  simp only [← posPow 1, Nat.cast_ofNat] at h
  rw [h]
  ring

private theorem lin_int (d : ℝ) :
    IntervalIntegrable (fun x => max (d-2*x) 0) volume 0 1 :=
  ((continuous_const.sub (continuous_const.mul continuous_id)).max
    continuous_const).intervalIntegrable _ _

private theorem sq_int (d : ℝ) :
    IntervalIntegrable (fun x => max (d-2*x) 0 ^ 2) volume 0 1 :=
  (((continuous_const.sub (continuous_const.mul continuous_id)).max
    continuous_const).pow 2).intervalIntegrable _ _

private def area (d : ℝ) :=
  ((max d 0 ^ 2 - max (d-2) 0 ^ 2) - (max (d-6) 0 ^ 2 - max (d-8) 0 ^ 2)) / 24

private theorem second (d : ℝ) :
    (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      if 6*z < d - 2*y then (1 : ℝ) else 0) = area d := by
  simp_rw [first, show ∀ y : ℝ, d - 2*y - 6 = (d-6) - 2*y from fun y => by ring]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (lin_int d) (lin_int (d-6)), linear, linear, show d-6-2 = d-8 by ring]
  unfold area
  ring

/-- All eight translated corners of the simplex, with equal shifts grouped. -/
def F (d : ℝ) :=
  max d 0 ^ 3 - 2 * max (d-2) 0 ^ 3 + max (d-4) 0 ^ 3 -
    max (d-6) 0 ^ 3 + 2 * max (d-8) 0 ^ 3 - max (d-10) 0 ^ 3

theorem cube (d : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      if 2*x + 2*y + 6*z < d then (1 : ℝ) else 0) = F d / 144 := by
  have cut : ∀ x y z : ℝ, 2*x + 2*y + 6*z < d ↔ 6*z < d - 2*x - 2*y := by
    intros
    constructor <;> intro <;> linarith
  simp_rw [cut, second, area, show ∀ x : ℝ, ∀ a : ℝ, d - 2*x - a = (d-a) - 2*x
    from fun x a => by ring]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((sq_int d).sub (sq_int (d-2)))
      ((sq_int (d-6)).sub (sq_int (d-8))),
    intervalIntegral.integral_sub (sq_int d) (sq_int (d-2)),
    intervalIntegral.integral_sub (sq_int (d-6)) (sq_int (d-8)),
    quadratic, quadratic, quadratic, quadratic,
    show d-2-2 = d-4 by ring, show d-6-2 = d-8 by ring, show d-8-2 = d-10 by ring]
  unfold F
  ring
#print axioms cube

/-- Mathematical integer semantics of checks/kernel.py, fraction(h). -/
def fraction (h : ℤ) : ℤ :=
  if h ≤ 0 then 0 else if h ≥ 10 then 144 else
    h^3 - 2*max (h-2) 0 ^ 3 + max (h-4) 0 ^ 3 -
      max (h-6) 0 ^ 3 + 2*max (h-8) 0 ^ 3

theorem cast_fraction (h : ℤ) : (fraction h : ℝ) = F h := by
  unfold fraction F
  split
  · rename_i h0
    have hh : (h : ℝ) ≤ 0 := by exact_mod_cast h0
    rw [max_eq_right hh, max_eq_right (show (h : ℝ) - 2 ≤ 0 by linarith),
      max_eq_right (show (h : ℝ) - 4 ≤ 0 by linarith),
      max_eq_right (show (h : ℝ) - 6 ≤ 0 by linarith),
      max_eq_right (show (h : ℝ) - 8 ≤ 0 by linarith),
      max_eq_right (show (h : ℝ) - 10 ≤ 0 by linarith)]
    norm_num
  · rename_i h0
    have hh : 0 < (h : ℝ) := by exact_mod_cast (not_le.mp h0)
    rw [max_eq_left hh.le]
    split
    · rename_i h10
      have hh10 : (10 : ℝ) ≤ h := by exact_mod_cast h10
      rw [max_eq_left (show (0 : ℝ) ≤ h - 2 by linarith),
        max_eq_left (show (0 : ℝ) ≤ h - 4 by linarith),
        max_eq_left (show (0 : ℝ) ≤ h - 6 by linarith),
        max_eq_left (show (0 : ℝ) ≤ h - 8 by linarith),
        max_eq_left (show (0 : ℝ) ≤ h - 10 by linarith)]
      push_cast
      ring
    · rename_i h10
      have hh10 : (h : ℝ) < 10 := by exact_mod_cast (not_le.mp h10)
      rw [max_eq_right (show (h : ℝ) - 10 ≤ 0 by linarith)]
      push_cast
      ring

/-- Sufficient test from a lower level L. The fourth free offset
does not occur in the cut. Equal-index ordering is handled elsewhere. -/
theorem grid (L i j r : ℤ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      if 2*((i+x)+(j+y)+3*(r+z)) < L then (1 : ℝ) else 0) =
      (fraction (L - 2*(i+j+3*r)) : ℝ) / 144 := by
  rw [cast_fraction]
  push_cast
  have cut : ∀ x y z : ℝ, 2*((i+x)+(j+y)+3*(r+z)) < L ↔
      2*x + 2*y + 6*z < L - 2*(i+j+3*(r : ℝ)) := by
    intros
    constructor <;> intro <;> linarith
  simp_rw [cut]
  exact cube _

#print axioms cast_fraction
#print axioms grid


/-- The extra floor used on a partial box loses strictly less than one
unit of the integer scale. This concerns the final rounding alone. -/
theorem partial_rounding (L i j r v : ℤ) :
    let q := v * fraction (L - 2*(i+j+3*r)) / 144
    let V := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      if 2*((i+x)+(j+y)+3*(r+z)) < L then (1 : ℝ) else 0
    (q : ℝ) ≤ v * V ∧ v * V < (q : ℝ) + 1 := by
  intro q V
  dsimp only [V]
  rw [grid]
  let p := fraction (L - 2*(i+j+3*r))
  have hi : q * 144 ≤ v * p ∧ v * p < (q+1) * 144 := by
    change v*p / 144 * 144 ≤ v*p ∧ v*p < (v*p / 144 + 1) * 144
    omega
  have hr : (q : ℝ) * 144 ≤ v * (p : ℝ) ∧ v * (p : ℝ) < ((q : ℝ)+1) * 144 := by
    exact_mod_cast hi
  rw [← mul_div_assoc]
  exact ⟨(le_div_iff₀ (by norm_num : (0 : ℝ) < 144)).2 hr.1,
    (div_lt_iff₀ (by norm_num : (0 : ℝ) < 144)).2 hr.2⟩

#print axioms partial_rounding
end KernelVolume

