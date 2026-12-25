import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: certificate
@status: unconditional
@requires: Mathlib.Analysis.SpecialFunctions.Log.Deriv, Mathlib.Data.Nat.Cast.Order.Field
@provides: term, logFloorSum, midX, level, kernelLower, log_floor_sum, ceil_bound, midpoint_guard, kernel_rounding
@combines-with: Slope, FixedCutoffBridge

The logarithm in checks/cutoff.py at scale 10^14.
The thirteenth term is isolated only for the proof of the error bound.
The integer routine uses exactly twelve terms.
-/
namespace Cutoff
open Finset

def term (x y i : ℕ) : ℕ :=
  2 * 100000000000000 * (x-y)^(2*i+1) / ((2*i+1) * (x+y)^(2*i+1))

def logFloorSum (x y : ℕ) : ℕ := ∑ i ∈ range 12, term x y i

private theorem floor_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, le_of_lt ?_⟩
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hb), mul_comm]
  exact_mod_cast Nat.lt_mul_div_succ a hb

private theorem floor_term (x y i : ℕ) (hy : 0 < y) (hx : y ≤ x)
    (w : ℝ) (hw : w = ((x : ℝ) - y) / (x + (y : ℝ))) :
    (term x y i : ℝ) ≤ 200000000000000 * (w^(2*i+1) / (2*(i : ℝ)+1)) ∧
    200000000000000 * (w^(2*i+1) / (2*(i : ℝ)+1)) ≤ (term x y i : ℝ) + 1 := by
  let a := 2 * 100000000000000 * (x-y)^(2*i+1)
  let b := (2*i+1) * (x+y)^(2*i+1)
  have hb : 0 < b := by unfold b; positivity
  have h := floor_bounds a b hb
  have he : (a : ℝ) / b = 200000000000000 * (w^(2*i+1) / (2*(i : ℝ)+1)) := by
    unfold a b
    rw [hw, div_pow]
    push_cast [Nat.cast_sub hx]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he] at h
  exact h

private theorem scaled_tail (w : ℝ) (h0 : 0 ≤ w) (hb : w ≤ 3/11) :
    200000000000000 * (w^25 / 25 + w^27 / (1 - w^2)) < 1 := by
  have h2 := pow_le_pow_left₀ h0 hb 2
  have hden : 0 < 1 - (3/11 : ℝ)^2 := by norm_num
  have ha := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hb 25) (show (0:ℝ) ≤ 25 by norm_num)
  have hc : w^27 / (1 - w^2) ≤ (3/11 : ℝ)^27 / (1 - (3/11 : ℝ)^2) :=
    div_le_div₀ (by norm_num) (pow_le_pow_left₀ h0 hb 27) hden (sub_le_sub_left h2 1)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add ha hc) (by norm_num)) ?_
  norm_num

/-- The guarded Python routine bounds the scaled real logarithm from both sides. -/
theorem log_floor_sum (x y : ℕ) (hy : 0 < y) (hx : y ≤ x)
    (hr : 11 * (x-y) ≤ 3 * (x+y)) :
    (logFloorSum x y : ℝ) ≤ 100000000000000 * Real.log ((x : ℝ) / y) ∧
    100000000000000 * Real.log ((x : ℝ) / y) < (logFloorSum x y : ℝ) + 13 := by
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy
  have hx' : (y : ℝ) ≤ x := Nat.cast_le.mpr hx
  have hr' : 11 * ((x : ℝ) - y) ≤ 3 * ((x : ℝ) + y) := by
    rw [← Nat.cast_sub hx]
    exact_mod_cast hr
  let w := ((x : ℝ) - y) / (x + (y : ℝ))
  have hs : 0 < (x : ℝ) + y := by positivity
  have h0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx') hs.le
  have hb : w ≤ 3/11 := (div_le_iff₀ hs).mpr (by linarith)
  have h1 : w < 1 := by linarith
  have he : (1+w)/(1-w) = (x : ℝ)/y := by
    rw [div_eq_iff (by linarith : 1 - w ≠ 0)]
    unfold w
    field_simp
    ring
  let f (i : ℕ) := w^(2*i+1) / (2*(i : ℝ)+1)
  have hlo : (logFloorSum x y : ℝ) ≤ 200000000000000 * (∑ i ∈ range 12, f i) := by
    unfold logFloorSum
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (floor_term x y i hy hx w rfl).1
  have hhi : 200000000000000 * (∑ i ∈ range 12, f i) ≤ (logFloorSum x y : ℝ) + 12 := by
    unfold logFloorSum
    rw [Nat.cast_sum, Finset.mul_sum]
    have h := Finset.sum_le_sum (s := range 12) fun i _ => (floor_term x y i hy hx w rfl).2
    simpa [f, Finset.sum_add_distrib] using h
  have hl := Real.sum_range_le_log_div h0 h1 12
  have hu := Real.log_div_le_sum_range_add h0 h1 13
  rw [he] at hl hu
  change (∑ i ∈ range 12, f i) ≤ _ at hl
  change _ ≤ (∑ i ∈ range (12+1), f i) + w^27 / (1 - w^2) at hu
  rw [Finset.sum_range_succ, show f 12 = w^25 / 25 by norm_num [f]] at hu
  constructor
  · linarith only [hlo, hl]
  · linarith only [hhi, hu, scaled_tail w h0 hb]

theorem ceil_bound (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (((a+b-1) / b : ℕ) : ℝ) := by
  have h := Nat.lt_mul_div_succ (a+b-1) hb
  rw [Nat.mul_add, Nat.mul_one] at h
  have hn : a ≤ b * ((a+b-1)/b) := by omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb), mul_comm]
  exact_mod_cast hn

def midX (i : ℕ) : ℕ := 20000 + 2*i + 1

/-- The logarithm guard holds at every midpoint used by integral_upper. -/
theorem midpoint_guard (i : ℕ) (hi : i < 7500) :
    20000 ≤ midX i ∧ 11 * (midX i - 20000) ≤ 3 * (midX i + 20000) := by
  unfold midX
  omega

def level (i : ℕ) : ℕ :=
  if i ≤ 2000 then 12000 - 2*i else if i ≤ 2500 then 10000 - i else 20000 - 5*i

def kernelLower (i : ℕ) : ℕ := 40000 * logFloorSum (level i - 3200) 3200 / level i

/-- The guarded call and floor in kernel_lower are valid through the final right endpoint. -/
theorem kernel_rounding (i : ℕ) (hlo : 1600 ≤ i) (hhi : i ≤ 2580) :
    (kernelLower i : ℝ) ≤
      40000 * (100000000000000 * Real.log (((level i : ℝ) - 3200) / 3200)) / level i := by
  have hr : 7100 ≤ level i ∧ level i ≤ 8800 := by
    unfold level
    split_ifs <;> omega
  have hl := (log_floor_sum (level i - 3200) 3200 (by decide) (by omega) (by omega)).1
  rw [Nat.cast_sub (show 3200 ≤ level i by omega)] at hl
  norm_num only [Nat.cast_ofNat] at hl
  unfold kernelLower
  refine le_trans Nat.cast_div_le ?_
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity)

#print axioms log_floor_sum
#print axioms midpoint_guard
#print axioms ceil_bound
#print axioms kernel_rounding
end Cutoff
