import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Arithmetic and pointwise consequences of the seven-band certificate.
Enumeration and the limiting mean are separate inputs, not axioms.

@domain ParityBarriers
@role seven-band-weight-budget
@status proved
@requires none
@provides budgets, margin, blend
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.SevenBands

theorem budgets :
    let a : ℝ := 1 / 16
    let s : ℝ := 4373 / 10000
    let y : ℝ := 4999 / 5000
    1 / 2 - (a + s) = 1 / 5000 ∧
    y - (2 * s + 2 * a) = 1 / 5000 ∧
    65 / 100 - 2 * a - 1 / 2 = 1 / 40 ∧
    1 - 65 / 100 - 4 * a = 1 / 10 ∧
    1 - 33 / 100 - 6 * a = 59 / 200 ∧
    1 - 33 / 100 - 8 * a = 17 / 100 := by
  norm_num

/-- A fixed margin valid once the exact independent mean is in this interval. -/
theorem margin {x μ : ℝ} (hmin : 159985 ≤ x) (hmax : x ≤ 1000318972)
    (lo : 503563091 ≤ μ) (hi : μ ≤ 503563094) :
    |1 - x / μ| ≤ 1 - 1 / 4000 := by
  have pos : 0 < μ := by linarith
  rw [abs_le]
  constructor
  · have h : x / μ ≤ 2 - 1 / 4000 := (div_le_iff₀ pos).mpr (by linarith)
    linarith
  · have h : 1 / 4000 ≤ x / μ := (le_div_iff₀ pos).mpr (by linarith)
    linarith

/-- Smoothing keeps the available distance from both endpoints. -/
theorem blend {x y t δ ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : |x| ≤ 1 - ε) (hy : |y| ≤ 1 - ε) (hd : |δ| ≤ ε) :
    let w := 1 - (t * x + (1 - t) * y) + δ
    0 ≤ w ∧ w ≤ 2 := by
  obtain ⟨lx, ux⟩ := abs_le.mp hx
  obtain ⟨ly, uy⟩ := abs_le.mp hy
  obtain ⟨ld, ud⟩ := abs_le.mp hd
  have h := sub_nonneg.mpr ht'
  dsimp
  constructor
  · linarith [mul_le_mul_of_nonneg_left ux ht, mul_le_mul_of_nonneg_left uy h]
  · linarith [mul_le_mul_of_nonneg_left lx ht, mul_le_mul_of_nonneg_left ly h]

#print axioms budgets
#print axioms margin
#print axioms blend

end TwinPrimes.ParityBarriers.SevenBands
