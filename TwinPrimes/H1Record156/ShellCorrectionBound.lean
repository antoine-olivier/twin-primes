import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# H1 = 2 (Record 156): Shell Correction Bound (Section 16, Step 1)

Formalizes Section 16 Step 1 (Equations (16.1), (16.2), (16.3), (16.4)) of
Jihao Liu (`liuxiv:2612.0029v6`, pp. 204–205):

1. **Triangle inequality for `‖√d EZ‖²` (Equation (16.2))**:
   `sq_le_sq_add_sqrt_of_triangle` lifts `z ≤ u + c`, `u ^ 2 ≤ A`, `c ^ 2 ≤ B * mC`
   to `z ^ 2 ≤ (Real.sqrt A + Real.sqrt (B * mC)) ^ 2`, and `shell_sum_mono`
   gives monotonicity of nonnegative-weight shell sums `∑ l ∈ S, d l * I l`.
2. **Exact numerical bound (Equation (16.1))**:
   `eq_16_1_numeric` proves `(Real.sqrt A_bound + Real.sqrt (B_bound * mC_bound)) ^ 2 ≤ loss16_1`
   via the exact rational algebraic reduction `4 * A * C ≤ (L - A - C) ^ 2` with
   `Real.sqrt_le_iff` and `norm_num` (zero floating-point approximation).
3. **Combined bound**: `eq_16_1_bound` derives `z ^ 2 ≤ loss16_1` under `mC ≤ mC_bound`.

@domain H1Record156
@role shell-correction-bound
@status proved
@requires none
@provides A_bound, B_bound, mC_bound, loss16_1, sq_le_sq_add_sqrt_of_triangle, shell_sum_mono, eq_16_1_numeric, eq_16_1_bound
@combines-with none
-/

namespace TwinPrimes.H1Record156

noncomputable section

/-- Equation (16.3) bound `A = 133000692806734 / 10 ^ 18`. -/
def A_bound : ℝ := 133000692806734 / 10 ^ 18

/-- Equation (16.4) bound `B = 12167617920776337 / 10 ^ 18`. -/
def B_bound : ℝ := 12167617920776337 / 10 ^ 18

/-- Proposition 13.15 bound `mC = 97232 / 10 ^ 11` (shell copy). -/
def mC_shell_bound : ℝ := 97232 / 10 ^ 11

/-- Equation (16.1) total loss bound `135521313791279 / 10 ^ 18`. -/
def loss16_1 : ℝ := 135521313791279 / 10 ^ 18

/-- Triangle inequality step for `‖√d EZ‖²` (Equation (16.2)). -/
theorem sq_le_sq_add_sqrt_of_triangle (z u c A B mC : ℝ)
    (hz : 0 ≤ z) (_hA : 0 ≤ A) (_hB : 0 ≤ B) (_hmC : 0 ≤ mC)
    (htri : z ≤ u + c) (hu : u ^ 2 ≤ A) (hc : c ^ 2 ≤ B * mC) :
    z ^ 2 ≤ (Real.sqrt A + Real.sqrt (B * mC)) ^ 2 := by
  have hu_le : u ≤ Real.sqrt A := Real.le_sqrt_of_sq_le hu
  have hc_le : c ≤ Real.sqrt (B * mC) := Real.le_sqrt_of_sq_le hc
  have hz_le : z ≤ Real.sqrt A + Real.sqrt (B * mC) := htri.trans (add_le_add hu_le hc_le)
  exact pow_le_pow_left₀ hz hz_le 2

/-- Shell sum monotonicity under nonnegative weights `d l ≥ 0`. -/
theorem shell_sum_mono {ι : Type*} (S : Finset ι) (d I U : ι → ℝ)
    (hd : ∀ l ∈ S, 0 ≤ d l) (hIU : ∀ l ∈ S, I l ≤ U l) :
    ∑ l ∈ S, d l * I l ≤ ∑ l ∈ S, d l * U l :=
  Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hIU l hl) (hd l hl)

/-- Exact numerical verification of Equation (16.1) via rational squaring. -/
theorem eq_16_1_numeric :
    (Real.sqrt A_bound + Real.sqrt (B_bound * mC_shell_bound)) ^ 2 ≤ loss16_1 := by
  have hA : 0 ≤ A_bound := by norm_num [A_bound]
  have hC : 0 ≤ B_bound * mC_shell_bound := by norm_num [B_bound, mC_shell_bound]
  have hsqrt :
      Real.sqrt (A_bound * (B_bound * mC_shell_bound)) ≤
        (loss16_1 - A_bound - B_bound * mC_shell_bound) / 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num [A_bound, B_bound, mC_shell_bound, loss16_1]
  calc
    (Real.sqrt A_bound + Real.sqrt (B_bound * mC_shell_bound)) ^ 2
        = (Real.sqrt A_bound) ^ 2 + 2 * (Real.sqrt A_bound * Real.sqrt (B_bound * mC_shell_bound)) +
            (Real.sqrt (B_bound * mC_shell_bound)) ^ 2 := by ring
    _ = A_bound + 2 * Real.sqrt (A_bound * (B_bound * mC_shell_bound)) + B_bound * mC_shell_bound := by
          rw [Real.sq_sqrt hA, Real.sq_sqrt hC, ← Real.sqrt_mul hA]
    _ ≤ A_bound + 2 * ((loss16_1 - A_bound - B_bound * mC_shell_bound) / 2) + B_bound * mC_shell_bound := by
          linarith [hsqrt]
    _ = loss16_1 := by ring

/-- Combined Section 16 Step 1 bound (Equations (16.1)–(16.4)). -/
theorem eq_16_1_bound (z u c mC : ℝ)
    (hz : 0 ≤ z) (htri : z ≤ u + c)
    (hu : u ^ 2 ≤ A_bound) (hc : c ^ 2 ≤ B_bound * mC)
    (_hmC0 : 0 ≤ mC) (hmC : mC ≤ 97232 / 10 ^ 11) :
    z ^ 2 ≤ loss16_1 := by
  have hA : 0 ≤ A_bound := by norm_num [A_bound]
  have hB : 0 ≤ B_bound := by norm_num [B_bound]
  have hmC_bound : 0 ≤ mC_shell_bound := by norm_num [mC_shell_bound]
  have hc' : c ^ 2 ≤ B_bound * mC_shell_bound :=
    hc.trans (mul_le_mul_of_nonneg_left hmC hB)
  exact (sq_le_sq_add_sqrt_of_triangle z u c A_bound B_bound mC_shell_bound
    hz hA hB hmC_bound htri hu hc').trans eq_16_1_numeric

end

#print axioms eq_16_1_bound

end TwinPrimes.H1Record156
