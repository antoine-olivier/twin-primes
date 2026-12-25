import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Multi-dimensional Limit Points L_d of Consecutive Normalized Prime Gaps

Formal Lean 4 verification of the algebraic and pointwise inequalities supporting
`research/archive-2026-12/2026-12-25-ld-multidim-limit-points.md`:
1. `outer_block_quadratic_ineq`: pointwise Paley-Zygmund bound for `t : ℕ` and `γ > 0`,
   `(2*γ - 1)/γ^2 * t - (2/γ^2) * choose t 2 ≤ 1_{t ≥ 1}`.
2. `inner_block_linear_quad_ineq`: pointwise bound for `t : ℕ` and `d ≥ 1`,
   `t - d * choose t 2 ≤ 1_{t ≥ 1} - (d - 1) * 1_{t ≥ 2}`.
3. `pigeonhole_consecutive_singletons`: arithmetic step `A - 2 ≤ b + (b + 1) * (d - 2)`
   implies `A - (d - 1) * b ≤ d` (the run-partition inequality `hpart` is proved on paper).
4. `asymmetric_block_threshold`: for `d ≥ 1`, `C > 0`, and `m > 2 * d^2 * C - 4 * d + 2`,
   `2 / C + (m - 2) / (2 * d * C) > d`, with `d2_pure_bv_m27` (`C=4, m=27`) and
   `d2_merikoski_m26` (`C=3.99, m=26`).
5. `integral_geometry_density_bound`: algebraic step `1 ≤ (K_max / T_pow_d) * vol_L`
   implies `d_fact / K_max ≤ vol_L / (T_pow_d / d_fact)` (the union bound is proved on paper).
6. `j2_factorization_bound`: final algebraic step of Lemma 1 from its four bounds
   `hJ2`, `hIK_lo`, `hIK_hi`, `hJ1_lo` (proved on paper).

@domain GapInteriors
@role reduction
@status verified
@requires Mathlib.Tactic, Mathlib.Data.Nat.Choose.Basic, Mathlib.Algebra.BigOperators.Group.Finset.Basic
@provides outer_block_quadratic_ineq, inner_block_linear_quad_ineq, pigeonhole_consecutive_singletons, asymmetric_block_threshold, integral_geometry_density_bound, j2_factorization_bound
@combines-with TwinPrimes.Contracts.GapInteriorContract, TwinPrimes.GapInteriors.GapInteriorUniform
-/

namespace TwinPrimes.GapInteriors.LimitPointsMultidim

/-- Quadratic Paley-Zygmund lower bound on `1_{t >= 1}` for heavy outer blocks `B_1, B_m`. -/
theorem outer_block_quadratic_ineq (t : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ((2 * γ - 1) / γ ^ 2) * (t : ℝ) - (2 / γ ^ 2) * ((t.choose 2 : ℕ) : ℝ) ≤
      if 1 ≤ t then (1 : ℝ) else 0 := by
  have hchoose : (2 : ℝ) * ((t.choose 2 : ℕ) : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
    have hnat : 2 * t.choose 2 = t * (t - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
    cases t with
    | zero => simp
    | succ k =>
      have hk : (2 : ℝ) * (((k + 1).choose 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hk ⊢
      linarith
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ 2
  cases t with
  | zero =>
    simp
  | succ k =>
    simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, ↓reduceIte]
    have hident :
        ((2 * γ - 1) / γ ^ 2) * ((k + 1 : ℕ) : ℝ) - (2 / γ ^ 2) * (((k + 1).choose 2 : ℕ) : ℝ) =
        1 - (1 - ((k + 1 : ℕ) : ℝ) / γ) ^ 2 := by
      have hsub : (2 / γ ^ 2) * (((k + 1).choose 2 : ℕ) : ℝ) =
          (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) / γ ^ 2 := by
        calc (2 / γ ^ 2) * (((k + 1).choose 2 : ℕ) : ℝ)
            = (2 * (((k + 1).choose 2 : ℕ) : ℝ)) / γ ^ 2 := by ring
          _ = (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1)) / γ ^ 2 := by rw [hchoose]
      rw [hsub]
      field_simp
      ring
    rw [hident]
    have hsq : 0 ≤ (1 - ((k + 1 : ℕ) : ℝ) / γ) ^ 2 := sq_nonneg _
    linarith

/-- Pointwise linear-quadratic lower bound for inner blocks `B_2, ..., B_{m-1}`:
`t - d * choose t 2 <= 1_{t >= 1} - (d - 1) * 1_{t >= 2}` for all `t : ℕ` and `d >= 1`. -/
theorem inner_block_linear_quad_ineq (t d : ℕ) (hd : 1 ≤ d) :
    (t : ℤ) - (d : ℤ) * (t.choose 2 : ℤ) ≤
      (if 1 ≤ t then (1 : ℤ) else 0) - ((d : ℤ) - 1) * (if 2 ≤ t then (1 : ℤ) else 0) := by
  match t with
  | 0 => simp
  | 1 => simp
  | 2 =>
    simp [Nat.choose_self]
    linarith
  | k + 3 =>
    have h1 : 1 ≤ k + 3 := by omega
    have h2 : 2 ≤ k + 3 := by omega
    simp only [h1, h2, ↓reduceIte, mul_one]
    have hch : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 3)).two_dvd
    have hch_z : 2 * ((k + 3).choose 2 : ℤ) = ((k : ℤ) + 3) * ((k : ℤ) + 2) := by
      exact_mod_cast hch
    have hd_z : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
    have hk_z : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    have hk3 : ((k + 3 : ℕ) : ℤ) = (k : ℤ) + 3 := by push_cast; ring
    have hch_ge : (k : ℤ) + 3 ≤ ((k + 3).choose 2 : ℤ) := by nlinarith
    have hmul_ge : (k : ℤ) + 3 + ((d : ℤ) - 1) * 3 ≤ (d : ℤ) * ((k + 3).choose 2 : ℤ) := by
      nlinarith
    rw [hk3]
    linarith

/-- Combinatorial pigeonhole bound: if `n` interior active blocks are partitioned into
`b` bad blocks and at most `b + 1` good runs, each of length at most `d - 2`,
then `n <= (d - 1) * b + (d - 2)`. In particular, with `n = A - 2`,
`A - (d - 1) * b <= d`. -/
theorem pigeonhole_consecutive_singletons (A b d : ℕ) (hA : 2 ≤ A) (hd : 2 ≤ d)
    (hpart : A - 2 ≤ b + (b + 1) * (d - 2)) :
    (A : ℤ) - ((d : ℤ) - 1) * (b : ℤ) ≤ (d : ℤ) := by
  have hpart_z : (A : ℤ) - 2 ≤ (b : ℤ) + ((b : ℤ) + 1) * ((d : ℤ) - 2) := by
    have h1 : ((A - 2 : ℕ) : ℤ) = (A : ℤ) - 2 := Nat.cast_sub hA
    have h2 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := Nat.cast_sub hd
    have h3 : ((A - 2 : ℕ) : ℤ) ≤ ((b + (b + 1) * (d - 2) : ℕ) : ℤ) := by exact_mod_cast hpart
    push_cast at h3
    rw [h1, h2] at h3
    exact h3
  linarith

/-- Asymmetric block-count threshold: whenever `m > 2 * d^2 * C - 4 * d + 2`,
the combined expectation `2 / C + (m - 2) / (2 * d * C)` strictly exceeds `d`. -/
theorem asymmetric_block_threshold (d : ℕ) (hd : 1 ≤ d) (C m : ℝ) (hC : 0 < C)
    (hm : 2 * (d : ℝ) ^ 2 * C - 4 * (d : ℝ) + 2 < m) :
    (d : ℝ) < 2 / C + (m - 2) / (2 * (d : ℝ) * C) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden : (0 : ℝ) < 2 * (d : ℝ) * C := by positivity
  have hlhs : 2 / C + (m - 2) / (2 * (d : ℝ) * C) = (4 * (d : ℝ) + m - 2) / (2 * (d : ℝ) * C) := by
    field_simp
    ring
  rw [hlhs, lt_div_iff₀ hden]
  nlinarith

/-- Concrete instantiation for `d = 2` under pure Bombieri-Vinogradov (`C = 4`): `m = 27` blocks suffice. -/
theorem d2_pure_bv_m27 : (2 : ℝ) < 2 / 4 + ((27 : ℝ) - 2) / (2 * 2 * 4) := by
  norm_num

/-- Concrete instantiation for `d = 2` under Merikoski (`C = 3.99`): `m = 26` blocks suffice. -/
theorem d2_merikoski_m26 : (2 : ℝ) < 2 / (399 / 100) + ((26 : ℝ) - 2) / (2 * 2 * (399 / 100)) := by
  norm_num

/-- Integral geometry density reduction on the simplex `Delta_T^{(d)}` (volume `T^d / d!`):
if `1 <= (K_max / T^d) * vol_L`, then `vol_L / (T^d / d!) >= d! / K_max`. -/
theorem integral_geometry_density_bound (T_pow_d d_fact K_max vol_L : ℝ)
    (hTd : 0 < T_pow_d) (hdf : 0 < d_fact) (hK : 0 < K_max)
    (hint : 1 ≤ (K_max / T_pow_d) * vol_L) :
    d_fact / K_max ≤ vol_L / (T_pow_d / d_fact) := by
  have hTd_le : T_pow_d ≤ K_max * vol_L := by
    have hmul := mul_le_mul_of_nonneg_left hint (le_of_lt hTd)
    have heq : T_pow_d * ((K_max / T_pow_d) * vol_L) = K_max * vol_L := by field_simp
    linarith
  have hstep : vol_L / (T_pow_d / d_fact) = d_fact * (vol_L / T_pow_d) := by field_simp
  rw [hstep]
  have h2 : 1 / K_max ≤ vol_L / T_pow_d := by
    rw [div_le_div_iff₀ hK hTd]
    linarith
  calc d_fact / K_max = d_fact * (1 / K_max) := by ring
    _ ≤ d_fact * (vol_L / T_pow_d) := mul_le_mul_of_nonneg_left h2 (le_of_lt hdf)

/-- Lemma 1 (`J_2 / I_K` factorization for truncated product weights):
from `J_2 ≤ R^2 * I_0`, `I_0 * (1 - p) ≤ I_K ≤ I_0`, and `R * I_0 * (1 - q) ≤ J_1`
(where `I_0 = K^{-K} I_2^K` and `R = K^{-1} I_1^2 / I_2`), deduce
`J_2 / I_K ≤ (1 / ((1 - p) * (1 - q)^2)) * (J_1 / I_K)^2`. -/
theorem j2_factorization_bound (I0 R IK J1 J2 p q : ℝ)
    (hR : 0 ≤ R) (hIK : 0 < IK)
    (hp : p < 1) (hq : q < 1)
    (hJ2 : J2 ≤ R ^ 2 * I0)
    (hIK_lo : I0 * (1 - p) ≤ IK)
    (hIK_hi : IK ≤ I0)
    (hJ1_lo : R * I0 * (1 - q) ≤ J1) :
    J2 / IK ≤ (1 / ((1 - p) * (1 - q) ^ 2)) * (J1 / IK) ^ 2 := by
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hden : 0 < (1 - p) * (1 - q) ^ 2 := by positivity
  -- First, R * (1 - q) ≤ J1 / IK since IK ≤ I0
  have hR_le : R * (1 - q) ≤ J1 / IK := by
    rw [le_div_iff₀ hIK]
    have hmul : R * (1 - q) * IK ≤ R * (1 - q) * I0 := by
      have hRq : 0 ≤ R * (1 - q) := by positivity
      exact mul_le_mul_of_nonneg_left hIK_hi hRq
    linarith
  have hR2_le : R ^ 2 * (1 - q) ^ 2 ≤ (J1 / IK) ^ 2 := by
    have hsq : (R * (1 - q)) ^ 2 ≤ (J1 / IK) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hR_le 2
    linarith [show (R * (1 - q)) ^ 2 = R ^ 2 * (1 - q) ^ 2 by ring]
  -- Second, J2 / IK ≤ R^2 / (1 - p)
  have hJ2_le : J2 / IK ≤ R ^ 2 / (1 - p) := by
    rw [div_le_div_iff₀ hIK h1p]
    have h1 : J2 * (1 - p) ≤ R ^ 2 * I0 * (1 - p) :=
      mul_le_mul_of_nonneg_right hJ2 (le_of_lt h1p)
    have h2 : R ^ 2 * (I0 * (1 - p)) ≤ R ^ 2 * IK :=
      mul_le_mul_of_nonneg_left hIK_lo (sq_nonneg R)
    linarith
  -- Combine
  calc J2 / IK
      ≤ R ^ 2 / (1 - p) := hJ2_le
    _ = (1 / ((1 - p) * (1 - q) ^ 2)) * (R ^ 2 * (1 - q) ^ 2) := by
        field_simp
    _ ≤ (1 / ((1 - p) * (1 - q) ^ 2)) * (J1 / IK) ^ 2 :=
        mul_le_mul_of_nonneg_left hR2_le (by positivity)

#print axioms outer_block_quadratic_ineq
#print axioms inner_block_linear_quad_ineq
#print axioms pigeonhole_consecutive_singletons
#print axioms asymmetric_block_threshold
#print axioms d2_pure_bv_m27
#print axioms d2_merikoski_m26
#print axioms integral_geometry_density_bound
#print axioms j2_factorization_bound

end TwinPrimes.GapInteriors.LimitPointsMultidim
