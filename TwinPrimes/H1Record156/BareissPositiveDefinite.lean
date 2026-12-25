import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Fraction-Free Symmetric Bareiss / Schur-Complement Positive Definiteness

Faithful Lean 4 formalization of the symmetric Bareiss / Schur-complement positive-definiteness
theorem and `P - H` matrix construction used in Lemma 3.7 and `verify156/main/full/rational.py`
of Jihao Liu (`liuxiv:2612.0029v6`):

1. **Quadratic forms & definiteness**:
   `qform`, `IsSymmFn`, `IsPD`, `IsPSDFn`, and `isPD_implies_isPSDFn`.
2. **Schur complement congruence (`schur_complement_qform_eq`)**:
   For symmetric `A : Fin (n + 1) → Fin (n + 1) → ℝ` with `d := A 0 0 ≠ 0` and
   `S i j = A i.succ j.succ - A i.succ 0 * A 0 j.succ / d`,
   `qform A x = d * (x 0 + (∑ i : Fin n, A 0 i.succ * x i.succ) / d) ^ 2 + qform S (fun i => x i.succ)`.
3. **Positive definiteness via Schur complement (`isPD_of_schur_complement`)**:
   `IsSymmFn A → 0 < A 0 0 → IsPD (schurComplement A) → IsPD A`.
4. **Fraction-free Bareiss scaling (`isPD_of_pos_mul`, `isPD_of_bareissStep`)**:
   Positive scaling invariance and exact reduction to `(d * A i.succ j.succ - A i.succ 0 * A 0 j.succ) / prev`
   (`rational.py:ldl`).
5. **Skew-symmetric `X` and `2 × 2` deletion block (`rational.py:42-48`)**:
   `skew_symm_bilinear_add_eq_zero`, `skew_symm_qform_eq_zero`, `qform_add_skew_symm`,
   `deletion_block_quad_eq`, and `deletion_block_quad_nonneg`.

@domain H1Record156
@role bareiss-schur-positive-definiteness
@status proved
@requires Mathlib.Data.Real.Basic, Mathlib.Data.Fintype.Basic, Mathlib.Algebra.BigOperators.Fin, Mathlib.Algebra.BigOperators.Group.Finset.Basic, Mathlib.Tactic
@provides qform, IsSymmFn, IsPD, IsPSDFn, isPD_implies_isPSDFn, schurComplement, schur_complement_qform_eq, isPD_of_schur_complement, qform_const_mul, isPD_of_pos_mul, bareissStep, bareissStep_eq_mul_schurComplement, isPD_of_bareissStep, IsSkewSymmFn, skew_symm_bilinear_add_eq_zero, skew_symm_qform_eq_zero, qform_add_skew_symm, deletion_block_quad_eq, deletion_block_quad_nonneg
@combines-with SieveMajorantPositivity
-/

namespace TwinPrimes.H1Record156

open scoped BigOperators

noncomputable section

/-! ## 1. Quadratic forms, symmetry, PD, and PSD -/

/-- Quadratic form `xᵀ A x = ∑ i, ∑ j, x i * A i j * x j` on `Fin n → ℝ`. -/
def qform {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j

/-- Symmetry of a real matrix `A : Fin n → Fin n → ℝ`. -/
def IsSymmFn {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, A i j = A j i

/-- Positive definiteness: `0 < qform A x` for every nonzero `x : Fin n → ℝ`. -/
def IsPD {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 < qform A x

/-- Positive semidefiniteness: `0 ≤ qform A x` for every `x : Fin n → ℝ`. -/
def IsPSDFn {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, 0 ≤ qform A x

/-- Every positive definite matrix is positive semidefinite. -/
theorem isPD_implies_isPSDFn {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsPD A) :
    IsPSDFn A := by
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [qform]
  · exact le_of_lt (hA x hx)

/-! ## 2. Schur complement congruence and positive definiteness -/

/-- Schur complement of the `(0, 0)` pivot `A 0 0` in `A : Fin (n + 1) → Fin (n + 1) → ℝ`. -/
def schurComplement {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

/-- Exact Schur complement congruence identity (completing the square in `x 0`). -/
theorem schur_complement_qform_eq {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hSymm : IsSymmFn A) (hd : A 0 0 ≠ 0) (x : Fin (n + 1) → ℝ) :
    qform A x =
      A 0 0 * (x 0 + (∑ i : Fin n, A 0 i.succ * x i.succ) / A 0 0) ^ 2 +
        qform (schurComplement A) (fun i => x i.succ) := by
  have hqA :
      qform A x =
        A 0 0 * x 0 ^ 2 + 2 * x 0 * (∑ i : Fin n, A 0 i.succ * x i.succ) +
          ∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ := by
    unfold qform
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    have h0j :
        (∑ j : Fin n, x 0 * A 0 j.succ * x j.succ) =
          x 0 * (∑ j : Fin n, A 0 j.succ * x j.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hi0 :
        (∑ i : Fin n,
            (x i.succ * A i.succ 0 * x 0 + ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ)) =
          x 0 * (∑ i : Fin n, A 0 i.succ * x i.succ) +
            ∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hSymm i.succ 0]
      ring
    rw [h0j, hi0]
    ring
  have hqS :
      qform (schurComplement A) (fun i => x i.succ) =
        (∑ i : Fin n, ∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ) -
          (∑ i : Fin n, A 0 i.succ * x i.succ) ^ 2 / A 0 0 := by
    unfold qform schurComplement
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, x i.succ * (A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) * x j.succ) =
          (∑ j : Fin n, x i.succ * A i.succ j.succ * x j.succ) -
            ∑ j : Fin n, (A 0 i.succ * x i.succ) * (A 0 j.succ * x j.succ) / A 0 0 := by
      intro i
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hSymm i.succ 0]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib]
    congr 1
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, (A 0 i.succ * x i.succ) * (A 0 j.succ * x j.succ) / A 0 0) =
          (A 0 i.succ * x i.succ) * ((∑ j : Fin n, A 0 j.succ * x j.succ) / A 0 0) := by
      intro i
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
    simp_rw [hinner, ← Finset.sum_mul]
    ring
  rw [hqA, hqS]
  field_simp
  ring

/-- A symmetric matrix with positive `(0, 0)` pivot and positive definite Schur complement is
positive definite. -/
theorem isPD_of_schur_complement {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hSymm : IsSymmFn A) (hd : 0 < A 0 0) (hS : IsPD (schurComplement A)) :
    IsPD A := by
  intro x hx
  rw [schur_complement_qform_eq A hSymm (ne_of_gt hd) x]
  set y : Fin n → ℝ := fun i => x i.succ
  by_cases hy : y = 0
  · have hx0 : x 0 ≠ 0 := by
      intro hx0
      apply hx
      ext k
      refine Fin.cases hx0 (fun i => ?_) k
      exact congrFun hy i
    have hsum : (∑ i : Fin n, A 0 i.succ * x i.succ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hyi : x i.succ = 0 := congrFun hy i
      simp [hyi]
    have hqSy : qform (schurComplement A) y = 0 := by
      rw [hy]
      simp [qform]
    rw [hsum, hqSy]
    simp only [zero_div, add_zero]
    exact mul_pos hd (sq_pos_of_ne_zero hx0)
  · have hqSy : 0 < qform (schurComplement A) y := hS y hy
    have hterm : 0 ≤ A 0 0 * (x 0 + (∑ i : Fin n, A 0 i.succ * x i.succ) / A 0 0) ^ 2 :=
      mul_nonneg (le_of_lt hd) (sq_nonneg _)
    linarith

/-! ## 3. Fraction-free Bareiss scaling (`rational.py:ldl`) -/

/-- Constant scalar multiplication of a quadratic form. -/
theorem qform_const_mul {n : ℕ} (c : ℝ) (S : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    qform (fun i j => c * S i j) x = c * qform S x := by
  unfold qform
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Positive scalar invariance of positive definiteness:
if `0 < c` and `fun i j => c * S i j` is PD, then `S` is PD. -/
theorem isPD_of_pos_mul {n : ℕ} (c : ℝ) (S : Fin n → Fin n → ℝ)
    (hc : 0 < c) (hcS : IsPD (fun i j => c * S i j)) :
    IsPD S := by
  intro x hx
  have hpos : 0 < qform (fun i j => c * S i j) x := hcS x hx
  rw [qform_const_mul] at hpos
  exact pos_of_mul_pos_right hpos (le_of_lt hc)

/-- Fraction-free Bareiss elimination update `(d * A i.succ j.succ - A i.succ 0 * A 0 j.succ) / prev`
from `rational.py:ldl`. -/
def bareissStep {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ) (prev : ℝ) : Fin n → Fin n → ℝ :=
  fun i j => (A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) / prev

/-- The Bareiss update equals `(A 0 0 / prev)` times the Schur complement. -/
theorem bareissStep_eq_mul_schurComplement {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hd : A 0 0 ≠ 0) (prev : ℝ) (hprev : prev ≠ 0) :
    bareissStep A prev = fun i j => (A 0 0 / prev) * schurComplement A i j := by
  funext i j
  unfold bareissStep schurComplement
  field_simp

/-- Bareiss positive definiteness step: if `IsSymmFn A`, `0 < A 0 0`, `0 < prev`, and
`IsPD (bareissStep A prev)`, then `IsPD A`. -/
theorem isPD_of_bareissStep {n : ℕ} (A : Fin (n + 1) → Fin (n + 1) → ℝ) (prev : ℝ)
    (hSymm : IsSymmFn A) (hd : 0 < A 0 0) (hprev : 0 < prev)
    (hB : IsPD (bareissStep A prev)) :
    IsPD A := by
  have hS : IsPD (schurComplement A) := by
    apply isPD_of_pos_mul (A 0 0 / prev) (schurComplement A) (div_pos hd hprev)
    rw [← bareissStep_eq_mul_schurComplement A (ne_of_gt hd) prev (ne_of_gt hprev)]
    exact hB
  exact isPD_of_schur_complement A hSymm hd hS

/-! ## 4. Skew-symmetric `X` and `2 × 2` deletion block (`rational.py:42-48`) -/

/-- Skew-symmetry of a real matrix `X : Fin n → Fin n → ℝ`. -/
def IsSkewSymmFn {n : ℕ} (X : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, X i j = -X j i

/-- Skew-symmetric bilinear cancellation (`rational.py:42-48`):
`∑ i, ∑ j, u i * X i j * v j + ∑ i, ∑ j, v i * X i j * u j = 0`. -/
theorem skew_symm_bilinear_add_eq_zero {n : ℕ} (X : Fin n → Fin n → ℝ)
    (hX : IsSkewSymmFn X) (u v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, u i * X i j * v j) +
      (∑ i : Fin n, ∑ j : Fin n, v i * X i j * u j) = 0 := by
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, v i * X i j * u j) =
        -(∑ i : Fin n, ∑ j : Fin n, u i * X i j * v j) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hX i j]
    ring
  rw [hswap, add_neg_cancel]

/-- A skew-symmetric matrix has identically zero quadratic form. -/
theorem skew_symm_qform_eq_zero {n : ℕ} (X : Fin n → Fin n → ℝ)
    (hX : IsSkewSymmFn X) (u : Fin n → ℝ) :
    qform X u = 0 := by
  have h := skew_symm_bilinear_add_eq_zero X hX u u
  change qform X u + qform X u = 0 at h
  linarith

/-- Adding a skew-symmetric matrix `X` leaves `qform` unchanged (`P - H` construction). -/
theorem qform_add_skew_symm {n : ℕ} (M X : Fin n → Fin n → ℝ)
    (hX : IsSkewSymmFn X) (u : Fin n → ℝ) :
    qform (fun i j => M i j + X i j) u = qform M u := by
  have hsplit : qform (fun i j => M i j + X i j) u = qform M u + qform X u := by
    unfold qform
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, u i * (M i j + X i j) * u j) =
          (∑ j : Fin n, u i * M i j * u j) + ∑ j : Fin n, u i * X i j * u j := by
      intro i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib]
  rw [hsplit, skew_symm_qform_eq_zero X hX u, add_zero]

/-- Exact `2 × 2` deletion block quadratic identity (`rational.py`,
`cf = [E00 + E01, -E01, E11 + E01]`):
`E00 * b^2 + 2 * E01 * b * c + E11 * c^2 = (E00 + E01) * b^2 + (-E01) * (b - c)^2 + (E11 + E01) * c^2`. -/
theorem deletion_block_quad_eq (E00 E01 E11 b c : ℝ) :
    E00 * b ^ 2 + 2 * E01 * b * c + E11 * c ^ 2 =
      (E00 + E01) * b ^ 2 + (-E01) * (b - c) ^ 2 + (E11 + E01) * c ^ 2 := by
  ring

/-- Nonnegativity of `c_B = E00 + E01`, `c_BC = -E01`, `c_C = E11 + E01` yields nonnegative
deletion cost `0 ≤ E00 * b^2 + 2 * E01 * b * c + E11 * c^2`. -/
theorem deletion_block_quad_nonneg (E00 E01 E11 b c : ℝ)
    (hcB : 0 ≤ E00 + E01) (hcBC : 0 ≤ -E01) (hcC : 0 ≤ E11 + E01) :
    0 ≤ E00 * b ^ 2 + 2 * E01 * b * c + E11 * c ^ 2 := by
  rw [deletion_block_quad_eq]
  exact add_nonneg
    (add_nonneg (mul_nonneg hcB (sq_nonneg b)) (mul_nonneg hcBC (sq_nonneg (b - c))))
    (mul_nonneg hcC (sq_nonneg c))

end

#print axioms isPD_of_schur_complement

end TwinPrimes.H1Record156
