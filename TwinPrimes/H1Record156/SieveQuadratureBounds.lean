import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# H1 = 2 (Record 156): Sieve Quadrature Error Aggregation & Matrix Ellipsoid Trace Bound

Formalizes the quadrature shell error aggregation (Definition-Lemma 12.1 & Lemma 12.5,
p. 126) and the positive-semidefinite matrix ellipsoid trace bound (Proposition 13.12,
p. 147, `I^sm ≤ tr(T_* Ψ_*) * sup b^T T_*^{-1} b`) of Jihao Liu (`liuxiv:2612.0029v6`):

1. **Quadrature error aggregation over subintervals** (Definition-Lemma 12.1 & Lemma 12.5):
   - `quadrature_shell_error_bound`: triangle-inequality aggregation of subinterval
     quadrature errors `|exact p - approx p| ≤ ε * len p` over `S`.
   - `shell_enclosure_diff`: lower enclosure propagation `a_lo - b_hi - c_hi ≤ a - b - c`.
2. **Proposition 13.12 — Matrix Ellipsoid Trace Bound** (p. 147):
   - `ellipsoid_cauchy_schwarz`: generalized Cauchy–Schwarz in the `T`-metric
     `(∑ i, v i * b i) ^ 2 ≤ (v^T T v) * (b^T Tinv b)` for symmetric PSD `T` with
     `T * Tinv = I`, proved via the quadratic discriminant of `q_T(v + t u) ≥ 0`.
   - `prop_13_12_trace_ellipsoid_bound`: finite nonnegative-weight aggregation
     `∑ k ∈ K, w k * (∑ i, v k i * b i) ^ 2 ≤ (∑ k ∈ K, w k * (v_k^T T v_k)) * M`
     whenever `b^T Tinv b ≤ M`.

@domain H1Record156
@role sieve-quadrature-ellipsoid-bounds
@status proved
@requires none
@provides quadrature_shell_error_bound, shell_enclosure_diff, ellipsoid_cauchy_schwarz, prop_13_12_trace_ellipsoid_bound
@combines-with TwinPrimes.H1Record156
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

open scoped BigOperators

noncomputable section

/-! ## 1. Quadrature error aggregation over subintervals (Lemma 12.1 & Lemma 12.5) -/

/-- Quadrature shell error aggregation over a finite set of subintervals `S`
(Definition-Lemma 12.1 & Lemma 12.5, p. 126):
from `|exact p - approx p| ≤ ε * len p` for all `p ∈ S`, deduce
`|∑ p ∈ S, exact p - ∑ p ∈ S, approx p| ≤ ε * ∑ p ∈ S, len p`. -/
theorem quadrature_shell_error_bound {ι : Type*} (S : Finset ι)
    (exact approx len : ι → ℝ) (ε : ℝ)
    (herr : ∀ p ∈ S, |exact p - approx p| ≤ ε * len p) :
    |∑ p ∈ S, exact p - ∑ p ∈ S, approx p| ≤ ε * ∑ p ∈ S, len p := by
  calc
    |∑ p ∈ S, exact p - ∑ p ∈ S, approx p|
        = |∑ p ∈ S, (exact p - approx p)| := by rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ p ∈ S, |exact p - approx p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, ε * len p := Finset.sum_le_sum herr
    _ = ε * ∑ p ∈ S, len p := by rw [← Finset.mul_sum]

/-- Lower-bound enclosure propagation across differences of shell integrals
(Lemma 12.5, p. 126): `a_lo ≤ a`, `b ≤ b_hi`, `c ≤ c_hi` imply
`a_lo - b_hi - c_hi ≤ a - b - c`. -/
theorem shell_enclosure_diff (a a_lo b b_hi c c_hi : ℝ)
    (ha : a_lo ≤ a) (hb : b ≤ b_hi) (hc : c ≤ c_hi) :
    a_lo - b_hi - c_hi ≤ a - b - c := by
  linarith

/-! ## 2. Matrix Ellipsoid Trace Bound (Proposition 13.12, p. 147) -/

/-- Generalized Cauchy–Schwarz in the `T`-metric (Proposition 13.12 core):
for symmetric positive-semidefinite `T` and right-inverse `Tinv` satisfying `T * Tinv = I`,
`(∑ i, v i * b i) ^ 2 ≤ (∑ i, ∑ j, v i * T i j * v j) * (∑ i, ∑ j, b i * Tinv i j * b j)`. -/
theorem ellipsoid_cauchy_schwarz {d : ℕ}
    (T Tinv : Fin d → Fin d → ℝ)
    (hT_symm : ∀ i j, T i j = T j i)
    (hT_inv : ∀ i j, ∑ k : Fin d, T i k * Tinv k j = if i = j then 1 else 0)
    (hT_psd : ∀ x : Fin d → ℝ, 0 ≤ ∑ i : Fin d, ∑ j : Fin d, x i * T i j * x j)
    (v b : Fin d → ℝ) :
    (∑ i : Fin d, v i * b i) ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, v i * T i j * v j) *
        (∑ i : Fin d, ∑ j : Fin d, b i * Tinv i j * b j) := by
  let u : Fin d → ℝ := fun k => ∑ j : Fin d, Tinv k j * b j
  have hTu : ∀ i : Fin d, ∑ k : Fin d, T i k * u k = b i := by
    intro i
    calc
      ∑ k : Fin d, T i k * u k
          = ∑ k : Fin d, ∑ j : Fin d, T i k * (Tinv k j * b j) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [u]
            rw [Finset.mul_sum]
      _ = ∑ j : Fin d, ∑ k : Fin d, (T i k * Tinv k j) * b j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin d, (∑ k : Fin d, T i k * Tinv k j) * b j := by
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
      _ = ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * b j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hT_inv i j]
      _ = ∑ j : Fin d, (if i = j then b j else 0) := by
            refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = b i := by
            simp
  let qv : ℝ := ∑ i : Fin d, ∑ j : Fin d, v i * T i j * v j
  let qu : ℝ := ∑ i : Fin d, ∑ j : Fin d, u i * T i j * u j
  let Bvu : ℝ := ∑ i : Fin d, ∑ j : Fin d, v i * T i j * u j
  have hBvu : Bvu = ∑ i : Fin d, v i * b i := by
    calc
      Bvu = ∑ i : Fin d, v i * ∑ j : Fin d, T i j * u j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin d, v i * b i := by
            refine Finset.sum_congr rfl fun i _ => by rw [hTu i]
  have hqu : qu = ∑ i : Fin d, ∑ j : Fin d, b i * Tinv i j * b j := by
    calc
      qu = ∑ i : Fin d, u i * ∑ j : Fin d, T i j * u j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin d, u i * b i := by
            refine Finset.sum_congr rfl fun i _ => by rw [hTu i]
      _ = ∑ i : Fin d, ∑ j : Fin d, b i * Tinv i j * b j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [u]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
  have hquad : ∀ t : ℝ, 0 ≤ qv + 2 * t * Bvu + t ^ 2 * qu := by
    intro t
    have hpsd := hT_psd (fun i => v i + t * u i)
    have hcross :
        (∑ i : Fin d, ∑ j : Fin d, (t * u i) * T i j * v j) = t * Bvu := by
      calc
        ∑ i : Fin d, ∑ j : Fin d, (t * u i) * T i j * v j
            = ∑ j : Fin d, ∑ i : Fin d, t * (v j * T j i * u i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
                rw [hT_symm i j]
                ring
        _ = t * Bvu := by
              simp_rw [← Finset.mul_sum]
              rfl
    have hexpand :
        (∑ i : Fin d, ∑ j : Fin d, (v i + t * u i) * T i j * (v j + t * u j)) =
          qv + 2 * t * Bvu + t ^ 2 * qu := by
      have hsplit :
          (∑ i : Fin d, ∑ j : Fin d, (v i + t * u i) * T i j * (v j + t * u j)) =
            (∑ i : Fin d, ∑ j : Fin d, v i * T i j * v j) +
            (∑ i : Fin d, ∑ j : Fin d, t * (v i * T i j * u j)) +
            (∑ i : Fin d, ∑ j : Fin d, (t * u i) * T i j * v j) +
            (∑ i : Fin d, ∑ j : Fin d, t ^ 2 * (u i * T i j * u j)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit]
      have h1 : (∑ i : Fin d, ∑ j : Fin d, t * (v i * T i j * u j)) = t * Bvu := by
        simp_rw [← Finset.mul_sum]
        rfl
      have h2 : (∑ i : Fin d, ∑ j : Fin d, t ^ 2 * (u i * T i j * u j)) = t ^ 2 * qu := by
        simp_rw [← Finset.mul_sum]
        rfl
      rw [h1, hcross, h2]
      ring
    linarith
  have hqu_nonneg : 0 ≤ qu := hT_psd u
  have hdisc : Bvu ^ 2 ≤ qv * qu := by
    by_cases hqu0 : qu = 0
    · have hB0 : Bvu = 0 := by
        by_contra hne
        have hneg := hquad (-(qv + 1) / (2 * Bvu))
        rw [hqu0] at hneg
        have heq :
            qv + 2 * (-(qv + 1) / (2 * Bvu)) * Bvu + (-(qv + 1) / (2 * Bvu)) ^ 2 * 0 = -1 := by
          field_simp [hne]
          ring
        linarith
      rw [hB0, hqu0]
      norm_num
    · have hqu_pos : 0 < qu := lt_of_le_of_ne hqu_nonneg (Ne.symm hqu0)
      have hmin := hquad (-Bvu / qu)
      have heq :
          qv + 2 * (-Bvu / qu) * Bvu + (-Bvu / qu) ^ 2 * qu = qv - Bvu ^ 2 / qu := by
        field_simp [hqu_pos.ne']
        ring
      have hnonneg : 0 ≤ qv - Bvu ^ 2 / qu := by linarith
      have hmul : 0 ≤ (qv - Bvu ^ 2 / qu) * qu := mul_nonneg hnonneg hqu_pos.le
      have hmul_eq : (qv - Bvu ^ 2 / qu) * qu = qv * qu - Bvu ^ 2 := by
        field_simp [hqu_pos.ne']
      linarith
  rw [← hBvu, ← hqu]
  exact hdisc

/-- Proposition 13.12 (Matrix Ellipsoid Trace Bound, p. 147):
for any finite family `(w k ≥ 0, v k)` indexed by `K` and any vector `b` satisfying
`b^T Tinv b ≤ M`, the weighted sum of squared inner products is bounded by
`tr(T * Ψ_*) * M`, where `tr(T * Ψ_*) = ∑ k ∈ K, w k * (v_k^T T v_k)`. -/
theorem prop_13_12_trace_ellipsoid_bound {ι : Type*} {d : ℕ}
    (K : Finset ι)
    (T Tinv : Fin d → Fin d → ℝ)
    (hT_symm : ∀ i j, T i j = T j i)
    (hT_inv : ∀ i j, ∑ k : Fin d, T i k * Tinv k j = if i = j then 1 else 0)
    (hT_psd : ∀ x : Fin d → ℝ, 0 ≤ ∑ i : Fin d, ∑ j : Fin d, x i * T i j * x j)
    (w : ι → ℝ) (hw : ∀ k ∈ K, 0 ≤ w k)
    (v : ι → Fin d → ℝ) (b : Fin d → ℝ) (M : ℝ)
    (hb : ∑ i : Fin d, ∑ j : Fin d, b i * Tinv i j * b j ≤ M) :
    ∑ k ∈ K, w k * (∑ i : Fin d, v k i * b i) ^ 2 ≤
      (∑ k ∈ K, w k * (∑ i : Fin d, ∑ j : Fin d, v k i * T i j * v k j)) * M := by
  calc
    ∑ k ∈ K, w k * (∑ i : Fin d, v k i * b i) ^ 2
        ≤ ∑ k ∈ K, w k * ((∑ i : Fin d, ∑ j : Fin d, v k i * T i j * v k j) * M) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hcs := ellipsoid_cauchy_schwarz T Tinv hT_symm hT_inv hT_psd (v k) b
          have hvk_nonneg : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, v k i * T i j * v k j := hT_psd (v k)
          have hterm :
              (∑ i : Fin d, v k i * b i) ^ 2 ≤
                (∑ i : Fin d, ∑ j : Fin d, v k i * T i j * v k j) * M :=
            hcs.trans (mul_le_mul_of_nonneg_left hb hvk_nonneg)
          exact mul_le_mul_of_nonneg_left hterm (hw k hk)
    _ = (∑ k ∈ K, w k * (∑ i : Fin d, ∑ j : Fin d, v k i * T i j * v k j)) * M := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring

end

#print axioms quadrature_shell_error_bound
#print axioms shell_enclosure_diff
#print axioms ellipsoid_cauchy_schwarz
#print axioms prop_13_12_trace_ellipsoid_bound

end TwinPrimes.H1Record156
