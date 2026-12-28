import Polymath8bRealSpec
import Polymath8bRealData
import Polymath8bRealAnalytic

/-!
# Polymath8b Real dim=48 (N=65536) — Modular Discharge & Reduction of `hB_approx` (Vague 7, 3/3)

Standalone module (does NOT edit `Polymath8bRealAnalytic.lean` or `Polymath8bRealEndToEnd.lean`).
Zero `sorry`, zero `native_decide`, zero custom axioms.

Exact status (`anti-gaslighting` / `DR-09`):
- **PROUVÉ** in Lean 4 `v4.34.0-rc2` + Mathlib (`decide +kernel` + `MeasureTheory.integral`):
  1. `B_Z_sym`: kernel verification that the real quantized matrix `B_Z = rowEntry B_pos_rows B_neg_rows`
     from `Polymath8bRealData` is symmetric on all `48 × 48 = 2304` entries.
  2. `gramB_sym`: exact symmetry `gramB basis i j = gramB basis j i` for any `basis`.
  3. `budget_5001_10000`: exact arithmetic verification of the error budget
     `1 / 2 + 2^34 * (2499 / 10^42) ≤ 5001 / 10000` (nearest-integer rounding `≤ 0.5` plus
     certified 192-bit ball radius `max_rad(B') = 2.499e-39` scaled by `S = 2^34`).
  4. `hB_approx_of_upper`: reduces the full `2304`-entry `hB_approx` field to ONLY the `1176`
     upper-triangular entries (`i ≤ j`).
  5. `hB_approx_of_ball_enclosure`: exact 2-term triangle-inequality reduction from ball enclosure
     `|gramB basis i j - mid i j| ≤ rad i j`, nearest-integer rounding `|scale * mid - B_Z| ≤ 1/2`,
     and radius budget `scale * rad ≤ 1/10000`.
  6. `hB_approx_of_disc_ball_round`: exact 3-term pipeline decomposition separating
     discretization error (`gramB` vs `N=65536` discrete sum `discB`), 192-bit ball/NTT error
     (`discB` vs `mid`), and integer rounding error (`scale * mid` vs `B_Z`).
  7. `gramB_basisChange_eq` & `congruence_error_bound_B`: exact bilinear transformation law
     `gramB (basisChange basis U) i j = ∑ p, ∑ q, U p i * U q j * gramB basis p q` and exact
     interval-radius propagation for `B' = U^T B U` under any linear basis change `U`
     (matching `gen_polymath8b_real_cert.rs`).
  8. `hB_approx_from_upper_congruence`: assembled theorem whose conclusion matches the exact
     field type of `Polymath8bAnalyticBridgeHyp.hB_approx` verbatim, reducing all `2304` entries
     to upper-triangular raw-basis enclosure + discretization + rounding bounds.
- **NON PROUVÉ** in Lean 4 (remaining gap for an unconditional `hB_approx`):
  - Kernel verification of the `N = 65536` 192-bit ball-arithmetic + 7-prime NTT/CRT convolution
    from `gen_polymath8b_real_cert.rs`.
  - Formal quadrature/discretization bound between the continuous 50D Lebesgue integral `gramB`
    and the `N = 65536` piecewise-constant grid sum `discB`.
  - Export and kernel check of the exact dyadic change-of-basis matrix `U` and `(mid_B, rad_B)`
    ball data (currently only quantized `B_Z` is exported in `Polymath8bRealData.lean`).
-/

namespace TwinPrimesOptim.Polymath8bBridgeApproxB

open Finset MeasureTheory
open TwinPrimesOptim.Polymath8bRealSpec
open TwinPrimesOptim.Polymath8bRealData
open TwinPrimesOptim.Polymath8bRealAnalytic

set_option autoImplicit false

/-- Real quantized Gram matrix `B_Z` exported by `Polymath8bRealData`. -/
abbrev B_Z : Nat → Nat → Int := rowEntry B_pos_rows B_neg_rows

/-- Exact quantization scale `S = 2^34` used in `gen_polymath8b_real_cert.rs`. -/
def scale_B : ℝ := (2 : ℝ) ^ 34

/-- Exact `eps_B = 5001 / 10000` budget used in `Polymath8bRealEndToEnd.lean`. -/
noncomputable abbrev eps_B_target : ℝ := 5001 / 10000

theorem scale_B_pos : 0 < scale_B := by
  unfold scale_B
  norm_num

/-! ## Section 1: Kernel Verification of `B_Z` Symmetry & Continuous `gramB` Symmetry -/

/-- Decidable symmetry checker on packed `N × N` row matrices. -/
def checkRowMatSym (pRows nRows : Array Nat) : Bool :=
  allNat N (fun i =>
    allNat N (fun j =>
      rowEntry pRows nRows i j == rowEntry pRows nRows j i))

theorem B_Z_sym_kernel_ok : checkRowMatSym B_pos_rows B_neg_rows = true := by
  decide +kernel

/-- **PROUVÉ (noyau Lean 4)**: `B_Z` from `Polymath8bRealData` is symmetric on all `48 × 48` entries. -/
theorem B_Z_sym : ∀ i < N, ∀ j < N, B_Z i j = B_Z j i := by
  intro i hi j hj
  have h := B_Z_sym_kernel_ok
  unfold checkRowMatSym at h
  have h1 := allNat_sound h i hi
  have h2 := allNat_sound h1 j hj
  simp only [beq_iff_eq] at h2
  exact h2

/-- **PROUVÉ (Mathlib)**: Exact symmetry of the continuous Lebesgue Gram matrix `gramB`. -/
theorem gramB_sym (basis : Fin N → (Fin 50 → ℝ) → ℝ) (i j : Nat) :
    gramB basis i j = gramB basis j i := by
  unfold gramB
  by_cases hi : i < N <;> by_cases hj : j < N <;> simp only [hi, hj, dite_true, dite_false]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun t => mul_comm _ _))

/-! ## Section 2: Exact Arithmetic Budget (`1/2 + 2^34 * 2.499e-39 ≤ 5001/10000`) -/

/-- Exact arithmetic check matching `gen_polymath8b_real_cert.rs`:
    `S = 2^34`, `max_rad(B') = 2.499 × 10^{-39}`, so `S * max_rad(B') < 10^{-4}`. -/
theorem scale_mul_max_rad_B_le :
    scale_B * ((2499 : ℝ) / 10 ^ 42) ≤ 1 / 10000 := by
  unfold scale_B
  norm_num

/-- **PROUVÉ**: Half-ULP rounding (`1/2`) plus certified ball radius (`2^34 * 2.499e-39`)
    fits strictly within `eps_B_target = 5001 / 10000`. -/
theorem budget_5001_10000 :
    (1 : ℝ) / 2 + scale_B * ((2499 : ℝ) / 10 ^ 42) ≤ eps_B_target := by
  have h := scale_mul_max_rad_B_le
  unfold eps_B_target
  linarith

/-! ## Section 3: Upper-Triangular Reduction (`2304 → 1176` entries) -/

/-- Using `gramB_sym` and the kernel-checked `B_Z_sym`, `hB_approx` follows from the
    `48 × 49 / 2 = 1176` upper-triangular entries (`i ≤ j`). -/
theorem hB_approx_of_upper
    (basis : Fin N → (Fin 50 → ℝ) → ℝ) (scale eps_B : ℝ)
    (hUpper : ∀ i < N, ∀ j < N, i ≤ j →
      |scale * gramB basis i j - (B_Z i j : ℝ)| ≤ eps_B) :
    ∀ i < N, ∀ j < N, |scale * gramB basis i j - (B_Z i j : ℝ)| ≤ eps_B := by
  intro i hi j hj
  by_cases hij : i ≤ j
  · exact hUpper i hi j hj hij
  · have hji : j ≤ i := Nat.le_of_lt (Nat.lt_of_not_ge hij)
    rw [gramB_sym basis i j, B_Z_sym i hi j hj]
    exact hUpper j hj i hi hji

/-! ## Section 4: Ball-Arithmetic & 3-Stage Pipeline Error Reductions -/

/-- Ball enclosure representation of a `48 × 48` real matrix `M` (`|M i j - mid i j| ≤ rad i j`). -/
structure BallEnclosureB where
  mid : Nat → Nat → ℝ
  rad : Nat → Nat → ℝ
  rad_nonneg : ∀ i < N, ∀ j < N, 0 ≤ rad i j

/-- **PROUVÉ**: 2-term triangle-inequality reduction of `hB_approx` from a certified ball enclosure
    plus nearest-integer rounding (`≤ 1/2`) and radius budget (`scale * rad ≤ 1/10000`). -/
theorem hB_approx_of_ball_enclosure
    (basis : Fin N → (Fin 50 → ℝ) → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (enc : BallEnclosureB)
    (hEnclose : ∀ i < N, ∀ j < N, |gramB basis i j - enc.mid i j| ≤ enc.rad i j)
    (hRound : ∀ i < N, ∀ j < N, |scale * enc.mid i j - (B_Z i j : ℝ)| ≤ 1 / 2)
    (hRad : ∀ i < N, ∀ j < N, scale * enc.rad i j ≤ 1 / 10000) :
    ∀ i < N, ∀ j < N, |scale * gramB basis i j - (B_Z i j : ℝ)| ≤ eps_B_target := by
  intro i hi j hj
  have hsplit : scale * gramB basis i j - (B_Z i j : ℝ) =
      scale * (gramB basis i j - enc.mid i j) + (scale * enc.mid i j - (B_Z i j : ℝ)) := by
    ring
  rw [hsplit]
  calc |scale * (gramB basis i j - enc.mid i j) + (scale * enc.mid i j - (B_Z i j : ℝ))|
      ≤ |scale * (gramB basis i j - enc.mid i j)| + |scale * enc.mid i j - (B_Z i j : ℝ)| :=
        abs_add_le _ _
    _ = scale * |gramB basis i j - enc.mid i j| + |scale * enc.mid i j - (B_Z i j : ℝ)| := by
        rw [abs_mul, abs_of_pos hscale]
    _ ≤ scale * enc.rad i j + 1 / 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hEnclose i hi j hj) hscale.le) (hRound i hi j hj)
    _ ≤ 1 / 10000 + 1 / 2 := add_le_add (hRad i hi j hj) (le_refl _)
    _ = eps_B_target := by unfold eps_B_target; norm_num

/-- **PROUVÉ**: 3-stage pipeline decomposition mirroring `gen_polymath8b_real_cert.rs`:
    1. Continuous-to-discrete error (`gramB` vs `N = 65536` grid matrix `discB`): `≤ eps_disc`.
    2. 192-bit ball / 7-prime NTT error (`discB` vs `enc.mid`): `≤ enc.rad`.
    3. Nearest-integer rounding (`scale * enc.mid` vs `B_Z`): `≤ eps_round`. -/
theorem hB_approx_of_disc_ball_round
    (basis : Fin N → (Fin 50 → ℝ) → ℝ)
    (discB : Nat → Nat → ℝ)
    (scale eps_disc eps_round : ℝ) (hscale : 0 < scale)
    (enc : BallEnclosureB)
    (hDisc : ∀ i < N, ∀ j < N, |gramB basis i j - discB i j| ≤ eps_disc)
    (hBall : ∀ i < N, ∀ j < N, |discB i j - enc.mid i j| ≤ enc.rad i j)
    (hRound : ∀ i < N, ∀ j < N, |scale * enc.mid i j - (B_Z i j : ℝ)| ≤ eps_round)
    (hBudget : ∀ i < N, ∀ j < N, scale * (eps_disc + enc.rad i j) + eps_round ≤ eps_B_target) :
    ∀ i < N, ∀ j < N, |scale * gramB basis i j - (B_Z i j : ℝ)| ≤ eps_B_target := by
  intro i hi j hj
  have h1 : |gramB basis i j - enc.mid i j| ≤ eps_disc + enc.rad i j := by
    have hsplit : gramB basis i j - enc.mid i j =
        (gramB basis i j - discB i j) + (discB i j - enc.mid i j) := by ring
    rw [hsplit]
    exact le_trans (abs_add_le _ _) (add_le_add (hDisc i hi j hj) (hBall i hi j hj))
  have hsplit2 : scale * gramB basis i j - (B_Z i j : ℝ) =
      scale * (gramB basis i j - enc.mid i j) + (scale * enc.mid i j - (B_Z i j : ℝ)) := by
    ring
  rw [hsplit2]
  calc |scale * (gramB basis i j - enc.mid i j) + (scale * enc.mid i j - (B_Z i j : ℝ))|
      ≤ |scale * (gramB basis i j - enc.mid i j)| + |scale * enc.mid i j - (B_Z i j : ℝ)| :=
        abs_add_le _ _
    _ = scale * |gramB basis i j - enc.mid i j| + |scale * enc.mid i j - (B_Z i j : ℝ)| := by
        rw [abs_mul, abs_of_pos hscale]
    _ ≤ scale * (eps_disc + enc.rad i j) + eps_round :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hscale.le) (hRound i hi j hj)
    _ ≤ eps_B_target := hBudget i hi j hj

/-! ## Section 5: Dyadic Basis Change `B' = U^T B U` & Interval Error Propagation -/

/-- Transformed basis `basis'_j = ∑_p U_{p, j} * basis_p` (exact dyadic change of basis `U`
    in `gen_polymath8b_real_cert.rs`). -/
def basisChange (basis : Fin N → (Fin 50 → ℝ) → ℝ) (U : Nat → Nat → ℝ) :
    Fin N → (Fin 50 → ℝ) → ℝ :=
  fun j t => ∑ p : Fin N, U p.val j.val * basis p t

/-- Bilinear congruence `U^T M U` on `N × N` real matrices. -/
def matCongruence (U M : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  ∑ p : Fin N, ∑ q : Fin N, U p.val i * U q.val j * M p.val q.val

/-- Radius propagation for `B' = U^T B U`: `(rad')_{i,j} = ∑_p ∑_q |U_{p,i}| |U_{q,j}| rad_{p,q}`. -/
def congruenceRad (U rad : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  ∑ p : Fin N, ∑ q : Fin N, |U p.val i| * |U q.val j| * rad p.val q.val

private lemma integrable_finset_sum_b {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **PROUVÉ (Mathlib)**: Exact congruence identity `gramB (basisChange basis U) = U^T (gramB basis) U`
    for any admissible basis on `R` and any real change-of-basis matrix `U`. -/
theorem gramB_basisChange_eq
    (R : Set (Fin 50 → ℝ))
    (basis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hbasis : ∀ i : Fin N, Admissible R (basis i))
    (U : Nat → Nat → ℝ)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    gramB (basisChange basis U) i j = matCongruence U (gramB basis) i j := by
  unfold gramB
  simp only [hi, hj, dite_true]
  unfold basisChange matCongruence
  have hexp : (fun t : Fin 50 → ℝ =>
      (∑ p : Fin N, U p.val i * basis p t) * (∑ q : Fin N, U q.val j * basis q t)) =
      fun t => ∑ p : Fin N, ∑ q : Fin N, (U p.val i * U q.val j) * (basis p t * basis q t) := by
    ext t
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    ring
  rw [hexp]
  have hint_pq : ∀ p q : Fin N,
      Integrable (fun t : Fin 50 → ℝ => (U p.val i * U q.val j) * (basis p t * basis q t)) volume :=
    fun p q => ((hbasis p).memLp_two.integrable_mul (hbasis q).memLp_two).const_mul _
  rw [integral_finsetSum Finset.univ
    (fun p _ => integrable_finset_sum_b Finset.univ (fun q _ => hint_pq p q))]
  apply Finset.sum_congr rfl; intro p _
  rw [integral_finsetSum Finset.univ (fun q _ => hint_pq p q)]
  apply Finset.sum_congr rfl; intro q _
  rw [integral_const_mul]
  simp only [p.isLt, q.isLt, dite_true, Fin.eta]

/-- **PROUVÉ**: Exact interval-radius propagation for matrix congruence `U^T M U`. -/
theorem congruence_error_bound_B
    (U M mid rad : Nat → Nat → ℝ)
    (hEnclose : ∀ p < N, ∀ q < N, |M p q - mid p q| ≤ rad p q)
    (i j : Nat) :
    |matCongruence U M i j - matCongruence U mid i j| ≤ congruenceRad U rad i j := by
  unfold matCongruence congruenceRad
  have hsub :
      (∑ p : Fin N, ∑ q : Fin N, U p.val i * U q.val j * M p.val q.val) -
      (∑ p : Fin N, ∑ q : Fin N, U p.val i * U q.val j * mid p.val q.val) =
      ∑ p : Fin N, ∑ q : Fin N, U p.val i * U q.val j * (M p.val q.val - mid p.val q.val) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro q _
    ring
  rw [hsub]
  calc |∑ p : Fin N, ∑ q : Fin N, U p.val i * U q.val j * (M p.val q.val - mid p.val q.val)|
      ≤ ∑ p : Fin N, |∑ q : Fin N, U p.val i * U q.val j * (M p.val q.val - mid p.val q.val)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Fin N, ∑ q : Fin N, |U p.val i * U q.val j * (M p.val q.val - mid p.val q.val)| :=
        Finset.sum_le_sum (fun p _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ p : Fin N, ∑ q : Fin N, |U p.val i| * |U q.val j| * |M p.val q.val - mid p.val q.val| := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [abs_mul, abs_mul]
    _ ≤ ∑ p : Fin N, ∑ q : Fin N, |U p.val i| * |U q.val j| * rad p.val q.val := by
        apply Finset.sum_le_sum; intro p _
        apply Finset.sum_le_sum; intro q _
        apply mul_le_mul_of_nonneg_left (hEnclose p.val p.isLt q.val q.isLt)
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-! ## Section 6: Assembled Reduction Matching `Polymath8bAnalyticBridgeHyp.hB_approx` -/

/-- **Main Vague 7 Theorem (exact signature of `Polymath8bAnalyticBridgeHyp.hB_approx`)**:
    Reduces all `48 × 48 = 2304` entries of
    `∀ i < N, ∀ j < N, |scale_B * gramB (basisChange rawBasis U) i j - (B_Z i j : ℝ)| ≤ 5001/10000`
    to:
    1. Admissibility of the raw Chebyshev basis `rawBasis` on `polymathRegion50 (1/25)`.
    2. Raw-basis ball enclosure (`|gramB rawBasis p q - rawEnc.mid p q| ≤ rawEnc.rad p q`).
    3. Upper-triangular (`i ≤ j`, `1176` entries) nearest-integer rounding of `U^T rawEnc.mid U` to `B_Z`.
    4. Upper-triangular radius budget `scale_B * congruenceRad U rawEnc.rad i j ≤ 1 / 10000`. -/
theorem hB_approx_from_upper_congruence
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hRawAdm : ∀ i : Fin N, Admissible (polymathRegion50 (1 / 25)) (rawBasis i))
    (U : Nat → Nat → ℝ)
    (rawEnc : BallEnclosureB)
    (hRawEnclose : ∀ p < N, ∀ q < N, |gramB rawBasis p q - rawEnc.mid p q| ≤ rawEnc.rad p q)
    (hUpperRound : ∀ i < N, ∀ j < N, i ≤ j →
      |scale_B * matCongruence U rawEnc.mid i j - (B_Z i j : ℝ)| ≤ 1 / 2)
    (hUpperRad : ∀ i < N, ∀ j < N, i ≤ j →
      scale_B * congruenceRad U rawEnc.rad i j ≤ 1 / 10000) :
    ∀ i < N, ∀ j < N,
      |scale_B * gramB (basisChange rawBasis U) i j - (B_Z i j : ℝ)| ≤ 5001 / 10000 := by
  apply hB_approx_of_upper (basisChange rawBasis U) scale_B (5001 / 10000)
  intro i hi j hj hij
  have hCongEq := gramB_basisChange_eq (polymathRegion50 (1 / 25)) rawBasis hRawAdm U hi hj
  have hCongErr := congruence_error_bound_B U (gramB rawBasis) rawEnc.mid rawEnc.rad hRawEnclose i j
  rw [hCongEq]
  have hsplit : scale_B * matCongruence U (gramB rawBasis) i j - (B_Z i j : ℝ) =
      scale_B * (matCongruence U (gramB rawBasis) i j - matCongruence U rawEnc.mid i j) +
      (scale_B * matCongruence U rawEnc.mid i j - (B_Z i j : ℝ)) := by ring
  rw [hsplit]
  calc |scale_B * (matCongruence U (gramB rawBasis) i j - matCongruence U rawEnc.mid i j) +
        (scale_B * matCongruence U rawEnc.mid i j - (B_Z i j : ℝ))|
      ≤ |scale_B * (matCongruence U (gramB rawBasis) i j - matCongruence U rawEnc.mid i j)| +
        |scale_B * matCongruence U rawEnc.mid i j - (B_Z i j : ℝ)| := abs_add_le _ _
    _ = scale_B * |matCongruence U (gramB rawBasis) i j - matCongruence U rawEnc.mid i j| +
        |scale_B * matCongruence U rawEnc.mid i j - (B_Z i j : ℝ)| := by
        rw [abs_mul, abs_of_pos scale_B_pos]
    _ ≤ scale_B * congruenceRad U rawEnc.rad i j + 1 / 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hCongErr scale_B_pos.le)
          (hUpperRound i hi j hj hij)
    _ ≤ 1 / 10000 + 1 / 2 := add_le_add (hUpperRad i hi j hj hij) (le_refl _)
    _ = 5001 / 10000 := by norm_num

#print axioms B_Z_sym
#print axioms gramB_sym
#print axioms budget_5001_10000
#print axioms hB_approx_of_upper
#print axioms hB_approx_of_ball_enclosure
#print axioms hB_approx_of_disc_ball_round
#print axioms gramB_basisChange_eq
#print axioms congruence_error_bound_B
#print axioms hB_approx_from_upper_congruence

end TwinPrimesOptim.Polymath8bBridgeApproxB
