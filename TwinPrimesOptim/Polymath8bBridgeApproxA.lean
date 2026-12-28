import Polymath8bRealSpec
import Polymath8bRealAnalytic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polymath8b Real dim=48 (N=65536) — Reduction of `hA_approx` (Wave 7, Atomic Field 2/3)

Isolated Mathlib module (`DR-09`): imports ONLY `Polymath8bRealSpec`, `Polymath8bRealAnalytic`,
and Mathlib (NEVER `Polymath8bRealData` or `Polymath8bRealCert`).
Does NOT modify `Polymath8bRealAnalytic.lean` or `Polymath8bRealEndToEnd.lean`.
Zero `sorry`, zero `native_decide`, zero custom axioms.

## What is PROUVÉ here (discharged in Lean 4 + Mathlib)
1. `transformedBasis` and `Admissible_transformedBasis`: applying any real `48×48` matrix `U`
   to an admissible raw basis preserves `Admissible R`.
2. `marginal50_transformedBasis` and `gramA_transformedBasis_eq`: exact congruence identity
   `gramA (transformedBasis rawBasis U) i j = ∑ l, ∑ l', U l i * U l' j * gramA rawBasis l l'`
   for the concrete 50D continuous Lebesgue functional `I50` / `gramA`.
3. `abs_round_half_sub_le`: `|x - (⌊x + 1/2⌋ : ℝ)| ≤ 1 / 2`.
4. `abs_scale_sub_round_le`: ball enclosure `|a - mid| ≤ rad` + nearest-integer rounding
   `|S * mid - z| ≤ 1/2` + `S * rad ≤ 1/10000` implies `|S * a - z| ≤ 5001/10000`.
5. `abs_congr_sub_le`: rigorous entrywise ball-error propagation through `U^T A U`.
6. `hA_approx_of_raw_ball_and_round`, `hA_approx_of_ap_ball_and_round`,
   `hA_approx_scale34_of_raw_ball_and_round`, `hA_approx_scale34_of_floor_half`:
   exact reduction theorems yielding the exact type of `Polymath8bAnalyticBridgeHyp.hA_approx`:
   `∀ i < N, ∀ j < N, |S * gramA basis i j - (A_Z i j : ℝ)| ≤ 5001 / 10000`.
7. `scale34_mul_max_rad_A_prime_le`: verifies `2^34 * (7117 / 10^42) ≤ 1 / 10000`
   (matching the `max_rad(A') = 7.117e-39` cited in `Polymath8bRealData.lean:6`).

## What remains NON PROUVÉ (not formalized in Lean 4; missing data/proofs on disk)
To instantiate `hA_approx_scale34_of_raw_ball_and_round` unconditionally for `A_Z` of
`Polymath8bRealData.lean`, the following external items are still missing:
- The `48×48` dyadic basis-change matrix `U` is not exported in `Polymath8bRealData.lean`.
- The raw 192-bit ball matrices `a_ball` / `ap_ball` and grid arrays (`g_mat`, `h_arr`,
  `psi_arr`, `wkm1`) are not exported to Lean 4.
- Soundness of `gen_polymath8b_real_cert.rs` (192-bit `Ball` arithmetic, 7-prime NTT + CRT,
  and continuous-to-discrete 50D Lebesgue quadrature for `gramA rawBasis`) is not formalized
  in Lean 4.
-/

namespace TwinPrimesOptim.Polymath8bBridgeApproxA

open Finset MeasureTheory
open TwinPrimesOptim.Polymath8bRealSpec
open TwinPrimesOptim.Polymath8bRealAnalytic

set_option autoImplicit false

/-- Quantization scale `S = 2^34` used in `gen_polymath8b_real_cert.rs:1085`. -/
noncomputable abbrev scale34 : ℝ := (2 : ℝ) ^ 34

theorem hscale34_pos : 0 < scale34 := by
  unfold scale34
  norm_num

/-- Target entrywise error bound matching `Polymath8bRealEndToEnd.eps_AB`. -/
noncomputable abbrev eps_AB : ℝ := 5001 / 10000

/-- Transformed basis obtained by applying matrix `U` to `rawBasis`:
    `basis_i(t) = ∑_l U_{l, i} * rawBasis_l(t)`. -/
def transformedBasis
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ) (U : Fin N → Fin N → ℝ)
    (i : Fin N) (t : Fin 50 → ℝ) : ℝ :=
  ∑ l : Fin N, U l i * rawBasis l t

private lemma memLp_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (MemLp.zero : MemLp (0 : α → ℝ) 2 μ)
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (integrable_zero α ℝ μ)
  | insert a s ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Linearity of the 1D coordinate marginal `marginal50` under `transformedBasis`. -/
theorem marginal50_transformedBasis
    (R : Set (Fin 50 → ℝ))
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hraw : ∀ l : Fin N, Admissible R (rawBasis l))
    (U : Fin N → Fin N → ℝ) (i : Fin N) (m : Fin 50) (y : Fin 49 → ℝ) :
    marginal50 (transformedBasis rawBasis U i) m y =
      ∑ l : Fin N, U l i * marginal50 (rawBasis l) m y := by
  unfold marginal50 transformedBasis
  rw [integral_finsetSum Finset.univ
    (fun l _ => ((hraw l).slice_integrable m y).const_mul (U l i))]
  apply Finset.sum_congr rfl; intro l _
  exact integral_const_mul (U l i) _

/-- Basis transformation by any real `N×N` matrix `U` preserves `Admissible R`. -/
theorem Admissible_transformedBasis
    (R : Set (Fin 50 → ℝ))
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hraw : ∀ l : Fin N, Admissible R (rawBasis l))
    (U : Fin N → Fin N → ℝ) (i : Fin N) :
    Admissible R (transformedBasis rawBasis U i) where
  support_subset := by
    intro t ht
    unfold transformedBasis
    apply Finset.sum_eq_zero; intro l _
    rw [(hraw l).support_subset t ht, mul_zero]
  memLp_two := by
    unfold transformedBasis
    exact memLp_finset_sum_local Finset.univ
      (fun l _ => (hraw l).memLp_two.const_mul (U l i))
  slice_integrable := by
    intro m y
    unfold transformedBasis
    exact integrable_finset_sum_local Finset.univ
      (fun l _ => ((hraw l).slice_integrable m y).const_mul (U l i))
  marginal_memLp_two := by
    intro m
    have hfun : marginal50 (transformedBasis rawBasis U i) m =
        fun y => ∑ l : Fin N, U l i * marginal50 (rawBasis l) m y := by
      ext y
      exact marginal50_transformedBasis R rawBasis hraw U i m y
    rw [hfun]
    exact memLp_finset_sum_local Finset.univ
      (fun l _ => ((hraw l).marginal_memLp_two m).const_mul (U l i))

/-- Exact continuous congruence identity for the 50D Lebesgue Gram matrix `gramA`:
    `gramA (U^T · rawBasis) i j = ∑_l ∑_l' U_{l,i} U_{l',j} gramA rawBasis l l'`. -/
theorem gramA_transformedBasis_eq
    (R : Set (Fin 50 → ℝ))
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hraw : ∀ l : Fin N, Admissible R (rawBasis l))
    (U : Fin N → Fin N → ℝ) (i j : Fin N) :
    gramA (transformedBasis rawBasis U) i.val j.val =
      ∑ l : Fin N, ∑ l' : Fin N, U l i * U l' j * gramA rawBasis l.val l'.val := by
  unfold gramA
  simp only [i.isLt, j.isLt, dite_true, Fin.eta]
  have hterm : ∀ m : Fin 50,
      ∫ y : Fin 49 → ℝ,
        marginal50 (transformedBasis rawBasis U i) m y *
        marginal50 (transformedBasis rawBasis U j) m y =
      ∑ l : Fin N, ∑ l' : Fin N,
        (U l i * U l' j) *
          ∫ y : Fin 49 → ℝ, marginal50 (rawBasis l) m y * marginal50 (rawBasis l') m y := by
    intro m
    have hexpand :
        (fun y : Fin 49 → ℝ =>
          marginal50 (transformedBasis rawBasis U i) m y *
          marginal50 (transformedBasis rawBasis U j) m y) =
        fun y => ∑ l : Fin N, ∑ l' : Fin N,
          (U l i * U l' j) * (marginal50 (rawBasis l) m y * marginal50 (rawBasis l') m y) := by
      ext y
      rw [marginal50_transformedBasis R rawBasis hraw U i m y,
          marginal50_transformedBasis R rawBasis hraw U j m y,
          Finset.sum_mul]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l' _
      ring
    rw [hexpand]
    have hint : ∀ l l' : Fin N,
        Integrable (fun y : Fin 49 → ℝ =>
          (U l i * U l' j) * (marginal50 (rawBasis l) m y * marginal50 (rawBasis l') m y)) volume := by
      intro l l'
      have hmul : Integrable (marginal50 (rawBasis l) m * marginal50 (rawBasis l') m) volume :=
        ((hraw l).marginal_memLp_two m).integrable_mul ((hraw l').marginal_memLp_two m)
      exact hmul.const_mul (U l i * U l' j)
    rw [integral_finsetSum Finset.univ
      (fun l _ => integrable_finset_sum_local Finset.univ (fun l' _ => hint l l'))]
    apply Finset.sum_congr rfl; intro l _
    rw [integral_finsetSum Finset.univ (fun l' _ => hint l l')]
    apply Finset.sum_congr rfl; intro l' _
    exact integral_const_mul (U l i * U l' j) _
  have hsum_m :
      ∑ m : Fin 50,
        ∫ y : Fin 49 → ℝ,
          marginal50 (transformedBasis rawBasis U i) m y *
          marginal50 (transformedBasis rawBasis U j) m y =
      ∑ m : Fin 50, ∑ l : Fin N, ∑ l' : Fin N,
        (U l i * U l' j) *
          ∫ y : Fin 49 → ℝ, marginal50 (rawBasis l) m y * marginal50 (rawBasis l') m y :=
    Finset.sum_congr rfl (fun m _ => hterm m)
  rw [hsum_m, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l' _
  rw [← Finset.mul_sum]
  simp only [l.isLt, l'.isLt, dite_true, Fin.eta]

/-- Elementary nearest-integer rounding error bound: `|x - ⌊x + 1/2⌋| ≤ 1 / 2`. -/
theorem abs_round_half_sub_le (x : ℝ) :
    |x - (⌊x + (1 / 2 : ℝ)⌋ : ℝ)| ≤ 1 / 2 := by
  have hle : (⌊x + (1 / 2 : ℝ)⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hlt : x + 1 / 2 < (⌊x + (1 / 2 : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- Ball-enclosure + rounding soundness lemma matching `eps_AB = 5001 / 10000`. -/
theorem abs_scale_sub_round_le {S a mid rad : ℝ} {z : Int}
    (hS : 0 < S)
    (hball : |a - mid| ≤ rad)
    (hround : |S * mid - (z : ℝ)| ≤ 1 / 2)
    (hrad : S * rad ≤ 1 / 10000) :
    |S * a - (z : ℝ)| ≤ eps_AB := by
  have htri : |S * a - (z : ℝ)| ≤ |S * a - S * mid| + |S * mid - (z : ℝ)| := by
    have := abs_sub_le (S * a) (S * mid) (z : ℝ)
    linarith
  have hdiff : |S * a - S * mid| = S * |a - mid| := by
    rw [← mul_sub, abs_mul, abs_of_pos hS]
  have h1 : S * |a - mid| ≤ S * rad := mul_le_mul_of_nonneg_left hball hS.le
  unfold eps_AB
  linarith

/-- Rigorous entrywise ball-error propagation through the congruence `U^T A U`. -/
theorem abs_congr_sub_le
    (R : Set (Fin 50 → ℝ))
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hraw : ∀ l : Fin N, Admissible R (rawBasis l))
    (U : Fin N → Fin N → ℝ)
    (a_mid a_rad : Fin N → Fin N → ℝ)
    (hraw_ball : ∀ l l' : Fin N, |gramA rawBasis l.val l'.val - a_mid l l'| ≤ a_rad l l')
    (i j : Fin N) :
    |gramA (transformedBasis rawBasis U) i.val j.val -
      ∑ l : Fin N, ∑ l' : Fin N, U l i * U l' j * a_mid l l'| ≤
    ∑ l : Fin N, ∑ l' : Fin N, |U l i| * |U l' j| * a_rad l l' := by
  rw [gramA_transformedBasis_eq R rawBasis hraw U i j]
  have hsub :
      (∑ l : Fin N, ∑ l' : Fin N, U l i * U l' j * gramA rawBasis l.val l'.val) -
      (∑ l : Fin N, ∑ l' : Fin N, U l i * U l' j * a_mid l l') =
      ∑ l : Fin N, ∑ l' : Fin N, U l i * U l' j * (gramA rawBasis l.val l'.val - a_mid l l') := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l' _
    ring
  rw [hsub]
  calc |∑ l : Fin N, ∑ l' : Fin N,
          U l i * U l' j * (gramA rawBasis l.val l'.val - a_mid l l')|
      ≤ ∑ l : Fin N, |∑ l' : Fin N,
          U l i * U l' j * (gramA rawBasis l.val l'.val - a_mid l l')| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin N, ∑ l' : Fin N,
          |U l i * U l' j * (gramA rawBasis l.val l'.val - a_mid l l')| :=
        Finset.sum_le_sum (fun l _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ l : Fin N, ∑ l' : Fin N,
          |U l i| * |U l' j| * |gramA rawBasis l.val l'.val - a_mid l l'| := by
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro l' _
        rw [abs_mul, abs_mul]
    _ ≤ ∑ l : Fin N, ∑ l' : Fin N, |U l i| * |U l' j| * a_rad l l' := by
        apply Finset.sum_le_sum; intro l _
        apply Finset.sum_le_sum; intro l' _
        exact mul_le_mul_of_nonneg_left (hraw_ball l l')
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Master reduction for `Polymath8bAnalyticBridgeHyp.hA_approx` from a raw ball enclosure
    `(a_mid, a_rad)` and an exact congruence `U` plus rounding bounds. -/
theorem hA_approx_of_raw_ball_and_round
    (R : Set (Fin 50 → ℝ))
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hraw : ∀ l : Fin N, Admissible R (rawBasis l))
    (U : Fin N → Fin N → ℝ)
    (a_mid a_rad : Fin N → Fin N → ℝ)
    (A_Z : Nat → Nat → Int)
    (S : ℝ) (hS : 0 < S)
    (hraw_ball : ∀ l l' : Fin N, |gramA rawBasis l.val l'.val - a_mid l l'| ≤ a_rad l l')
    (hround : ∀ i j : Fin N,
      |S * (∑ l : Fin N, ∑ l' : Fin N, U l i * U l' j * a_mid l l') - (A_Z i.val j.val : ℝ)| ≤ 1 / 2)
    (hrad : ∀ i j : Fin N,
      S * (∑ l : Fin N, ∑ l' : Fin N, |U l i| * |U l' j| * a_rad l l') ≤ 1 / 10000) :
    ∀ i < N, ∀ j < N,
      |S * gramA (transformedBasis rawBasis U) i j - (A_Z i j : ℝ)| ≤ eps_AB := by
  intro i hi j hj
  exact abs_scale_sub_round_le hS
    (abs_congr_sub_le R rawBasis hraw U a_mid a_rad hraw_ball ⟨i, hi⟩ ⟨j, hj⟩)
    (hround ⟨i, hi⟩ ⟨j, hj⟩)
    (hrad ⟨i, hi⟩ ⟨j, hj⟩)

/-- Direct reduction for `Polymath8bAnalyticBridgeHyp.hA_approx` from an entrywise transformed
    ball enclosure `(ap_mid, ap_rad)` (matching `ap_ball` in `gen_polymath8b_real_cert.rs`). -/
theorem hA_approx_of_ap_ball_and_round
    (basis : Fin N → (Fin 50 → ℝ) → ℝ)
    (ap_mid ap_rad : Fin N → Fin N → ℝ)
    (A_Z : Nat → Nat → Int)
    (S : ℝ) (hS : 0 < S)
    (hball : ∀ i j : Fin N, |gramA basis i.val j.val - ap_mid i j| ≤ ap_rad i j)
    (hround : ∀ i j : Fin N, |S * ap_mid i j - (A_Z i.val j.val : ℝ)| ≤ 1 / 2)
    (hrad : ∀ i j : Fin N, S * ap_rad i j ≤ 1 / 10000) :
    ∀ i < N, ∀ j < N, |S * gramA basis i j - (A_Z i j : ℝ)| ≤ eps_AB := by
  intro i hi j hj
  exact abs_scale_sub_round_le hS
    (hball ⟨i, hi⟩ ⟨j, hj⟩)
    (hround ⟨i, hi⟩ ⟨j, hj⟩)
    (hrad ⟨i, hi⟩ ⟨j, hj⟩)

/-- Specialization of `hA_approx_of_raw_ball_and_round` to `S = 2^34` and `R = polymathRegion50 (1/25)`. -/
theorem hA_approx_scale34_of_raw_ball_and_round
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ)
    (hraw : ∀ l : Fin N, Admissible (polymathRegion50 (1 / 25)) (rawBasis l))
    (U : Fin N → Fin N → ℝ)
    (a_mid a_rad : Fin N → Fin N → ℝ)
    (A_Z : Nat → Nat → Int)
    (hraw_ball : ∀ l l' : Fin N, |gramA rawBasis l.val l'.val - a_mid l l'| ≤ a_rad l l')
    (hround : ∀ i j : Fin N,
      |scale34 * (∑ l : Fin N, ∑ l' : Fin N, U l i * U l' j * a_mid l l') - (A_Z i.val j.val : ℝ)| ≤ 1 / 2)
    (hrad : ∀ i j : Fin N,
      scale34 * (∑ l : Fin N, ∑ l' : Fin N, |U l i| * |U l' j| * a_rad l l') ≤ 1 / 10000) :
    ∀ i < N, ∀ j < N,
      |scale34 * gramA (transformedBasis rawBasis U) i j - (A_Z i j : ℝ)| ≤ eps_AB :=
  hA_approx_of_raw_ball_and_round (polymathRegion50 (1 / 25)) rawBasis hraw U a_mid a_rad A_Z
    scale34 hscale34_pos hraw_ball hround hrad

/-- Specialization when `A_Z i j = ⌊scale34 * ap_mid i j + 1/2⌋` (nearest-integer rounding). -/
theorem hA_approx_scale34_of_floor_half
    (basis : Fin N → (Fin 50 → ℝ) → ℝ)
    (ap_mid ap_rad : Fin N → Fin N → ℝ)
    (A_Z : Nat → Nat → Int)
    (hball : ∀ i j : Fin N, |gramA basis i.val j.val - ap_mid i j| ≤ ap_rad i j)
    (hA_def : ∀ i j : Fin N, A_Z i.val j.val = ⌊scale34 * ap_mid i j + (1 / 2 : ℝ)⌋)
    (hrad : ∀ i j : Fin N, scale34 * ap_rad i j ≤ 1 / 10000) :
    ∀ i < N, ∀ j < N, |scale34 * gramA basis i j - (A_Z i j : ℝ)| ≤ eps_AB := by
  refine hA_approx_of_ap_ball_and_round basis ap_mid ap_rad A_Z scale34 hscale34_pos hball ?_ hrad
  intro i j
  rw [hA_def i j]
  exact abs_round_half_sub_le (scale34 * ap_mid i j)

/-- Exact arithmetic check matching `max_rad(A') = 7.117e-39` cited in `Polymath8bRealData.lean:6`:
    `2^34 * (7117 / 10^42) ≤ 1 / 10000`. -/
theorem scale34_mul_max_rad_A_prime_le :
    scale34 * ((7117 : ℝ) / (10 : ℝ) ^ 42) ≤ 1 / 10000 := by
  unfold scale34
  norm_num

#print axioms Admissible_transformedBasis
#print axioms gramA_transformedBasis_eq
#print axioms abs_round_half_sub_le
#print axioms abs_scale_sub_round_le
#print axioms abs_congr_sub_le
#print axioms hA_approx_of_raw_ball_and_round
#print axioms hA_approx_of_ap_ball_and_round
#print axioms hA_approx_scale34_of_raw_ball_and_round
#print axioms hA_approx_scale34_of_floor_half
#print axioms scale34_mul_max_rad_A_prime_le

end TwinPrimesOptim.Polymath8bBridgeApproxA
