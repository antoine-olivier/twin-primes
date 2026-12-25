import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Smooth-Cutoff Convolution Minorant `K_0` and Weighted Ratio Cauchy–Schwarz

Formalizes the algebraic Selberg-minorant and weighted ratio Cauchy–Schwarz core of
Sections 7–9 of Jihao Liu (`liuxiv:2612.0029v6`, Propositions 9.4, 9.6, 9.9, 9.10):

1. **Convex-combination minorant `K_0`** (Propositions 9.4 & 9.6, pp. 84–86):
   - `minorantK0`: `∑ m : Fin n, κ m * k m N`.
   - `minorantK0_ge_floor`: single-component floor `κ m0 ≥ 1 / 125` and
     `k m0 N ≥ 699 / 10000` implies `minorantK0 κ k N ≥ 699 / 1250000`.
   - `minorantK0_upper_from_components`: convex combination upper bound on `M (minorantK0 κ k)`
     from component bounds `M (k m) ≤ normXiSq + err m`.
2. **Weighted Cauchy–Schwarz ratio inequality** (Propositions 9.9 & 9.10, p. 91):
   - `weighted_ratio_cauchy_schwarz`: for `ω ≥ 0` and `K0 > 0` on `S`,
     `(∑ n ∈ S, ω n * u n * z n * xi n) ^ 2 ≤ (∑ n ∈ S, ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2) * (∑ n ∈ S, ω n * K0 n * (xi n) ^ 2)`.
   - `weighted_ratio_am_gm`: completion-of-the-square / AM-GM deduction for `wstar > 0`.

@domain H1Record156
@role smooth-cutoff-convolution-minorant-cauchy
@status proved
@requires none
@provides minorantK0, minorantK0_ge_floor, minorantK0_upper_from_components, weighted_ratio_cauchy_schwarz, weighted_ratio_am_gm
@combines-with TwinPrimes.H1Record156.RowReplacementCauchy
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

open scoped BigOperators

noncomputable section

/-! ## 1. Convex-combination minorant `K_0` (Propositions 9.4 & 9.6) -/

/-- Convex-combination smooth-cutoff minorant `K_0(N) = ∑ m, κ m * k m N`
(Liu `liuxiv:2612.0029v6`, Propositions 9.4 & 9.6, pp. 84–86). -/
def minorantK0 {n : ℕ} (κ : Fin n → ℝ) (k : Fin n → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ m : Fin n, κ m * k m N

/-- Single-component floor bound for `minorantK0`: if all weights and components are
nonnegative and a designated component `m0` satisfies `κ m0 ≥ 1 / 125` and
`k m0 N ≥ 699 / 10000`, then `minorantK0 κ k N ≥ 699 / 1250000` (Liu's `.0699 / 125`). -/
theorem minorantK0_ge_floor {n : ℕ} (κ : Fin n → ℝ) (k : Fin n → ℕ → ℝ) (N : ℕ)
    (m0 : Fin n)
    (hκ_nonneg : ∀ m : Fin n, 0 ≤ κ m)
    (hk_nonneg : ∀ m : Fin n, 0 ≤ k m N)
    (hκ_m0 : κ m0 ≥ (1 : ℝ) / 125)
    (hk_m0 : k m0 N ≥ (699 : ℝ) / 10000) :
    minorantK0 κ k N ≥ (699 : ℝ) / 1250000 := by
  unfold minorantK0
  have hterm_nonneg : ∀ m : Fin n, 0 ≤ κ m * k m N := fun m =>
    mul_nonneg (hκ_nonneg m) (hk_nonneg m)
  have hsingle : κ m0 * k m0 N ≤ ∑ m : Fin n, κ m * k m N :=
    Finset.single_le_sum (fun m _ => hterm_nonneg m) (Finset.mem_univ m0)
  have hprod : ((1 : ℝ) / 125) * ((699 : ℝ) / 10000) ≤ κ m0 * k m0 N :=
    mul_le_mul hκ_m0 hk_m0 (by norm_num) (hκ_nonneg m0)
  have hconst : (699 : ℝ) / 1250000 = ((1 : ℝ) / 125) * ((699 : ℝ) / 10000) := by norm_num
  linarith

/-- Convex-combination upper bound for a linear functional `M` on `minorantK0 κ k`:
if `κ ≥ 0`, `∑ m, κ m = 1`, `M (minorantK0 κ k) = ∑ m, κ m * M (k m)`, and each component
satisfies `M (k m) ≤ normXiSq + err m`, then `M (minorantK0 κ k) ≤ normXiSq + ∑ m, κ m * err m`. -/
theorem minorantK0_upper_from_components {n : ℕ} (κ : Fin n → ℝ) (k : Fin n → ℕ → ℝ)
    (M : (ℕ → ℝ) → ℝ) (normXiSq : ℝ) (err : Fin n → ℝ)
    (hκ_nonneg : ∀ m : Fin n, 0 ≤ κ m)
    (hκ_sum : ∑ m : Fin n, κ m = 1)
    (hM_lin : M (minorantK0 κ k) = ∑ m : Fin n, κ m * M (k m))
    (hM_comp : ∀ m : Fin n, M (k m) ≤ normXiSq + err m) :
    M (minorantK0 κ k) ≤ normXiSq + ∑ m : Fin n, κ m * err m := by
  rw [hM_lin]
  calc
    ∑ m : Fin n, κ m * M (k m)
        ≤ ∑ m : Fin n, κ m * (normXiSq + err m) :=
          Finset.sum_le_sum fun m _ =>
            mul_le_mul_of_nonneg_left (hM_comp m) (hκ_nonneg m)
    _ = ∑ m : Fin n, (κ m * normXiSq + κ m * err m) :=
          Finset.sum_congr rfl fun m _ => by ring
    _ = (∑ m : Fin n, κ m * normXiSq) + ∑ m : Fin n, κ m * err m :=
          Finset.sum_add_distrib
    _ = (∑ m : Fin n, κ m) * normXiSq + ∑ m : Fin n, κ m * err m := by
          rw [← Finset.sum_mul]
    _ = normXiSq + ∑ m : Fin n, κ m * err m := by
          rw [hκ_sum, one_mul]

/-! ## 2. Weighted Cauchy–Schwarz ratio inequality (Propositions 9.9 & 9.10) -/

/-- Weighted Cauchy–Schwarz ratio inequality (Liu `liuxiv:2612.0029v6`, Proposition 9.9, p. 91):
for any finite set `S`, nonnegative weights `ω`, and positive minorant `K0` on `S`,
`(∑ n ∈ S, ω n * u n * z n * xi n) ^ 2 ≤ (∑ n ∈ S, ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2) * (∑ n ∈ S, ω n * K0 n * (xi n) ^ 2)`. -/
theorem weighted_ratio_cauchy_schwarz {α : Type*} (S : Finset α) (ω K0 u z xi : α → ℝ)
    (hω : ∀ n ∈ S, 0 ≤ ω n) (hK0 : ∀ n ∈ S, 0 < K0 n) :
    (∑ n ∈ S, ω n * u n * z n * xi n) ^ 2 ≤
      (∑ n ∈ S, ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2) *
        (∑ n ∈ S, ω n * K0 n * (xi n) ^ 2) := by
  let f : α → ℝ := fun n => Real.sqrt (ω n / K0 n) * u n * z n
  let g : α → ℝ := fun n => Real.sqrt (ω n * K0 n) * xi n
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S f g
  have hfg : ∑ n ∈ S, f n * g n = ∑ n ∈ S, ω n * u n * z n * xi n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only [f, g]
    have hωn : 0 ≤ ω n := hω n hn
    have hK0n : 0 < K0 n := hK0 n hn
    have hdiv_nonneg : 0 ≤ ω n / K0 n := div_nonneg hωn hK0n.le
    have hsqrt_mul :
        Real.sqrt (ω n / K0 n) * Real.sqrt (ω n * K0 n) = ω n := by
      rw [← Real.sqrt_mul hdiv_nonneg]
      have hprod : (ω n / K0 n) * (ω n * K0 n) = (ω n) ^ 2 := by
        calc
          (ω n / K0 n) * (ω n * K0 n)
              = ω n * (ω n / K0 n * K0 n) := by ring
          _ = ω n * ω n := by rw [div_mul_cancel₀ _ hK0n.ne']
          _ = (ω n) ^ 2 := by ring
      rw [hprod, Real.sqrt_sq hωn]
    calc
      (Real.sqrt (ω n / K0 n) * u n * z n) * (Real.sqrt (ω n * K0 n) * xi n)
          = (Real.sqrt (ω n / K0 n) * Real.sqrt (ω n * K0 n)) * u n * z n * xi n := by ring
      _ = ω n * u n * z n * xi n := by rw [hsqrt_mul]
  have hf2 : ∑ n ∈ S, (f n) ^ 2 = ∑ n ∈ S, ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only [f]
    have hdiv_nonneg : 0 ≤ ω n / K0 n := div_nonneg (hω n hn) (hK0 n hn).le
    calc
      (Real.sqrt (ω n / K0 n) * u n * z n) ^ 2
          = (Real.sqrt (ω n / K0 n)) ^ 2 * (u n) ^ 2 * (z n) ^ 2 := by ring
      _ = (ω n / K0 n) * (u n) ^ 2 * (z n) ^ 2 := by rw [Real.sq_sqrt hdiv_nonneg]
      _ = ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2 := by ring
  have hg2 : ∑ n ∈ S, (g n) ^ 2 = ∑ n ∈ S, ω n * K0 n * (xi n) ^ 2 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only [g]
    have hmul_nonneg : 0 ≤ ω n * K0 n := mul_nonneg (hω n hn) (hK0 n hn).le
    calc
      (Real.sqrt (ω n * K0 n) * xi n) ^ 2
          = (Real.sqrt (ω n * K0 n)) ^ 2 * (xi n) ^ 2 := by ring
      _ = (ω n * K0 n) * (xi n) ^ 2 := by rw [Real.sq_sqrt hmul_nonneg]
      _ = ω n * K0 n * (xi n) ^ 2 := by ring
  rw [hfg, hf2, hg2] at hCS
  exact hCS

/-- Weighted AM-GM / completion-of-the-square lower bound deduced from
`weighted_ratio_cauchy_schwarz`: for any `wstar > 0`,
`2 * ∑ n ∈ S, ω n * u n * z n * xi n ≥ -wstar * (∑ n ∈ S, ω n * K0 n * (xi n) ^ 2) - (1 / wstar) * (∑ n ∈ S, ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2)`. -/
theorem weighted_ratio_am_gm {α : Type*} (S : Finset α) (ω K0 u z xi : α → ℝ)
    (wstar : ℝ) (hw : 0 < wstar)
    (hω : ∀ n ∈ S, 0 ≤ ω n) (hK0 : ∀ n ∈ S, 0 < K0 n) :
    2 * ∑ n ∈ S, ω n * u n * z n * xi n ≥
      -wstar * (∑ n ∈ S, ω n * K0 n * (xi n) ^ 2) -
        (1 / wstar) * (∑ n ∈ S, ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2) := by
  set A : ℝ := ∑ n ∈ S, ω n * ((u n) ^ 2 / K0 n) * (z n) ^ 2
  set B : ℝ := ∑ n ∈ S, ω n * K0 n * (xi n) ^ 2
  set C : ℝ := ∑ n ∈ S, ω n * u n * z n * xi n
  have hA : 0 ≤ A := Finset.sum_nonneg fun n hn =>
    mul_nonneg (mul_nonneg (hω n hn) (div_nonneg (sq_nonneg _) (hK0 n hn).le)) (sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun n hn =>
    mul_nonneg (mul_nonneg (hω n hn) (hK0 n hn).le) (sq_nonneg _)
  have hCS : C ^ 2 ≤ A * B := weighted_ratio_cauchy_schwarz S ω K0 u z xi hω hK0
  have hnegC_sq : (-C) ^ 2 ≤ A * B := by
    rw [neg_sq]
    exact hCS
  have hC_ge : -(Real.sqrt A * Real.sqrt B) ≤ C := by
    have hnegC_le : -C ≤ Real.sqrt A * Real.sqrt B := by
      rw [← Real.sqrt_mul hA]
      exact Real.le_sqrt_of_sq_le hnegC_sq
    linarith
  have hsq : 0 ≤ (wstar * Real.sqrt B - Real.sqrt A) ^ 2 / wstar :=
    div_nonneg (sq_nonneg _) hw.le
  have hid :
      (wstar * Real.sqrt B - Real.sqrt A) ^ 2 / wstar =
        wstar * B + (1 / wstar) * A - 2 * (Real.sqrt A * Real.sqrt B) := by
    have hinv : wstar * (1 / wstar) = 1 := mul_one_div_cancel hw.ne'
    have hsqA : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA
    have hsqB : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB
    calc
      (wstar * Real.sqrt B - Real.sqrt A) ^ 2 / wstar
          = (wstar * Real.sqrt B - Real.sqrt A) ^ 2 * (1 / wstar) := div_eq_mul_one_div _ _
      _ = wstar * (wstar * (1 / wstar)) * (Real.sqrt B) ^ 2 +
            (1 / wstar) * (Real.sqrt A) ^ 2 -
            2 * (wstar * (1 / wstar)) * (Real.sqrt A * Real.sqrt B) := by ring
      _ = wstar * B + (1 / wstar) * A - 2 * (Real.sqrt A * Real.sqrt B) := by
            rw [hinv, hsqA, hsqB]
            ring
  linarith

end

#print axioms minorantK0_ge_floor
#print axioms minorantK0_upper_from_components
#print axioms weighted_ratio_cauchy_schwarz
#print axioms weighted_ratio_am_gm

end TwinPrimes.H1Record156
