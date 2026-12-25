import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Vaughan's Identity

Formalizes Vaughan's identity in Dirichlet convolution and as a weighted finite
sum decomposition over `Finset.Icc 1 N` (`0 sorry`, standard axioms only),
serving as the foundational splitting for Bombieri–Vinogradov and additive
large-sieve bounds.

Main results:
1. `truncLe`, `truncGt`, `truncLe_add_truncGt`: sharp cutoff truncations of
   arithmetic functions and their exact partition identity.
2. `vaughan_identity`: exact Dirichlet-convolution identity for `vonMangoldt`
   at arbitrary cutoffs `U, V : ℕ`.
3. `truncGt_moebius_mul_zeta_eq_zero`: Type II coefficient vanishing
   `(truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k = 0` for `1 ≤ U` and `k ≤ U`.
4. `sum_vonMangoldt_smul_vaughan`, `sum_vonMangoldt_mul_vaughan`, and
   `sum_vonMangoldt_complex_vaughan`: weighted finite-sum decompositions of
   `∑ n ∈ Finset.Icc 1 N, vonMangoldt n * f n` into four finite sums
   (small `n ≤ V`, Type I `log`, Type I bilinear `d ≤ U * V`, and Type II `k > U, m > V`).

@domain AnalyticFoundations
@role vaughan-identity
@status proved
@requires none
@provides truncLe, truncGt, truncLe_add_truncGt, vaughan_identity, truncGt_mul_zeta_eq_zero_of_le, truncGt_moebius_mul_zeta_eq_zero, sum_vonMangoldt_smul_vaughan, sum_vonMangoldt_mul_vaughan, sum_vonMangoldt_complex_vaughan
@combines-with LargeSieveAdditive, BombieriVinogradov
-/

namespace TwinPrimes.AnalyticFoundations.VaughanIdentity

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable section

/-! ## 1. Sharp Cutoff Truncations -/

/-- Lower truncation of an arithmetic function to `n ≤ U`. -/
def truncLe (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- Upper truncation of an arithmetic function to `U < n`. -/
def truncGt (f : ArithmeticFunction ℝ) (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then f n else 0, by simp⟩

@[simp]
theorem truncLe_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    truncLe f U n = if n ≤ U then f n else 0 :=
  rfl

@[simp]
theorem truncGt_apply (f : ArithmeticFunction ℝ) (U n : ℕ) :
    truncGt f U n = if U < n then f n else 0 :=
  rfl

theorem truncLe_eq_zero_of_lt {f : ArithmeticFunction ℝ} {U n : ℕ} (h : U < n) :
    truncLe f U n = 0 := by
  simp [truncLe_apply, not_le.mpr h]

theorem truncGt_eq_zero_of_le {f : ArithmeticFunction ℝ} {U n : ℕ} (h : n ≤ U) :
    truncGt f U n = 0 := by
  simp [truncGt_apply, not_lt.mpr h]

theorem truncLe_add_truncGt (f : ArithmeticFunction ℝ) (U : ℕ) :
    truncLe f U + truncGt f U = f := by
  ext n
  simp only [ArithmeticFunction.add_apply, truncLe_apply, truncGt_apply]
  split_ifs with h1 h2
  · omega
  · exact add_zero (f n)
  · exact zero_add (f n)
  · omega

/-! ## 2. Exact Vaughan Identity in Dirichlet Convolution -/

/-- Exact Vaughan identity in the Dirichlet ring `ArithmeticFunction ℝ`
for arbitrary cutoffs `U, V : ℕ`. -/
theorem vaughan_identity (U V : ℕ) :
    vonMangoldt =
      truncLe vonMangoldt V +
        (truncLe (moebius : ArithmeticFunction ℝ) U) * ArithmeticFunction.log -
        (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) * zeta +
        (truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V) * zeta := by
  have hμ : truncGt (moebius : ArithmeticFunction ℝ) U =
      (moebius : ArithmeticFunction ℝ) - truncLe (moebius : ArithmeticFunction ℝ) U :=
    eq_sub_of_add_eq' (truncLe_add_truncGt (moebius : ArithmeticFunction ℝ) U)
  have hΛ : truncGt vonMangoldt V = vonMangoldt - truncLe vonMangoldt V :=
    eq_sub_of_add_eq' (truncLe_add_truncGt vonMangoldt V)
  rw [hμ, hΛ]
  have hμζ : (moebius : ArithmeticFunction ℝ) * zeta = 1 := coe_moebius_mul_coe_zeta
  have hΛζ : vonMangoldt * zeta = ArithmeticFunction.log := vonMangoldt_mul_zeta
  have hexpand :
      (((moebius : ArithmeticFunction ℝ) - truncLe (moebius : ArithmeticFunction ℝ) U) *
          (vonMangoldt - truncLe vonMangoldt V)) * zeta =
        ((moebius : ArithmeticFunction ℝ) * zeta) * vonMangoldt -
          ((moebius : ArithmeticFunction ℝ) * zeta) * truncLe vonMangoldt V -
          truncLe (moebius : ArithmeticFunction ℝ) U * (vonMangoldt * zeta) +
          (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) * zeta := by
    ring
  rw [hexpand, hμζ, hΛζ]
  ring

/-! ## 3. Type II Coefficient Vanishing -/

/-- General Type II vanishing: `(truncGt g U * zeta) k = 0` whenever `k ≤ U`. -/
theorem truncGt_mul_zeta_eq_zero_of_le (g : ArithmeticFunction ℝ) {U k : ℕ} (hk : k ≤ U) :
    (truncGt g U * zeta) k = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  have ⟨hdk_dvd, hk0⟩ := Nat.mem_divisors.mp hd
  have hdk : d ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk_dvd
  exact truncGt_eq_zero_of_le (hdk.trans hk)

/-- Type II coefficient vanishing for Möbius: for `1 ≤ U` and `k ≤ U`,
`(truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k = 0`. -/
theorem truncGt_moebius_mul_zeta_eq_zero {U k : ℕ} (_hU : 1 ≤ U) (hk : k ≤ U) :
    (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k = 0 :=
  truncGt_mul_zeta_eq_zero_of_le (moebius : ArithmeticFunction ℝ) hk

/-! ## 4. Weighted Finite-Sum Decomposition -/

private theorem truncLe_mul_truncLe_eq_zero_of_lt
    (g₁ g₂ : ArithmeticFunction ℝ) {U V d : ℕ} (hd : U * V < d) :
    (truncLe g₁ U * truncLe g₂ V) d = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx_mul : x.1 * x.2 = d := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases hx1 : x.1 ≤ U
  · have hx2 : V < x.2 := by
      by_contra hle
      have hmul : x.1 * x.2 ≤ U * V := Nat.mul_le_mul hx1 (not_lt.mp hle)
      omega
    rw [truncLe_eq_zero_of_lt hx2, mul_zero]
  · rw [truncLe_eq_zero_of_lt (not_le.mp hx1), zero_mul]

private theorem sum_Icc_mul_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (g₁ g₂ : ArithmeticFunction ℝ) (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (g₁ * g₂) n • f n =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), (g₁ d * g₂ m) • f (d * m) := by
  have hlhs :
      ∑ n ∈ Finset.Icc 1 N, (g₁ * g₂) n • f n =
        ∑ n ∈ Finset.Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, (g₁ x.1 * g₂ x.2) • f (x.1 * x.2) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
  rw [hlhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => ⟨p.2.1, p.2.2⟩)
    (fun q => ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hx⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hdm, hn0⟩
    have hd0 : p.2.1 ≠ 0 := fun h => hn0 (by rw [← hdm, h, zero_mul])
    have hm0 : p.2.2 ≠ 0 := fun h => hn0 (by rw [← hdm, h, mul_zero])
    have hd1 : 1 ≤ p.2.1 := Nat.pos_of_ne_zero hd0
    have hm1 : 1 ≤ p.2.2 := Nat.pos_of_ne_zero hm0
    have hdN : p.2.1 ≤ N := by
      have : p.2.1 ≤ p.2.1 * p.2.2 := Nat.le_mul_of_pos_right p.2.1 hm1
      omega
    have hmN : p.2.2 ≤ N / p.2.1 := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm, hdm]; exact hnN)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdN⟩, Finset.mem_Icc.mpr ⟨hm1, hmN⟩⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hd, hm⟩
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hmul1 : 1 ≤ q.1 * q.2 := Nat.mul_pos hd1 hm1
    have hmulN : q.1 * q.2 ≤ N :=
      (Nat.mul_le_mul_left q.1 hmN).trans (Nat.mul_div_le N q.1)
    have hmul0 : q.1 * q.2 ≠ 0 := by omega
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hmul1, hmulN⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hmul0⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hx⟩
    have hdm : p.2.1 * p.2.2 = p.1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
    cases p with
    | mk n x =>
      cases x with
      | mk d m =>
        simp only at hdm
        simp [hdm]
  · intro q _
    cases q
    rfl
  · intro p _
    rfl

/-- Weighted finite-sum Vaughan decomposition for any `ℝ`-module target `M`. -/
theorem sum_vonMangoldt_smul_vaughan {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : ℕ → M) (N U V : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, vonMangoldt n • f n =
      ∑ n ∈ Finset.Icc 1 (min N V), vonMangoldt n • f n +
      ∑ d ∈ Finset.Icc 1 (min N U),
        (moebius d : ℝ) • ∑ m ∈ Finset.Icc 1 (N / d), Real.log m • f (d * m) -
      ∑ d ∈ Finset.Icc 1 (min N (U * V)),
        (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) d •
          ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) +
      ∑ k ∈ Finset.Icc (U + 1) N,
        (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k •
          ∑ m ∈ Finset.Icc (V + 1) (N / k), vonMangoldt m • f (k * m) := by
  have hv := vaughan_identity U V
  have hlhs :
      ∑ n ∈ Finset.Icc 1 N, vonMangoldt n • f n =
        ∑ n ∈ Finset.Icc 1 N, truncLe vonMangoldt V n • f n +
        ∑ n ∈ Finset.Icc 1 N,
          ((truncLe (moebius : ArithmeticFunction ℝ) U) * ArithmeticFunction.log) n • f n -
        ∑ n ∈ Finset.Icc 1 N,
          ((truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) * zeta) n • f n +
        ∑ n ∈ Finset.Icc 1 N,
          ((truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V) * zeta) n • f n := by
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        vonMangoldt n • f n =
          truncLe vonMangoldt V n • f n +
          ((truncLe (moebius : ArithmeticFunction ℝ) U) * ArithmeticFunction.log) n • f n -
          ((truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) * zeta) n • f n +
          ((truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V) * zeta) n • f n := by
      intro n _
      have hn :
          vonMangoldt n =
            truncLe vonMangoldt V n +
            ((truncLe (moebius : ArithmeticFunction ℝ) U) * ArithmeticFunction.log) n -
            ((truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) * zeta) n +
            ((truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V) * zeta) n := by
        have hvn := DFunLike.congr_fun hv n
        simpa only [ArithmeticFunction.add_apply, sub_eq_add_neg, ArithmeticFunction.neg_apply] using
          hvn
      rw [hn, add_smul, sub_smul, add_smul]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  have h1 :
      ∑ n ∈ Finset.Icc 1 N, truncLe vonMangoldt V n • f n =
        ∑ n ∈ Finset.Icc 1 (min N V), vonMangoldt n • f n := by
    have hcongr :
        ∑ n ∈ Finset.Icc 1 (min N V), vonMangoldt n • f n =
          ∑ n ∈ Finset.Icc 1 (min N V), truncLe vonMangoldt V n • f n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnV : n ≤ V := le_trans (Finset.mem_Icc.mp hn).2 (min_le_right N V)
      simp [truncLe_apply, hnV]
    rw [hcongr]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left N V)) ?_
    intro n hn hnot
    rw [Finset.mem_Icc] at hn hnot
    have hV : V < n := by omega
    rw [truncLe_eq_zero_of_lt hV, zero_smul]
  have h2 :
      ∑ n ∈ Finset.Icc 1 N,
          ((truncLe (moebius : ArithmeticFunction ℝ) U) * ArithmeticFunction.log) n • f n =
        ∑ d ∈ Finset.Icc 1 (min N U),
          (moebius d : ℝ) • ∑ m ∈ Finset.Icc 1 (N / d), Real.log m • f (d * m) := by
    rw [sum_Icc_mul_smul]
    have hcongr :
        ∑ d ∈ Finset.Icc 1 (min N U),
            (moebius d : ℝ) • ∑ m ∈ Finset.Icc 1 (N / d), Real.log m • f (d * m) =
          ∑ d ∈ Finset.Icc 1 (min N U),
            ∑ m ∈ Finset.Icc 1 (N / d),
              (truncLe (moebius : ArithmeticFunction ℝ) U d * ArithmeticFunction.log m) • f (d * m) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdU : d ≤ U := le_trans (Finset.mem_Icc.mp hd).2 (min_le_right N U)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [truncLe_apply, hdU, mul_smul]
    rw [hcongr]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left N U)) ?_
    intro d hd hnot
    rw [Finset.mem_Icc] at hd hnot
    have hU : U < d := by omega
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [truncLe_eq_zero_of_lt hU, zero_mul, zero_smul]
  have h3 :
      ∑ n ∈ Finset.Icc 1 N,
          ((truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) * zeta) n • f n =
        ∑ d ∈ Finset.Icc 1 (min N (U * V)),
          (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) d •
            ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) := by
    rw [sum_Icc_mul_smul]
    have hcongr :
        ∑ d ∈ Finset.Icc 1 (min N (U * V)),
            (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) d •
              ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) =
          ∑ d ∈ Finset.Icc 1 (min N (U * V)),
            ∑ m ∈ Finset.Icc 1 (N / d),
              ((truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) d *
                (zeta : ArithmeticFunction ℝ) m) • f (d * m) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hm).1
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hm0]
    rw [hcongr]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left N (U * V))) ?_
    intro d hd hnot
    rw [Finset.mem_Icc] at hd hnot
    have hUV : U * V < d := by omega
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [truncLe_mul_truncLe_eq_zero_of_lt _ _ hUV, zero_mul, zero_smul]
  have h4 :
      ∑ n ∈ Finset.Icc 1 N,
          ((truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V) * zeta) n • f n =
        ∑ k ∈ Finset.Icc (U + 1) N,
          (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k •
            ∑ m ∈ Finset.Icc (V + 1) (N / k), vonMangoldt m • f (k * m) := by
    have hassoc :
        (truncGt (moebius : ArithmeticFunction ℝ) U * truncGt vonMangoldt V) *
            (zeta : ArithmeticFunction ℝ) =
          (truncGt (moebius : ArithmeticFunction ℝ) U * (zeta : ArithmeticFunction ℝ)) *
            truncGt vonMangoldt V := by
      ring
    rw [hassoc, sum_Icc_mul_smul]
    have hcongr :
        ∑ k ∈ Finset.Icc (U + 1) N,
            (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k •
              ∑ m ∈ Finset.Icc (V + 1) (N / k), vonMangoldt m • f (k * m) =
          ∑ k ∈ Finset.Icc (U + 1) N,
            ∑ m ∈ Finset.Icc 1 (N / k),
              ((truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k *
                truncGt vonMangoldt V m) • f (k * m) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.smul_sum]
      have hinner :
          ∑ m ∈ Finset.Icc (V + 1) (N / k),
              (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k • (vonMangoldt m • f (k * m)) =
            ∑ m ∈ Finset.Icc (V + 1) (N / k),
              ((truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k *
                truncGt vonMangoldt V m) • f (k * m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmV : V < m := by
          have := (Finset.mem_Icc.mp hm).1
          omega
        simp [truncGt_apply, hmV, mul_smul]
      rw [hinner]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ V + 1)) ?_
      intro m hm hnot
      rw [Finset.mem_Icc] at hm hnot
      have hmV : m ≤ V := by omega
      rw [truncGt_eq_zero_of_le hmV, mul_zero, zero_smul]
    rw [hcongr]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : 1 ≤ U + 1)) ?_
    intro k hk hnot
    rw [Finset.mem_Icc] at hk hnot
    have hkU : k ≤ U := by omega
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [truncGt_mul_zeta_eq_zero_of_le _ hkU, zero_mul, zero_smul]
  rw [hlhs, h1, h2, h3, h4]

/-- Weighted finite-sum Vaughan decomposition for real-valued weights `f : ℕ → ℝ`. -/
theorem sum_vonMangoldt_mul_vaughan (f : ℕ → ℝ) (N U V : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, vonMangoldt n * f n =
      ∑ n ∈ Finset.Icc 1 (min N V), vonMangoldt n * f n +
      ∑ d ∈ Finset.Icc 1 (min N U),
        (moebius d : ℝ) * ∑ m ∈ Finset.Icc 1 (N / d), Real.log m * f (d * m) -
      ∑ d ∈ Finset.Icc 1 (min N (U * V)),
        (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) d *
          ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) +
      ∑ k ∈ Finset.Icc (U + 1) N,
        (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k *
          ∑ m ∈ Finset.Icc (V + 1) (N / k), vonMangoldt m * f (k * m) := by
  simpa [smul_eq_mul] using sum_vonMangoldt_smul_vaughan f N U V

/-- Weighted finite-sum Vaughan decomposition for complex-valued weights `f : ℕ → ℂ`. -/
theorem sum_vonMangoldt_complex_vaughan (f : ℕ → ℂ) (N U V : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (vonMangoldt n : ℂ) * f n =
      ∑ n ∈ Finset.Icc 1 (min N V), (vonMangoldt n : ℂ) * f n +
      ∑ d ∈ Finset.Icc 1 (min N U),
        (moebius d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), (Real.log m : ℂ) * f (d * m) -
      ∑ d ∈ Finset.Icc 1 (min N (U * V)),
        ((truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) +
      ∑ k ∈ Finset.Icc (U + 1) N,
        ((truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k : ℂ) *
          ∑ m ∈ Finset.Icc (V + 1) (N / k), (vonMangoldt m : ℂ) * f (k * m) := by
  simpa [Complex.real_smul] using sum_vonMangoldt_smul_vaughan f N U V

end

#print axioms truncLe_add_truncGt
#print axioms vaughan_identity
#print axioms truncGt_mul_zeta_eq_zero_of_le
#print axioms truncGt_moebius_mul_zeta_eq_zero
#print axioms sum_vonMangoldt_smul_vaughan
#print axioms sum_vonMangoldt_mul_vaughan
#print axioms sum_vonMangoldt_complex_vaughan

end TwinPrimes.AnalyticFoundations.VaughanIdentity
