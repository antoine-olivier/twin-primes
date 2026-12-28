import Polymath8bRealSpec
import Polymath8bRealAnalytic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polymath8b Bridge — Discharge of `hbasis_adm` (Wave 7, Atomic Field 1/3)

Proves `hbasis_adm : ∀ i : Fin N, Admissible (polymathRegion50 (1 / 25)) (basis i)`
for `Polymath8bAnalyticBridgeHyp` in `Polymath8bRealAnalytic.lean`, with zero `sorry`,
zero `native_decide`, and zero custom axioms.

Structure:
1. Measurability and finite Lebesgue measure of `polymathBox50`, `polymathBox49`,
   and `polymathRegion50`.
2. General criterion `Admissible_polymathRegion50_of_meas_bound`: any bounded measurable
   function supported on `polymathRegion50 ε` (`ε ≥ 0`) is `Admissible`.
3. `hbasis_adm_transformed` & `Admissible_rawBasis1D`: stability under any `48 × 48`
   linear change of basis `U` (via `Admissible_linComb`) and raw separable generators
   `g_a(∑ t_m) * (∑ ψ(t_m))^b * ∏ h(t_m)` on `polymathRegion50 (1 / 25)`.
4. `hbasis_adm_polymath_continuous`: exact continuous Polymath8b generators
   (Chebyshev `T_0..T_11`, `log(1 + 250 u)`, `(1 + 250 u)^(-19/20)`) transformed by any `U`.
5. `hbasis_adm_polymath_grid`: exact piecewise-constant `N_GRID = 65536` grid generators
   matching `gen_polymath8b_real_cert.rs`, transformed by any `U`.
-/

namespace TwinPrimesOptim.Polymath8bBridgeBasis

open Finset MeasureTheory
open TwinPrimesOptim.Polymath8bRealSpec
open TwinPrimesOptim.Polymath8bRealAnalytic

set_option autoImplicit false

/-! ## Section 1: Measurability & Finite Volume of Polymath8b Regions -/

/-- Coordinate box `[0, L]^49`. -/
def polymathBox49 (L : ℝ) : Set (Fin 49 → ℝ) :=
  { y | ∀ j : Fin 49, y j ∈ Set.Icc 0 L }

lemma polymathBox50_eq_pi (L : ℝ) :
    polymathBox50 L = Set.univ.pi (fun _ : Fin 50 => Set.Icc 0 L) := by
  ext t
  simp [polymathBox50, Pi.le_def, forall_and]

lemma polymathBox49_eq_pi (L : ℝ) :
    polymathBox49 L = Set.univ.pi (fun _ : Fin 49 => Set.Icc 0 L) := by
  ext y
  simp [polymathBox49, Pi.le_def, forall_and]

theorem measurableSet_polymathBox50 (L : ℝ) : MeasurableSet (polymathBox50 L) := by
  rw [polymathBox50_eq_pi]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem measurableSet_polymathBox49 (L : ℝ) : MeasurableSet (polymathBox49 L) := by
  rw [polymathBox49_eq_pi]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem measurableSet_polymathRegion50 (ε : ℝ) : MeasurableSet (polymathRegion50 ε) := by
  have h1 : MeasurableSet { t : Fin 50 → ℝ | ∀ m : Fin 50, 0 ≤ t m } := by
    have heq : { t : Fin 50 → ℝ | ∀ m : Fin 50, 0 ≤ t m } =
        ⋂ m : Fin 50, { t : Fin 50 → ℝ | 0 ≤ t m } := by
      ext t; simp
    rw [heq]
    exact MeasurableSet.iInter (fun m => measurableSet_le measurable_const (measurable_pi_apply m))
  have h2 : MeasurableSet { t : Fin 50 → ℝ | ∑ m : Fin 50, t m ≤ 1 + ε } :=
    measurableSet_le (Finset.measurable_sum Finset.univ (fun m _ => measurable_pi_apply m))
      measurable_const
  exact h1.inter h2

theorem volume_polymathBox50_lt_top (L : ℝ) : volume (polymathBox50 L) < ⊤ := by
  rw [polymathBox50_eq_pi]
  show (Measure.pi fun _ : Fin 50 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 50 => Set.Icc 0 L) < ⊤
  rw [Measure.pi_pi]
  apply ENNReal.prod_lt_top
  intro _ _
  simp [Real.volume_Icc]

theorem volume_polymathBox49_lt_top (L : ℝ) : volume (polymathBox49 L) < ⊤ := by
  rw [polymathBox49_eq_pi]
  show (Measure.pi fun _ : Fin 49 => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin 49 => Set.Icc 0 L) < ⊤
  rw [Measure.pi_pi]
  apply ENNReal.prod_lt_top
  intro _ _
  simp [Real.volume_Icc]

theorem volume_polymathRegion50_lt_top (ε : ℝ) : volume (polymathRegion50 ε) < ⊤ :=
  lt_of_le_of_lt (measure_mono (polymathRegion50_subset_box ε))
    (volume_polymathBox50_lt_top (1 + ε))

/-! ## Section 2: General Admissibility Criterion -/

private lemma memLp_two_of_support_meas_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hvol : μ s < ⊤)
    {f : α → ℝ} (hmeas : Measurable f)
    (hsupp : ∀ x, x ∉ s → f x = 0)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x, |f x| ≤ C) :
    MemLp f 2 μ := by
  have hg : MemLp (s.indicator (fun _ : α => C)) 2 μ :=
    memLp_indicator_const 2 hs C (Or.inr hvol.ne)
  refine hg.mono hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · simp [hx, Real.norm_eq_abs, abs_of_nonneg hC, hbdd x]
  · simp [hx, hsupp x hx]

private lemma integrable_of_support_Icc_meas_bound {L C : ℝ}
    {f : ℝ → ℝ} (hmeas : Measurable f)
    (hsupp : ∀ u, u ∉ Set.Icc 0 L → f u = 0)
    (hC : 0 ≤ C) (hbdd : ∀ u, |f u| ≤ C) :
    Integrable f volume := by
  have hvol : volume (Set.Icc (0 : ℝ) L) < ⊤ := by simp [Real.volume_Icc]
  have hg : Integrable ((Set.Icc (0 : ℝ) L).indicator (fun _ : ℝ => C)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := hvol.ne))
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Set.Icc (0 : ℝ) L
  · simp [hu, Real.norm_eq_abs, hbdd u]
  · simp [hu, hsupp u hu]

private lemma measurable_insertNth (m : Fin 50) :
    Measurable (fun p : (Fin 49 → ℝ) × ℝ => Fin.insertNth (α := fun _ => ℝ) m p.2 p.1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 50 => ℝ) m
  have he : (fun p : (Fin 49 → ℝ) × ℝ => Fin.insertNth (α := fun _ => ℝ) m p.2 p.1) =
      fun p => e.symm (p.2, p.1) := by
    ext p i; rfl
  rw [he]
  exact e.symm.measurable.comp (measurable_snd.prodMk measurable_fst)

private lemma measurable_insertNth_right (m : Fin 50) (y : Fin 49 → ℝ) :
    Measurable (fun u : ℝ => Fin.insertNth (α := fun _ => ℝ) m u y) :=
  (measurable_insertNth m).comp (measurable_const.prodMk measurable_id)

/-- **General Admissibility Theorem**:
    Any measurable, uniformly bounded function supported on `polymathRegion50 ε`
    (`ε ≥ 0`) is `Admissible (polymathRegion50 ε)`. -/
theorem Admissible_polymathRegion50_of_meas_bound
    {ε : ℝ} (hε : 0 ≤ ε)
    {F : (Fin 50 → ℝ) → ℝ}
    (hsupp : ∀ t, t ∉ polymathRegion50 ε → F t = 0)
    (hmeas : Measurable F)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |F t| ≤ C) :
    Admissible (polymathRegion50 ε) F := by
  rcases hbdd with ⟨C, hC, hF_bdd⟩
  let L : ℝ := 1 + ε
  have hL : 0 ≤ L := by linarith
  have hbox : polymathRegion50 ε ⊆ polymathBox50 L := polymathRegion50_subset_box ε
  refine
    { support_subset := hsupp
      memLp_two := memLp_two_of_support_meas_bound
        (measurableSet_polymathRegion50 ε) (volume_polymathRegion50_lt_top ε)
        hmeas hsupp hC hF_bdd
      slice_integrable := fun m y => by
        apply integrable_of_support_Icc_meas_bound (L := L) (C := C)
          (hmeas.comp (measurable_insertNth_right m y)) _ hC
          (fun u => hF_bdd (Fin.insertNth m u y))
        intro u hu
        apply hsupp
        intro hmem
        have hm := hbox hmem m
        dsimp only at hm
        rw [Fin.insertNth_apply_same] at hm
        exact hu hm
      marginal_memLp_two := fun m => by
        have hsm : StronglyMeasurable (fun p : (Fin 49 → ℝ) × ℝ => F (Fin.insertNth m p.2 p.1)) :=
          (hmeas.comp (measurable_insertNth m)).stronglyMeasurable
        have hmarg_meas : Measurable (marginal50 F m) := by
          unfold marginal50
          exact hsm.integral_prod_right.measurable
        have hmarg_supp : ∀ y, y ∉ polymathBox49 L → marginal50 F m y = 0 := by
          intro y hy
          unfold marginal50
          have hzero : (fun u : ℝ => F (Fin.insertNth m u y)) = fun _ => 0 := by
            ext u
            apply hsupp
            intro hmem
            apply hy
            intro j
            have hj := hbox hmem (m.succAbove j)
            rw [Fin.insertNth_apply_succAbove] at hj
            exact hj
          rw [hzero, integral_zero]
        have hmarg_bdd : ∀ y, |marginal50 F m y| ≤ C * L := by
          intro y
          unfold marginal50
          have hvol_Icc : volume (Set.Icc (0 : ℝ) L) < ⊤ := by simp [Real.volume_Icc]
          have hvol_real : volume.real (Set.Icc (0 : ℝ) L) = L := by
            simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hL]
          have hg : Integrable ((Set.Icc (0 : ℝ) L).indicator (fun _ : ℝ => C)) volume :=
            (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := hvol_Icc.ne))
          have hslice_int : Integrable (fun u : ℝ => F (Fin.insertNth m u y)) volume := by
            apply integrable_of_support_Icc_meas_bound (L := L) (C := C)
              (hmeas.comp (measurable_insertNth_right m y)) _ hC
              (fun u => hF_bdd (Fin.insertNth m u y))
            intro u hu
            apply hsupp
            intro hmem
            have hm := hbox hmem m
            dsimp only at hm
            rw [Fin.insertNth_apply_same] at hm
            exact hu hm
          calc |∫ u : ℝ, F (Fin.insertNth m u y)|
              = ‖∫ u : ℝ, F (Fin.insertNth m u y)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ u : ℝ, ‖F (Fin.insertNth m u y)‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ u : ℝ, (Set.Icc (0 : ℝ) L).indicator (fun _ : ℝ => C) u := by
                apply integral_mono hslice_int.norm hg
                intro u
                by_cases hu : u ∈ Set.Icc (0 : ℝ) L
                · simp [hu, Real.norm_eq_abs, hF_bdd _]
                · have h0 : F (Fin.insertNth m u y) = 0 := by
                    apply hsupp
                    intro hmem
                    have hm := hbox hmem m
                    rw [Fin.insertNth_apply_same] at hm
                    exact hu hm
                  simp [hu, h0]
            _ = ∫ _u in Set.Icc (0 : ℝ) L, C := integral_indicator measurableSet_Icc
            _ = C * L := by
                rw [setIntegral_const, smul_eq_mul, hvol_real, mul_comm]
        exact memLp_two_of_support_meas_bound
          (measurableSet_polymathBox49 L) (volume_polymathBox49_lt_top L)
          hmarg_meas hmarg_supp (mul_nonneg hC hL) hmarg_bdd }

/-! ## Section 3: Basis Change & Separable 48D Polymath8b Generators -/

/-- Basis transformed by an arbitrary `N × N` matrix `U` (e.g. the dyadic change-of-basis
    matrix from `gen_polymath8b_real_cert.rs`). -/
def transformedBasis (U : Fin N → Fin N → ℝ) (raw : Fin N → (Fin 50 → ℝ) → ℝ)
    (i : Fin N) : (Fin 50 → ℝ) → ℝ :=
  linComb raw (fun j => if hj : j < N then U i ⟨j, hj⟩ else 0)

/-- Stability of `hbasis_adm` under any `48 × 48` linear transformation `U`. -/
theorem hbasis_adm_transformed
    (U : Fin N → Fin N → ℝ) (raw : Fin N → (Fin 50 → ℝ) → ℝ)
    (hraw : ∀ i : Fin N, Admissible (polymathRegion50 (1 / 25)) (raw i)) :
    ∀ i : Fin N, Admissible (polymathRegion50 (1 / 25)) (transformedBasis U raw i) :=
  fun i => Admissible_linComb (polymathRegion50 (1 / 25)) raw hraw _

/-- Raw 48D separable generator `1_R(t) * g_{i%12}(∑ t_m) * (∑ ψ(t_m))^{i/12} * ∏ h(t_m)`
    on `polymathRegion50 (1 / 25)`. -/
noncomputable def rawBasis1D (g : Fin 12 → ℝ → ℝ) (psi : ℝ → ℝ) (h : ℝ → ℝ)
    (i : Fin N) : (Fin 50 → ℝ) → ℝ :=
  (polymathRegion50 (1 / 25)).indicator fun t =>
    g ⟨i.val % 12, Nat.mod_lt _ (by norm_num)⟩ (∑ m : Fin 50, t m) *
    (∑ m : Fin 50, psi (t m)) ^ (i.val / 12) *
    ∏ m : Fin 50, h (t m)

/-- Admissibility of every raw 1D-generated basis function whenever `g a`, `psi`, `h` are
    measurable and uniformly bounded on `[0, 26/25]`. -/
theorem Admissible_rawBasis1D
    (g : Fin 12 → ℝ → ℝ) (psi : ℝ → ℝ) (h : ℝ → ℝ)
    (hg_meas : ∀ a : Fin 12, Measurable (g a))
    (hpsi_meas : Measurable psi)
    (hh_meas : Measurable h)
    (hg_bdd : ∀ a : Fin 12, ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ s ∈ Set.Icc (0 : ℝ) (26 / 25), |g a s| ≤ Cg)
    (hpsi_bdd : ∃ Cpsi : ℝ, 0 ≤ Cpsi ∧ ∀ u ∈ Set.Icc (0 : ℝ) (26 / 25), |psi u| ≤ Cpsi)
    (hh_bdd : ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ u ∈ Set.Icc (0 : ℝ) (26 / 25), |h u| ≤ Ch) :
    ∀ i : Fin N, Admissible (polymathRegion50 (1 / 25)) (rawBasis1D g psi h i) := by
  intro i
  let a : Fin 12 := ⟨i.val % 12, Nat.mod_lt _ (by norm_num)⟩
  let b : Nat := i.val / 12
  rcases hg_bdd a with ⟨Cg, hCg, hgb⟩
  rcases hpsi_bdd with ⟨Cpsi, hCpsi, hpb⟩
  rcases hh_bdd with ⟨Ch, hCh, hhb⟩
  apply Admissible_polymathRegion50_of_meas_bound (ε := 1 / 25) (by norm_num)
  · intro t ht
    unfold rawBasis1D
    exact Set.indicator_of_notMem ht _
  · unfold rawBasis1D
    apply Measurable.indicator _ (measurableSet_polymathRegion50 (1 / 25))
    have hsum_t : Measurable (fun t : Fin 50 → ℝ => ∑ m : Fin 50, t m) :=
      Finset.measurable_sum Finset.univ (fun m _ => measurable_pi_apply m)
    have h1 : Measurable (fun t : Fin 50 → ℝ => g a (∑ m : Fin 50, t m)) :=
      (hg_meas a).comp hsum_t
    have h2 : Measurable (fun t : Fin 50 → ℝ => (∑ m : Fin 50, psi (t m)) ^ b) :=
      (Finset.measurable_sum Finset.univ (fun m _ => hpsi_meas.comp (measurable_pi_apply m))).pow_const b
    have h3 : Measurable (fun t : Fin 50 → ℝ => ∏ m : Fin 50, h (t m)) :=
      Finset.measurable_prod Finset.univ (fun m _ => hh_meas.comp (measurable_pi_apply m))
    exact (h1.mul h2).mul h3
  · refine ⟨Cg * (50 * Cpsi) ^ b * Ch ^ 50, by positivity, ?_⟩
    intro t
    unfold rawBasis1D
    by_cases ht : t ∈ polymathRegion50 (1 / 25)
    · rw [Set.indicator_of_mem ht]
      have hs_mem : (∑ m : Fin 50, t m) ∈ Set.Icc (0 : ℝ) (26 / 25) := by
        refine ⟨Finset.sum_nonneg (fun m _ => ht.1 m), ?_⟩
        linarith [ht.2]
      have hm_mem : ∀ m : Fin 50, t m ∈ Set.Icc (0 : ℝ) (26 / 25) := by
        intro m
        have hbox := polymathRegion50_subset_box (1 / 25) ht m
        constructor <;> linarith [hbox.1, hbox.2]
      have h1 : |g a (∑ m : Fin 50, t m)| ≤ Cg := hgb _ hs_mem
      have h2 : |(∑ m : Fin 50, psi (t m)) ^ b| ≤ (50 * Cpsi) ^ b := by
        rw [abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        calc |∑ m : Fin 50, psi (t m)|
            ≤ ∑ m : Fin 50, |psi (t m)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin 50, Cpsi := Finset.sum_le_sum (fun m _ => hpb _ (hm_mem m))
          _ = 50 * Cpsi := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num
      have h3 : |∏ m : Fin 50, h (t m)| ≤ Ch ^ 50 := by
        rw [Finset.abs_prod]
        calc ∏ m : Fin 50, |h (t m)|
            ≤ ∏ _m : Fin 50, Ch :=
              Finset.prod_le_prod (fun m _ => abs_nonneg _) (fun m _ => hhb _ (hm_mem m))
          _ = Ch ^ 50 := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCg) h3 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem ht, abs_zero]
      positivity

/-! ## Section 4: Concrete Continuous Polymath8b Basis (Chebyshev × log × power) -/

/-- Chebyshev polynomials of the first kind `T_n(x)` defined by exact 3-term recurrence. -/
def chebyshevT : Nat → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebyshevT (n + 1) x - chebyshevT n x

private lemma measurable_chebyshevT_aux : ∀ n : Nat,
    Measurable (chebyshevT n) ∧ Measurable (chebyshevT (n + 1)) := by
  intro n
  induction n with
  | zero => exact ⟨measurable_const, measurable_id⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show Measurable (fun x => 2 * x * chebyshevT (n + 1) x - chebyshevT n x)
    exact ((measurable_const.mul measurable_id).mul ih.2).sub ih.1

theorem measurable_chebyshevT (n : Nat) : Measurable (chebyshevT n) :=
  (measurable_chebyshevT_aux n).1

private lemma abs_chebyshevT_le_aux : ∀ (n : Nat) (x : ℝ), |x| ≤ 1 →
    |chebyshevT n x| ≤ (3 : ℝ) ^ n ∧ |chebyshevT (n + 1) x| ≤ (3 : ℝ) ^ (n + 1) := by
  intro n x hx
  induction n with
  | zero =>
    simp [chebyshevT]
    linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show |2 * x * chebyshevT (n + 1) x - chebyshevT n x| ≤ (3 : ℝ) ^ (n + 2)
    have h1 : |2 * x * chebyshevT (n + 1) x| ≤ 2 * (3 : ℝ) ^ (n + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |x| * |chebyshevT (n + 1) x|
          ≤ 2 * 1 * (3 : ℝ) ^ (n + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) ih.2 (abs_nonneg _) (by norm_num)
        _ = 2 * (3 : ℝ) ^ (n + 1) := by ring
    have h2 : |chebyshevT n x| ≤ (3 : ℝ) ^ (n + 1) :=
      le_trans ih.1 (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
    calc |2 * x * chebyshevT (n + 1) x - chebyshevT n x|
        ≤ |2 * x * chebyshevT (n + 1) x| + |chebyshevT n x| := abs_sub _ _
      _ ≤ 2 * (3 : ℝ) ^ (n + 1) + (3 : ℝ) ^ (n + 1) := add_le_add h1 h2
      _ = (3 : ℝ) ^ (n + 2) := by ring

theorem abs_chebyshevT_le (n : Nat) (x : ℝ) (hx : |x| ≤ 1) :
    |chebyshevT n x| ≤ (3 : ℝ) ^ n :=
  (abs_chebyshevT_le_aux n x hx).1

/-- Scaled Chebyshev factor `g_a(s) = T_a(2 s / (26/25) - 1)` on `[0, 26/25]`. -/
noncomputable def polymathG (a : Fin 12) (s : ℝ) : ℝ :=
  chebyshevT a.val (2 * s / (26 / 25 : ℝ) - 1)

/-- Centered logarithmic factor `ψ(u) = (log(1 + 250 u) - μ₁) / (σ₁ √50)`. -/
noncomputable def polymathPsi (mu1 sig1 u : ℝ) : ℝ :=
  (Real.log (1 + 250 * u) - mu1) / (sig1 * Real.sqrt 50)

/-- Power-law kernel factor `h(u) = hScale * (1 + 250 u)^(-0.95)`. -/
noncomputable def polymathH (hScale u : ℝ) : ℝ :=
  hScale * (1 + 250 * u) ^ (-(19 / 20 : ℝ))

/-- **DISCHARGED (`hbasis_adm` — continuous Polymath8b basis)**:
    Every generator of the continuous 48D Chebyshev × `log(1 + 250 u)` × `(1 + 250 u)^(-0.95)`
    basis transformed by ANY `48 × 48` matrix `U` is `Admissible (polymathRegion50 (1 / 25))`. -/
theorem hbasis_adm_polymath_continuous
    (mu1 sig1 hScale : ℝ) (U : Fin N → Fin N → ℝ) :
    ∀ i : Fin N, Admissible (polymathRegion50 (1 / 25))
      (transformedBasis U (rawBasis1D polymathG (polymathPsi mu1 sig1) (polymathH hScale)) i) := by
  apply hbasis_adm_transformed
  apply Admissible_rawBasis1D
  · intro a
    unfold polymathG
    exact (measurable_chebyshevT a.val).comp
      (((measurable_const.mul measurable_id).div_const _).sub measurable_const)
  · unfold polymathPsi
    exact ((Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id))).sub
      measurable_const).div_const _
  · unfold polymathH
    exact measurable_const.mul
      ((measurable_const.add (measurable_const.mul measurable_id)).pow_const _)
  · intro a
    refine ⟨(3 : ℝ) ^ a.val, by positivity, ?_⟩
    intro s hs
    unfold polymathG
    apply abs_chebyshevT_le
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · refine ⟨(Real.log 261 + |mu1|) / |sig1 * Real.sqrt 50|, by positivity, ?_⟩
    intro u hu
    unfold polymathPsi
    rw [abs_div]
    have hlog_ge : 0 ≤ Real.log (1 + 250 * u) := Real.log_nonneg (by linarith [hu.1])
    have hlog_le : Real.log (1 + 250 * u) ≤ Real.log 261 :=
      Real.log_le_log (by linarith [hu.1]) (by linarith [hu.2])
    have hnum : |Real.log (1 + 250 * u) - mu1| ≤ Real.log 261 + |mu1| := by
      calc |Real.log (1 + 250 * u) - mu1|
          ≤ |Real.log (1 + 250 * u)| + |mu1| := abs_sub _ _
        _ = Real.log (1 + 250 * u) + |mu1| := by rw [abs_of_nonneg hlog_ge]
        _ ≤ Real.log 261 + |mu1| := by linarith
    exact div_le_div_of_nonneg_right hnum (abs_nonneg _)
  · refine ⟨|hScale|, abs_nonneg _, ?_⟩
    intro u hu
    unfold polymathH
    have hbase : 1 ≤ 1 + 250 * u := by linarith [hu.1]
    have hpow_nn : 0 ≤ (1 + 250 * u) ^ (-(19 / 20 : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    have hpow_le : (1 + 250 * u) ^ (-(19 / 20 : ℝ)) ≤ 1 := by
      exact Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num)
    rw [abs_mul, abs_of_nonneg hpow_nn]
    exact mul_le_of_le_one_right (abs_nonneg _) hpow_le

/-! ## Section 5: Concrete Piecewise-Constant Grid Basis (`N_GRID = 65536`) -/

/-- Exact grid size of `gen_polymath8b_real_cert.rs`. -/
def nGrid : Nat := 65536

/-- Exact grid step `dt = (26/25) / 65536`. -/
noncomputable def dtGrid : ℝ := (26 / 25 : ℝ) / (nGrid : ℝ)

/-- Exact grid index map `u ↦ ⌊u / dt⌋₊`. -/
noncomputable def gridIdx (u : ℝ) : Nat := Nat.floor (u / dtGrid)

lemma measurable_gridIdx : Measurable gridIdx := by
  have hmono : Monotone gridIdx := fun a b hab =>
    Nat.floor_mono (div_le_div_of_nonneg_right hab (by unfold dtGrid nGrid; positivity))
  exact hmono.measurable

/-- Safe lookup into a finite table `Fin (nGrid + 1) → ℝ` (0 outside bounds). -/
def tableLookup (tab : Fin (nGrid + 1) → ℝ) (k : Nat) : ℝ :=
  if hk : k < nGrid + 1 then tab ⟨k, hk⟩ else 0

lemma measurable_tableLookup (tab : Fin (nGrid + 1) → ℝ) :
    Measurable (tableLookup tab) :=
  measurable_of_countable (tableLookup tab)

lemma exists_bound_tableLookup (tab : Fin (nGrid + 1) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Nat, |tableLookup tab k| ≤ C := by
  refine ⟨∑ j : Fin (nGrid + 1), |tab j|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro k
  unfold tableLookup
  split_ifs with hk
  · exact Finset.single_le_sum (f := fun j : Fin (nGrid + 1) => |tab j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ (Fin.mk k hk))
  · rw [abs_zero]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- Exact piecewise-constant `N_GRID = 65536` generator matching `gen_polymath8b_real_cert.rs`:
    `1_R(t) * gTab[i%12][∑ gridIdx(t_m)] * (∑ psiTab[gridIdx(t_m)])^{i/12} * ∏ hTab[gridIdx(t_m)]`. -/
noncomputable def rawBasisGrid
    (gTab : Fin 12 → Fin (nGrid + 1) → ℝ)
    (psiTab : Fin (nGrid + 1) → ℝ)
    (hTab : Fin (nGrid + 1) → ℝ)
    (i : Fin N) : (Fin 50 → ℝ) → ℝ :=
  (polymathRegion50 (1 / 25)).indicator fun t =>
    tableLookup (gTab ⟨i.val % 12, Nat.mod_lt _ (by norm_num)⟩) (∑ m : Fin 50, gridIdx (t m)) *
    (∑ m : Fin 50, tableLookup psiTab (gridIdx (t m))) ^ (i.val / 12) *
    ∏ m : Fin 50, tableLookup hTab (gridIdx (t m))

/-- **DISCHARGED (`hbasis_adm` — piecewise-constant `N_GRID = 65536` basis)**:
    For ANY finite coefficient tables `gTab`, `psiTab`, `hTab` and ANY `48 × 48`
    change-of-basis matrix `U`, every basis generator is `Admissible (polymathRegion50 (1 / 25))`. -/
theorem hbasis_adm_polymath_grid
    (gTab : Fin 12 → Fin (nGrid + 1) → ℝ)
    (psiTab : Fin (nGrid + 1) → ℝ)
    (hTab : Fin (nGrid + 1) → ℝ)
    (U : Fin N → Fin N → ℝ) :
    ∀ i : Fin N, Admissible (polymathRegion50 (1 / 25))
      (transformedBasis U (rawBasisGrid gTab psiTab hTab) i) := by
  apply hbasis_adm_transformed
  intro i
  let a : Fin 12 := ⟨i.val % 12, Nat.mod_lt _ (by norm_num)⟩
  let b : Nat := i.val / 12
  rcases exists_bound_tableLookup (gTab a) with ⟨Cg, hCg, hgb⟩
  rcases exists_bound_tableLookup psiTab with ⟨Cpsi, hCpsi, hpb⟩
  rcases exists_bound_tableLookup hTab with ⟨Ch, hCh, hhb⟩
  apply Admissible_polymathRegion50_of_meas_bound (ε := 1 / 25) (by norm_num)
  · intro t ht
    unfold rawBasisGrid
    exact Set.indicator_of_notMem ht _
  · unfold rawBasisGrid
    apply Measurable.indicator _ (measurableSet_polymathRegion50 (1 / 25))
    have hvec : Measurable (fun t : Fin 50 → ℝ => fun m : Fin 50 => gridIdx (t m)) :=
      measurable_pi_lambda _ (fun m => measurable_gridIdx.comp (measurable_pi_apply m))
    exact (measurable_of_countable (fun v : Fin 50 → ℕ =>
      tableLookup (gTab a) (∑ m : Fin 50, v m) *
      (∑ m : Fin 50, tableLookup psiTab (v m)) ^ b *
      ∏ m : Fin 50, tableLookup hTab (v m))).comp hvec
  · refine ⟨Cg * (50 * Cpsi) ^ b * Ch ^ 50, by positivity, ?_⟩
    intro t
    unfold rawBasisGrid
    by_cases ht : t ∈ polymathRegion50 (1 / 25)
    · rw [Set.indicator_of_mem ht]
      have h1 : |tableLookup (gTab a) (∑ m : Fin 50, gridIdx (t m))| ≤ Cg := hgb _
      have h2 : |(∑ m : Fin 50, tableLookup psiTab (gridIdx (t m))) ^ b| ≤ (50 * Cpsi) ^ b := by
        rw [abs_pow]
        apply pow_le_pow_left₀ (abs_nonneg _)
        calc |∑ m : Fin 50, tableLookup psiTab (gridIdx (t m))|
            ≤ ∑ m : Fin 50, |tableLookup psiTab (gridIdx (t m))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin 50, Cpsi := Finset.sum_le_sum (fun m _ => hpb _)
          _ = 50 * Cpsi := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              norm_num
      have h3 : |∏ m : Fin 50, tableLookup hTab (gridIdx (t m))| ≤ Ch ^ 50 := by
        rw [Finset.abs_prod]
        calc ∏ m : Fin 50, |tableLookup hTab (gridIdx (t m))|
            ≤ ∏ _m : Fin 50, Ch :=
              Finset.prod_le_prod (fun m _ => abs_nonneg _) (fun m _ => hhb _)
          _ = Ch ^ 50 := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCg) h3 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem ht, abs_zero]
      positivity

#print axioms Admissible_polymathRegion50_of_meas_bound
#print axioms Admissible_rawBasis1D
#print axioms hbasis_adm_polymath_continuous
#print axioms hbasis_adm_polymath_grid

end TwinPrimesOptim.Polymath8bBridgeBasis
