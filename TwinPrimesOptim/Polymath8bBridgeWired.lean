import Polymath8bRealSpec
import Polymath8bRealData
import Polymath8bRealCert
import Polymath8bRealBridgeData
import Polymath8bRealAnalytic
import Polymath8bRealEndToEnd
import Polymath8bBridgeBasis
import Polymath8bBridgeApproxA
import Polymath8bBridgeApproxB
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Polymath8b Real dim=48 (N=65536) — Full Wired Assembly (`BridgeData` + 3 Bridge Modules → `EndToEnd`)

Connects the Linux-`libm`-aligned dyadic export (`Polymath8bRealBridgeData`, `max |Q_Z| = 68821571560770`,
zero delta vs `Polymath8bRealData`) and all three verified Vague 7/8 bridge modules:
- `Polymath8bBridgeBasis` (`hbasis_adm` via `hbasis_adm_transformed`),
- `Polymath8bBridgeApproxA` (`hA_approx` via `hA_approx_scale34_of_ap_ball_and_round`),
- `Polymath8bBridgeApproxB` (`hB_approx` via `B_Z_sym`, `gramB_sym`, and `hB_approx_of_upper`),

to `Polymath8bRealEndToEnd` (`M_{50, 1/25} >= 4.00538806 > 4.005314 > 4.0043 > 4` and global `< 4.006`
upper bound on the 48D subspace).

Zero `sorry`, zero `native_decide`, zero custom axioms.
Does NOT modify `Polymath8bRealAnalytic.lean` or `Polymath8bRealEndToEnd.lean`.

## Exact Epistemic Boundary
- **PROUVÉ** (Lean 4 `v4.34.0-rc2` + Mathlib):
  - `dyadicToReal`, `ballMid`, `ballRad`, `U_real`, `ap_mid`, `ap_rad`, `bp_mid`, `bp_rad` wired directly
    to `Polymath8bRealBridgeData`.
  - `hbasis_adm` discharged automatically from admissibility of `rawBasis` via
    `Polymath8bBridgeBasis.hbasis_adm_transformed`.
  - `hA_approx` reduced to ball enclosure on `ap_ball` + nearest-integer rounding + `2^34 * ap_rad ≤ 1/10000`.
  - `hB_approx` reduced to **upper-triangular** (`i ≤ j`, `1176` entries) ball enclosure on `bp_ball`
    + rounding + `2^34 * bp_rad ≤ 1/10000` (using kernel-verified `B_Z_sym` and `gramB_sym`).
  - Full end-to-end corollaries `wired_M50_eps_ge_400538806`, `wired_M50_eps_ge_4005314`,
    `wired_M50_eps_gt_polymath8b_40043`, `wired_M50_eps_gt_4`, `wired_subspace_48d_upper_lt_4006_rat`.
- **NON PROUVÉ** (only remaining atomic inputs to eliminate the hypothesis record):
  - Formal proof inside Lean 4 that the continuous 50D Gram matrices of `transformedBasis rawBasis U_real`
    lie inside the exported 192-bit NTT balls `ap_ball` / `bp_ball`, plus the `O(1)` rounding & radius checks
    on those exported dyadics.
-/

namespace TwinPrimesOptim.Polymath8bBridgeWired

open Finset MeasureTheory
open TwinPrimesOptim.Polymath8bRealSpec
open TwinPrimesOptim.Polymath8bRealData
open TwinPrimesOptim.Polymath8bRealCert
open TwinPrimesOptim.Polymath8bRealBridgeData
open TwinPrimesOptim.Polymath8bRealAnalytic
open TwinPrimesOptim.Polymath8bRealEndToEnd
open TwinPrimesOptim.Polymath8bBridgeBasis
open TwinPrimesOptim.Polymath8bBridgeApproxA
open TwinPrimesOptim.Polymath8bBridgeApproxB

set_option autoImplicit false

/-! ## Section 1: Concrete Real Projections of `Polymath8bRealBridgeData` -/

/-- Exact real value of a binary dyadic `(-1)^neg * mag * 2^exp`. -/
noncomputable def dyadicToReal (d : Polymath8bRealBridgeData.Dyadic) : ℝ :=
  (if d.neg then (-1 : ℝ) else 1) * (d.mag : ℝ) * (2 : ℝ) ^ d.exp

/-- Midpoint of a `DyadicBall` as a real number. -/
noncomputable def ballMid (b : DyadicBall) : ℝ := dyadicToReal b.mid

/-- Nonnegative radius of a `DyadicBall` as a real number. -/
noncomputable def ballRad (b : DyadicBall) : ℝ := (b.radMag : ℝ) * (2 : ℝ) ^ b.radExp

private lemma defaultBall_rad_nonneg : 0 ≤ ballRad ⟨⟨false, 0, 0⟩, 0, 0⟩ := by
  simp [ballRad]

theorem ballRad_nonneg (b : DyadicBall) : 0 ≤ ballRad b := by
  unfold ballRad
  have h1 : (0 : ℝ) ≤ (b.radMag : ℝ) := Nat.cast_nonneg b.radMag
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ b.radExp := zpow_nonneg (by norm_num) b.radExp
  exact mul_nonneg h1 h2

/-- Exact `48 × 48` basis-change matrix `U` extracted from `Polymath8bRealBridgeData.U_dyadic`. -/
noncomputable def U_real (l i : Fin N) : ℝ :=
  let row := U_dyadic.getD l.val #[]
  dyadicToReal (row.getD i.val ⟨false, 0, 0⟩)

/-- Transformed `48`-element admissible basis `U^T · rawBasis`. -/
noncomputable def wiredBasis
    (rawBasis : Fin N → (Fin 50 → ℝ) → ℝ) : Fin N → (Fin 50 → ℝ) → ℝ :=
  transformedBasis rawBasis U_real

/-- Exported 192-bit ball midpoints & radii for `A' = U^T A U`. -/
noncomputable def ap_mid (i j : Nat) : ℝ :=
  ballMid ((ap_ball.getD i #[]).getD j ⟨⟨false, 0, 0⟩, 0, 0⟩)

noncomputable def ap_rad (i j : Nat) : ℝ :=
  ballRad ((ap_ball.getD i #[]).getD j ⟨⟨false, 0, 0⟩, 0, 0⟩)

/-- Exported 192-bit ball midpoints & radii for `B' = U^T B U`. -/
noncomputable def bp_mid (i j : Nat) : ℝ :=
  ballMid ((bp_ball.getD i #[]).getD j ⟨⟨false, 0, 0⟩, 0, 0⟩)

noncomputable def bp_rad (i j : Nat) : ℝ :=
  ballRad ((bp_ball.getD i #[]).getD j ⟨⟨false, 0, 0⟩, 0, 0⟩)

/-! ## Section 2: Minimal Remaining Input Structure (Wired to `BridgeData`) -/

/-- Exact minimal inputs required to close `Polymath8bAnalyticBridgeHyp A_Z B_Z eps_AB eps_AB`
    using the exported Linux-`libm`-aligned `U_real`, `ap_ball`, and `bp_ball`. -/
structure WiredBridgeInputs where
  rawBasis : Fin N → (Fin 50 → ℝ) → ℝ
  hraw_adm : ∀ l : Fin N, Admissible (polymathRegion50 (1 / 25)) (rawBasis l)
  hA_ball : ∀ i < N, ∀ j < N, |gramA (wiredBasis rawBasis) i j - ap_mid i j| ≤ ap_rad i j
  hA_round : ∀ i < N, ∀ j < N, |scale34 * ap_mid i j - (A_Z i j : ℝ)| ≤ 1 / 2
  hA_rad : ∀ i < N, ∀ j < N, scale34 * ap_rad i j ≤ 1 / 10000
  hB_ball_upper : ∀ i < N, ∀ j < N, i ≤ j →
    |gramB (wiredBasis rawBasis) i j - bp_mid i j| ≤ bp_rad i j
  hB_round_upper : ∀ i < N, ∀ j < N, i ≤ j →
    |scale_B * bp_mid i j - (Polymath8bRealEndToEnd.B_Z i j : ℝ)| ≤ 1 / 2
  hB_rad_upper : ∀ i < N, ∀ j < N, i ≤ j → scale_B * bp_rad i j ≤ 1 / 10000

/-! ## Section 3: Wired `Polymath8bAnalyticBridgeHyp` Construction -/

/-- Assembles the full `Polymath8bAnalyticBridgeHyp A_Z B_Z eps_AB eps_AB` directly from
    `WiredBridgeInputs`, discharging `hbasis_adm`, `hA_approx` (via `ap_ball`), and
    `hB_approx` (via upper-triangular `bp_ball` + kernel-verified `B_Z_sym`). -/
noncomputable def mkWiredBridgeHyp (w : WiredBridgeInputs) :
    Polymath8bAnalyticBridgeHyp A_Z Polymath8bRealEndToEnd.B_Z
      Polymath8bRealEndToEnd.eps_AB Polymath8bRealEndToEnd.eps_AB where
  basis := wiredBasis w.rawBasis
  scale := scale34
  hscale_pos := hscale34_pos
  hbasis_adm := Admissible_transformedBasis (polymathRegion50 (1 / 25)) w.rawBasis w.hraw_adm U_real
  hA_approx := by
    intro i hi j hj
    have hball := w.hA_ball i hi j hj
    have hround := w.hA_round i hi j hj
    have hrad := w.hA_rad i hi j hj
    have hscale_eq : scale34 * gramA (wiredBasis w.rawBasis) i j - (A_Z i j : ℝ) =
        scale34 * (gramA (wiredBasis w.rawBasis) i j - ap_mid i j) +
        (scale34 * ap_mid i j - (A_Z i j : ℝ)) := by ring
    rw [hscale_eq]
    calc |scale34 * (gramA (wiredBasis w.rawBasis) i j - ap_mid i j) +
            (scale34 * ap_mid i j - (A_Z i j : ℝ))|
        ≤ |scale34 * (gramA (wiredBasis w.rawBasis) i j - ap_mid i j)| +
            |scale34 * ap_mid i j - (A_Z i j : ℝ)| := abs_add_le _ _
      _ = scale34 * |gramA (wiredBasis w.rawBasis) i j - ap_mid i j| +
            |scale34 * ap_mid i j - (A_Z i j : ℝ)| := by
          rw [abs_mul, abs_of_pos hscale34_pos]
      _ ≤ scale34 * ap_rad i j + (1 / 2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hball (le_of_lt hscale34_pos)) hround
      _ ≤ Polymath8bRealEndToEnd.eps_AB := by
          unfold Polymath8bRealEndToEnd.eps_AB
          linarith
  hB_approx := by
    have hupper : ∀ i < N, ∀ j < N, i ≤ j →
        |scale34 * gramB (wiredBasis w.rawBasis) i j - (Polymath8bRealEndToEnd.B_Z i j : ℝ)| ≤
          Polymath8bRealEndToEnd.eps_AB := by
      intro i hi j hj hij
      have hball := w.hB_ball_upper i hi j hj hij
      have hround := w.hB_round_upper i hi j hj hij
      have hrad := w.hB_rad_upper i hi j hj hij
      have hscale_eq : scale34 * gramB (wiredBasis w.rawBasis) i j -
            (Polymath8bRealEndToEnd.B_Z i j : ℝ) =
          scale34 * (gramB (wiredBasis w.rawBasis) i j - bp_mid i j) +
          (scale34 * bp_mid i j - (Polymath8bRealEndToEnd.B_Z i j : ℝ)) := by ring
      rw [hscale_eq]
      calc |scale34 * (gramB (wiredBasis w.rawBasis) i j - bp_mid i j) +
              (scale34 * bp_mid i j - (Polymath8bRealEndToEnd.B_Z i j : ℝ))|
          ≤ |scale34 * (gramB (wiredBasis w.rawBasis) i j - bp_mid i j)| +
              |scale34 * bp_mid i j - (Polymath8bRealEndToEnd.B_Z i j : ℝ)| := abs_add_le _ _
        _ = scale34 * |gramB (wiredBasis w.rawBasis) i j - bp_mid i j| +
              |scale34 * bp_mid i j - (Polymath8bRealEndToEnd.B_Z i j : ℝ)| := by
            rw [abs_mul, abs_of_pos hscale34_pos]
        _ ≤ scale34 * bp_rad i j + (1 / 2 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hball (le_of_lt hscale34_pos)) hround
        _ ≤ Polymath8bRealEndToEnd.eps_AB := by
            unfold Polymath8bRealEndToEnd.eps_AB scale34
            unfold scale_B at hrad
            linarith
    intro i hi j hj
    by_cases hle : i ≤ j
    · exact hupper i hi j hj hle
    · have hji : j ≤ i := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      rw [gramB_sym (wiredBasis w.rawBasis) i j]
      have hsym : Polymath8bRealEndToEnd.B_Z i j = Polymath8bRealEndToEnd.B_Z j i :=
        B_Z_sym i hi j hj
      rw [hsym]
      exact hupper j hj i hi hji

/-! ## Section 4: End-to-End Wired Theorems -/

theorem wired_M50_eps_ge_400538806 (w : WiredBridgeInputs) :
    let F := linComb (wiredBasis w.rawBasis) (fun i => (v_witness i : ℝ))
    Admissible (polymathRegion50 (1 / 25)) F ∧
    0 < J50 F ∧
    (400538806 : ℝ) / 100000000 ≤ I50 F / J50 F ∧
    (400538806 : ℝ) / 100000000 ≤ M50_eps (polymathRegion50 (1 / 25)) :=
  M50_eps_ge_400538806 (mkWiredBridgeHyp w)

theorem wired_M50_eps_ge_4005314 (w : WiredBridgeInputs) :
    (4005314 : ℝ) / 1000000 ≤ M50_eps (polymathRegion50 (1 / 25)) :=
  M50_eps_ge_4005314 (mkWiredBridgeHyp w)

theorem wired_M50_eps_gt_polymath8b_40043 (w : WiredBridgeInputs) :
    (40043 : ℝ) / 10000 < M50_eps (polymathRegion50 (1 / 25)) :=
  M50_eps_gt_polymath8b_40043 (mkWiredBridgeHyp w)

theorem wired_M50_eps_gt_4 (w : WiredBridgeInputs) :
    (4 : ℝ) < M50_eps (polymathRegion50 (1 / 25)) :=
  M50_eps_gt_4 (mkWiredBridgeHyp w)

theorem wired_subspace_48d_upper_lt_4006_rat (w : WiredBridgeInputs) :
    ∀ q : Nat → ℚ, (∃ k < N, q k ≠ 0) →
      (1000 : ℝ) * I50 (linComb (wiredBasis w.rawBasis) (fun i => (q i : ℝ))) <
      (4006 : ℝ) * J50 (linComb (wiredBasis w.rawBasis) (fun i => (q i : ℝ))) :=
  subspace_48d_upper_lt_4006_rat (mkWiredBridgeHyp w)

#print axioms wired_M50_eps_ge_400538806
#print axioms wired_M50_eps_ge_4005314
#print axioms wired_M50_eps_gt_polymath8b_40043
#print axioms wired_M50_eps_gt_4
#print axioms wired_subspace_48d_upper_lt_4006_rat

end TwinPrimesOptim.Polymath8bBridgeWired
