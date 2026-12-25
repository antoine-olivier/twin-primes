import TwinPrimes.TwinUpperBound.BoxSeparationDischarge

/-!
# Formal Certification of Pascadi Prop. 4.4 Trilinear Admissibility (`Proof.md` §3)

Formal Lean 4 proof of EVERY exponent admissibility inequality in `Proof.md` §3
for discharging `FixedCutoffBridge.Hyp zoomChoice` via Pascadi (`arXiv:2505.00653`)
Proposition 4.4:

1. `pascadi44_case1_admissible`: on a selected branch `H = trilinearLevel x - 100 * δ`,
   for `v = n0 - ε ≤ H - x` and small divisor `η ≤ δ / 8` attached to `q3`, the triple
   `(q1, q2, q3) = (v, x, H - x - v + η)` satisfies all three Pascadi Prop. 4.4 bounds:
   `q1 ≤ n0 - ε`, `2*n0 + q2 + 2*q3 ≤ 1 - 15*ε`, `2*n0 + 5*q2 + 2*q3 ≤ 2 - 40*ε`.
2. `pascadi44_case2_admissible`: on the complementary branch `v > H - x` with
   `n0 ≤ 1/3 + ε` and `η ≤ δ / 8`, the triple `(q1, q2, q3) = (v, H - v, η)` satisfies
   all three Pascadi Prop. 4.4 bounds simultaneously.
3. `pascadi44_unified_placement`: unified existence of valid `(q1, q2, q3)` with
   `q1 + q2 + q3 = H + η` for EVERY `n0 ∈ [2*ε, 1/3 + ε]`!
4. `enlarged_single_mark_bounds`: for every `t ∈ [0.22, 0.259555]`,
   `3/5 < trilinearLevel t`, `0.0915575 ≤ trilinearLevel t - 2*t`,
   `0.3511125 ≤ trilinearLevel t - t`, and `2 * 0.16 < trilinearLevel t - t`.
5. `extracted_prime_and_buchstab_bounds`: `0.37 + 5/8 < 1` and `(2 - 3 * 0.435) / 0.435 > 1`.

@domain TwinUpperBound
@role pascadi-prop44-admissibility
@status proved
@requires BoxSeparationDischarge
@provides pascadi44_case1_admissible, pascadi44_case2_admissible, pascadi44_unified_placement, enlarged_single_mark_bounds, extracted_prime_and_buchstab_bounds
@combines-with BoxSeparationDischarge, TwinUpper316, FixedCutoffBridge
-/

namespace TwinPrimes.TwinUpperBound.PascadiAdmissibilityCert

open TwinPrimes.TwinUpperBound.BoxSeparationDischarge

set_option autoImplicit false

/-- The three Pascadi Prop. 4.4 (`arXiv:2505.00653`, p. 20) exponent inequalities
for short length `n0 = log_X N_0`, loss `ε`, and triple `(q1, q2, q3)`. -/
def Pascadi44Valid (n0 ε q1 q2 q3 : ℝ) : Prop :=
  q1 ≤ n0 - ε ∧
  2 * n0 + q2 + 2 * q3 ≤ 1 - 15 * ε ∧
  2 * n0 + 5 * q2 + 2 * q3 ≤ 2 - 40 * ε

/-- Key linear envelopes of `trilinearLevel x`: `2 * h(x) - x ≤ 1` and `2 * h(x) + 3 * x ≤ 2`. -/
theorem trilinearLevel_linear_bounds (x : ℝ) :
    2 * trilinearLevel x - x ≤ 1 ∧ 2 * trilinearLevel x + 3 * x ≤ 2 := by
  unfold trilinearLevel
  constructor
  · have h1 : min ((1 + x) / 2) (1 - 3 * x / 2) ≤ (1 + x) / 2 := min_le_left _ _
    linarith
  · have h2 : min ((1 + x) / 2) (1 - 3 * x / 2) ≤ 1 - 3 * x / 2 := min_le_right _ _
    linarith

/-- Branch 1 (`v ≤ H - x`) of `Proof.md` §3: capacities `(v, x, H - x - v + η)` satisfy
all three Pascadi Prop. 4.4 inequalities with strict margin. -/
theorem pascadi44_case1_admissible {x δ ε η n0 : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ / 1000) (hη : η ≤ δ / 8)
    (hv_le : n0 - ε ≤ (trilinearLevel x - 100 * δ) - x) :
    let H := trilinearLevel x - 100 * δ
    let v := n0 - ε
    Pascadi44Valid n0 ε v x (H - x - v + η) := by
  intro H v
  obtain ⟨hb1, hb2⟩ := trilinearLevel_linear_bounds x
  have _ := hv_le
  refine ⟨le_rfl, ?_, ?_⟩
  · -- 2*n0 + x + 2*(H - x - (n0 - ε) + η) = 2*H - x + 2*ε + 2*η ≤ 1 - 200*δ + 2*ε + δ/4 ≤ 1 - 15*ε
    dsimp only [H, v]
    linarith
  · -- 2*n0 + 5*x + 2*(H - x - (n0 - ε) + η) = 2*H + 3*x + 2*ε + 2*η ≤ 2 - 200*δ + 2*ε + δ/4 ≤ 2 - 40*ε
    dsimp only [H, v]
    linarith

/-- Branch 2 (`v > H - x`) of `Proof.md` §3: capacities `(v, H - v, η)` satisfy
all three Pascadi Prop. 4.4 inequalities for all `n0 ≤ 1/3 + ε` and `0 < δ < 1/2400`. -/
theorem pascadi44_case2_admissible {x δ ε η n0 : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ / 1000) (hη : η ≤ δ / 8)
    (hn0 : n0 ≤ 1 / 3 + ε)
    (hv_gt : (trilinearLevel x - 100 * δ) - x < n0 - ε) :
    let H := trilinearLevel x - 100 * δ
    let v := n0 - ε
    Pascadi44Valid n0 ε v (H - v) η := by
  intro H v
  have hpeak := (trilinear_level_le_five_eighths x).1
  obtain ⟨_, hb2⟩ := trilinearLevel_linear_bounds x
  refine ⟨le_rfl, ?_, ?_⟩
  · -- 2*n0 + (H - (n0 - ε)) + 2*η = n0 + H + ε + 2*η ≤ 1/3 + 5/8 - 100*δ + 2*ε + δ/4 < 1 - 15*ε
    dsimp only [H, v]
    linarith
  · -- 2*n0 + 5*(H - (n0 - ε)) + 2*η = 5*H - 3*(n0 - ε) + 2*ε + 2*η < 2*H + 3*x + 2*ε + 2*η ≤ 2 - 40*ε
    dsimp only [H, v]
    linarith

/-- Unified Pascadi Prop. 4.4 placement theorem (`Proof.md` §3): for EVERY `x`,
`n0 ≤ 1/3 + ε`, `0 < ε ≤ δ/1000`, `η ≤ δ/8`, there exists `(q1, q2, q3)` with
`q1 + q2 + q3 = (trilinearLevel x - 100 * δ) + η` satisfying all three Prop. 4.4 bounds. -/
theorem pascadi44_unified_placement {x δ ε η n0 : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ / 1000) (hη : η ≤ δ / 8)
    (hn0 : n0 ≤ 1 / 3 + ε) :
    ∃ q1 q2 q3 : ℝ,
      q1 + q2 + q3 = (trilinearLevel x - 100 * δ) + η ∧
      Pascadi44Valid n0 ε q1 q2 q3 := by
  by_cases h : n0 - ε ≤ (trilinearLevel x - 100 * δ) - x
  · refine ⟨n0 - ε, x, (trilinearLevel x - 100 * δ) - x - (n0 - ε) + η, by ring,
      pascadi44_case1_admissible hδ hε hεδ hη h⟩
  · push Not at h
    refine ⟨n0 - ε, (trilinearLevel x - 100 * δ) - (n0 - ε), η, by ring,
      pascadi44_case2_admissible hδ hε hεδ hη hn0 h⟩

/-- Enlarged single-mark strip bounds (`Proof.md` §3): on `0.22 ≤ t ≤ 0.259555`,
`trilinearLevel t > 3/5`, `trilinearLevel t - 2*t ≥ 0.0915575`, and
`trilinearLevel t - t ≥ 0.3511125 > 2 * 0.16`. -/
theorem enlarged_single_mark_bounds {t : ℝ}
    (ht_lo : (22 : ℝ) / 100 ≤ t) (ht_hi : t ≤ 259555 / 1000000) :
    (3 : ℝ) / 5 < trilinearLevel t ∧
    (915575 : ℝ) / 10000000 ≤ trilinearLevel t - 2 * t ∧
    (3511125 : ℝ) / 10000000 ≤ trilinearLevel t - t ∧
    2 * ((16 : ℝ) / 100) < trilinearLevel t - t := by
  have hgt : (3 : ℝ) / 5 < trilinearLevel t :=
    (trilinear_level_gt_three_fifths_iff t).mpr ⟨by linarith, by linarith⟩
  have h1 : (915575 : ℝ) / 10000000 ≤ trilinearLevel t - 2 * t := by
    unfold trilinearLevel
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith
  have h2 : (3511125 : ℝ) / 10000000 ≤ trilinearLevel t - t := by
    unfold trilinearLevel
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> linarith
  exact ⟨hgt, h1, h2, by linarith⟩

/-- Extracted-prime product range (`0.37 + 5/8 < 1`) and Buchstab ratio (`(2 - 3*0.435)/0.435 > 1`). -/
theorem extracted_prime_and_buchstab_bounds :
    (37 : ℝ) / 100 + 5 / 8 < 1 ∧ 1 < (2 - 3 * ((435 : ℝ) / 1000)) / ((435 : ℝ) / 1000) := by
  norm_num

#print axioms trilinearLevel_linear_bounds
#print axioms pascadi44_case1_admissible
#print axioms pascadi44_case2_admissible
#print axioms pascadi44_unified_placement
#print axioms enlarged_single_mark_bounds
#print axioms extracted_prime_and_buchstab_bounds

end TwinPrimes.TwinUpperBound.PascadiAdmissibilityCert
