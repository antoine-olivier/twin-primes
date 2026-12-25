import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import TwinPrimes.BoundedGapSieve.K11ClippingMargin

/-!
# Signed Rectangular Obstruction and Rank-One Minimax Extremizer

Formalizes the exact minimax obstruction for the penalized rectangular contraction `(C)`
under a bilinear `L^2(μ) × L^2(γ)` operator-norm bound `OpNormLe` and row/column floor `-C_row`:

1. **Minimax rectangular bounds (`minimax_rect_bounds`)**: any kernel `K` satisfying
   `SatisfiesC K μ γ I J p q C_row` and `OpNormLe K μ γ I J M` satisfies
   `-minimaxCap M C_row mI mJ ≤ rectSum K μ γ I J ≤ -(p * mI + q * mJ)`.
2. **Rank-one extremizer (`rankOne_attains_minimax`)**: whenever `p * mI + q * mJ ≤ B`
   with `B = minimaxCap M C_row mI mJ`, the rank-one constant kernel
   `K_adv u v := -(B / (mI * mJ))` satisfies `OpNormLe K_adv μ γ I J M`,
   `SatisfiesC K_adv μ γ I J p q C_row` (via the exact 4-corner algebraic identity of `(C1)`),
   and attains `rectSum K_adv μ γ I J = -B`.
3. **Clipping-margin threshold corollary (`rankOne_beats_clipMargin2`)**: when
   `K11ClippingMargin.clipMargin2 ≤ B`, the rank-one extremizer attains
   `rectSum K_adv μ γ I J ≤ -clipMargin2`.
4. **Sign-flip `A`-obstruction (`sign_flip_A_obstruction`)**: choosing `A_adv t = -sign(Kp t) * |A t|`
   preserves `|A_adv t| = |A t|` while forcing `∑ t ∈ E, A_adv t * Kp t = -∑ t ∈ E, |A t| * |Kp t|`.

Scope: pure finite bilinear algebra, Cauchy–Schwarz, and sign-flip combinatorics;
self-contained on `Finset` without depending on `K11RectangularContraction`.

@domain BoundedGapSieve
@role signed-rectangular-obstruction
@status proved
@requires K11ClippingMargin
@provides rectSum, SatisfiesC, OpNormLe, minimaxCap, minimax_rect_bounds, rankOne_attains_minimax, rankOne_beats_clipMargin2, sign_flip_A_obstruction
@combines-with K11RectangularContraction, K11ProjectionCauchy, BoundedGapContract, BoundedGapTarget
-/

namespace TwinPrimes.BoundedGapSieve.K11RectangularObstruction

open scoped BigOperators

/-- Bilinear weighted rectangular sum `∑ u ∈ I, ∑ v ∈ J, μ u * γ v * K u v`. -/
def rectSum {α β : Type*} (K : α → β → ℝ) (μ : α → ℝ) (γ : β → ℝ)
    (I : Finset α) (J : Finset β) : ℝ :=
  ∑ u ∈ I, ∑ v ∈ J, μ u * γ v * K u v

/-- Penalized rectangular contraction conditions `(C1)`–`(C3)` with ceilings `-p, -q`
and row/column floor `-C_row`. -/
def SatisfiesC {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : α → β → ℝ) (μ : α → ℝ) (γ : β → ℝ)
    (I : Finset α) (J : Finset β) (p q C_row : ℝ) : Prop :=
  (∀ I' ⊆ I, ∀ J' ⊆ J,
    rectSum K μ γ I J + p * (∑ u ∈ I \ I', μ u) + q * (∑ v ∈ J \ J', γ v) ≤
      rectSum K μ γ I' J') ∧
  (∀ u ∈ I, -C_row ≤ (∑ v ∈ J, γ v * K u v) ∧ (∑ v ∈ J, γ v * K u v) ≤ -p) ∧
  (∀ v ∈ J, -C_row ≤ (∑ u ∈ I, μ u * K u v) ∧ (∑ u ∈ I, μ u * K u v) ≤ -q)

/-- Weighted bilinear operator-norm bound `‖K‖_{L^2(μ) × L^2(γ)} ≤ M` on `(I, J)`. -/
def OpNormLe {α β : Type*} (K : α → β → ℝ) (μ : α → ℝ) (γ : β → ℝ)
    (I : Finset α) (J : Finset β) (M : ℝ) : Prop :=
  ∀ (f : α → ℝ) (g : β → ℝ),
    |∑ u ∈ I, ∑ v ∈ J, μ u * γ v * K u v * f u * g v| ≤
      M * Real.sqrt (∑ u ∈ I, μ u * (f u) ^ 2) * Real.sqrt (∑ v ∈ J, γ v * (g v) ^ 2)

/-- Minimax cap `min (M * √(mI * mJ)) (min (C_row * mI) (C_row * mJ))`. -/
noncomputable def minimaxCap (M C_row mI mJ : ℝ) : ℝ :=
  min (M * Real.sqrt (mI * mJ)) (min (C_row * mI) (C_row * mJ))

private lemma weighted_sum_abs_le_sqrt_mul_sqrt {ι : Type*} (S : Finset ι)
    (w h : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    |∑ i ∈ S, w i * h i| ≤ Real.sqrt (∑ i ∈ S, w i) * Real.sqrt (∑ i ∈ S, w i * (h i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * h i)
  have hL : (∑ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * h i)) = ∑ i ∈ S, w i * h i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hR1 : (∑ i ∈ S, Real.sqrt (w i) ^ 2) = ∑ i ∈ S, w i := by
    refine Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hR2 : (∑ i ∈ S, (Real.sqrt (w i) * h i) ^ 2) = ∑ i ∈ S, w i * (h i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hL, hR1, hR2] at hcs
  have hw_nn : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw
  have hwh_nn : 0 ≤ ∑ i ∈ S, w i * (h i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsq_le : |∑ i ∈ S, w i * h i| ^ 2 ≤
      (Real.sqrt (∑ i ∈ S, w i) * Real.sqrt (∑ i ∈ S, w i * (h i) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hw_nn, Real.sq_sqrt hwh_nn]
    exact hcs
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Minimax upper and lower bounds for any kernel satisfying `(C)` and `OpNormLe`. -/
theorem minimax_rect_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : α → β → ℝ) (μ : α → ℝ) (γ : β → ℝ)
    (I : Finset α) (J : Finset β) (p q C_row M : ℝ)
    (hμ : ∀ u ∈ I, 0 ≤ μ u) (hγ : ∀ v ∈ J, 0 ≤ γ v) (hM : 0 ≤ M)
    (hC : SatisfiesC K μ γ I J p q C_row)
    (hOp : OpNormLe K μ γ I J M) :
    -minimaxCap M C_row (∑ u ∈ I, μ u) (∑ v ∈ J, γ v) ≤ rectSum K μ γ I J ∧
      rectSum K μ γ I J ≤ -(p * ∑ u ∈ I, μ u + q * ∑ v ∈ J, γ v) := by
  have _ := hM
  constructor
  · have h1 := hOp (fun _ => 1) (fun _ => 1)
    simp only [mul_one, one_pow] at h1
    change |rectSum K μ γ I J| ≤ M * Real.sqrt (∑ u ∈ I, μ u) * Real.sqrt (∑ v ∈ J, γ v) at h1
    rw [mul_assoc, ← Real.sqrt_mul (Finset.sum_nonneg hμ)] at h1
    have h1' : -rectSum K μ γ I J ≤ M * Real.sqrt ((∑ u ∈ I, μ u) * (∑ v ∈ J, γ v)) := by
      linarith [(abs_le.mp h1).1]
    have hrow : -(C_row * ∑ u ∈ I, μ u) ≤ rectSum K μ γ I J := by
      have hsum : ∑ u ∈ I, μ u * (-C_row) ≤ ∑ u ∈ I, μ u * ∑ v ∈ J, γ v * K u v := by
        refine Finset.sum_le_sum fun u hu => ?_
        exact mul_le_mul_of_nonneg_left (hC.2.1 u hu).1 (hμ u hu)
      have hL : ∑ u ∈ I, μ u * (-C_row) = -(C_row * ∑ u ∈ I, μ u) := by
        rw [← Finset.sum_mul]
        ring
      have hR : (∑ u ∈ I, μ u * ∑ v ∈ J, γ v * K u v) = rectSum K μ γ I J := by
        unfold rectSum
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      linarith
    have hcol : -(C_row * ∑ v ∈ J, γ v) ≤ rectSum K μ γ I J := by
      have hsum : ∑ v ∈ J, γ v * (-C_row) ≤ ∑ v ∈ J, γ v * ∑ u ∈ I, μ u * K u v := by
        refine Finset.sum_le_sum fun v hv => ?_
        exact mul_le_mul_of_nonneg_left (hC.2.2 v hv).1 (hγ v hv)
      have hL : ∑ v ∈ J, γ v * (-C_row) = -(C_row * ∑ v ∈ J, γ v) := by
        rw [← Finset.sum_mul]
        ring
      have hR : (∑ v ∈ J, γ v * ∑ u ∈ I, μ u * K u v) = rectSum K μ γ I J := by
        unfold rectSum
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      linarith
    have hmin :
        -rectSum K μ γ I J ≤ minimaxCap M C_row (∑ u ∈ I, μ u) (∑ v ∈ J, γ v) := by
      unfold minimaxCap
      exact le_min h1' (le_min (by linarith) (by linarith))
    linarith
  · have hEmpty := hC.1 ∅ (Finset.empty_subset I) ∅ (Finset.empty_subset J)
    have h0 : rectSum K μ γ (∅ : Finset α) (∅ : Finset β) = 0 := by
      unfold rectSum
      simp only [Finset.sum_empty]
    rw [Finset.sdiff_empty, Finset.sdiff_empty, h0] at hEmpty
    linarith

/-- The constant rank-one kernel `K_adv u v := -(B / (mI * mJ))` attains the minimax cap `-B`
while satisfying both `OpNormLe` and `SatisfiesC` whenever `p * mI + q * mJ ≤ B`. -/
theorem rankOne_attains_minimax {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : α → ℝ) (γ : β → ℝ) (I : Finset α) (J : Finset β)
    (p q M C_row : ℝ)
    (hμ : ∀ u ∈ I, 0 ≤ μ u) (hγ : ∀ v ∈ J, 0 ≤ γ v)
    (hmI : 0 < ∑ u ∈ I, μ u) (hmJ : 0 < ∑ v ∈ J, γ v)
    (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M) (hC : 0 ≤ C_row)
    (hB : p * (∑ u ∈ I, μ u) + q * (∑ v ∈ J, γ v) ≤
      minimaxCap M C_row (∑ u ∈ I, μ u) (∑ v ∈ J, γ v)) :
    let mI := ∑ u ∈ I, μ u
    let mJ := ∑ v ∈ J, γ v
    let B := minimaxCap M C_row mI mJ
    let K_adv : α → β → ℝ := fun _ _ => -(B / (mI * mJ))
    OpNormLe K_adv μ γ I J M ∧
    SatisfiesC K_adv μ γ I J p q C_row ∧
    rectSum K_adv μ γ I J = -B := by
  intro mI mJ B K_adv
  have hmI_pos : 0 < mI := hmI
  have hmJ_pos : 0 < mJ := hmJ
  have hmIJ_pos : 0 < mI * mJ := mul_pos hmI_pos hmJ_pos
  have hB_ge : p * mI + q * mJ ≤ B := hB
  have hB_nn : 0 ≤ B := by
    unfold B minimaxCap
    exact le_min (mul_nonneg hM (Real.sqrt_nonneg _))
      (le_min (mul_nonneg hC hmI_pos.le) (mul_nonneg hC hmJ_pos.le))
  have hrect_formula : ∀ (S : Finset α) (T : Finset β),
      rectSum K_adv μ γ S T = -(B / (mI * mJ)) * (∑ u ∈ S, μ u) * (∑ v ∈ T, γ v) := by
    intro S T
    unfold rectSum
    dsimp only [K_adv]
    calc ∑ u ∈ S, ∑ v ∈ T, μ u * γ v * -(B / (mI * mJ))
        = ∑ u ∈ S, (μ u * -(B / (mI * mJ))) * ∑ v ∈ T, γ v := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [show (μ u * -(B / (mI * mJ))) * ∑ v ∈ T, γ v =
              ∑ v ∈ T, (μ u * -(B / (mI * mJ))) * γ v from Finset.mul_sum T _ _]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = (∑ u ∈ S, μ u * -(B / (mI * mJ))) * ∑ v ∈ T, γ v := by
          rw [← Finset.sum_mul]
      _ = -(B / (mI * mJ)) * (∑ u ∈ S, μ u) * (∑ v ∈ T, γ v) := by
          rw [← Finset.sum_mul]
          ring
  have hrect_IJ : rectSum K_adv μ γ I J = -B := by
    rw [hrect_formula I J]
    change -(B / (mI * mJ)) * mI * mJ = -B
    rw [mul_assoc, neg_mul, div_mul_cancel₀ B hmIJ_pos.ne']
  have hOp : OpNormLe K_adv μ γ I J M := by
    intro f g
    have hsum_eq :
        (∑ u ∈ I, ∑ v ∈ J, μ u * γ v * K_adv u v * f u * g v) =
          -(B / (mI * mJ)) * (∑ u ∈ I, μ u * f u) * (∑ v ∈ J, γ v * g v) := by
      dsimp only [K_adv]
      calc ∑ u ∈ I, ∑ v ∈ J, μ u * γ v * -(B / (mI * mJ)) * f u * g v
          = ∑ u ∈ I, (-(B / (mI * mJ)) * (μ u * f u)) * ∑ v ∈ J, γ v * g v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [show (-(B / (mI * mJ)) * (μ u * f u)) * ∑ v ∈ J, γ v * g v =
                ∑ v ∈ J, (-(B / (mI * mJ)) * (μ u * f u)) * (γ v * g v) from Finset.mul_sum J _ _]
            refine Finset.sum_congr rfl fun v _ => by ring
        _ = (∑ u ∈ I, -(B / (mI * mJ)) * (μ u * f u)) * ∑ v ∈ J, γ v * g v := by
            rw [← Finset.sum_mul]
        _ = -(B / (mI * mJ)) * (∑ u ∈ I, μ u * f u) * (∑ v ∈ J, γ v * g v) := by
            rw [← Finset.mul_sum]
    have hcsI := weighted_sum_abs_le_sqrt_mul_sqrt I μ f hμ
    have hcsJ := weighted_sum_abs_le_sqrt_mul_sqrt J γ g hγ
    have hcoef_nn : 0 ≤ B / (mI * mJ) := div_nonneg hB_nn hmIJ_pos.le
    have hB_le_M : B ≤ M * Real.sqrt (mI * mJ) := min_le_left _ _
    have hsqrt_mIJ_pos : 0 < Real.sqrt (mI * mJ) := Real.sqrt_pos.mpr hmIJ_pos
    have hsqrt_prod : Real.sqrt mI * Real.sqrt mJ = Real.sqrt (mI * mJ) :=
      (Real.sqrt_mul hmI_pos.le mJ).symm
    have hdiv_le_M : (B / (mI * mJ)) * Real.sqrt mI * Real.sqrt mJ ≤ M := by
      rw [mul_assoc, hsqrt_prod, div_mul_eq_mul_div, div_le_iff₀ hmIJ_pos]
      calc B * Real.sqrt (mI * mJ)
          ≤ (M * Real.sqrt (mI * mJ)) * Real.sqrt (mI * mJ) :=
            mul_le_mul_of_nonneg_right hB_le_M hsqrt_mIJ_pos.le
        _ = M * (Real.sqrt (mI * mJ) * Real.sqrt (mI * mJ)) := by ring
        _ = M * (mI * mJ) := by rw [Real.mul_self_sqrt hmIJ_pos.le]
    rw [hsum_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg hcoef_nn]
    calc (B / (mI * mJ)) * |∑ u ∈ I, μ u * f u| * |∑ v ∈ J, γ v * g v|
        ≤ (B / (mI * mJ)) *
            (Real.sqrt mI * Real.sqrt (∑ u ∈ I, μ u * (f u) ^ 2)) *
            (Real.sqrt mJ * Real.sqrt (∑ v ∈ J, γ v * (g v) ^ 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcsI hcoef_nn) hcsJ (abs_nonneg _) ?_
          exact mul_nonneg hcoef_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = ((B / (mI * mJ)) * Real.sqrt mI * Real.sqrt mJ) *
            Real.sqrt (∑ u ∈ I, μ u * (f u) ^ 2) * Real.sqrt (∑ v ∈ J, γ v * (g v) ^ 2) := by
          ring
      _ ≤ M * Real.sqrt (∑ u ∈ I, μ u * (f u) ^ 2) * Real.sqrt (∑ v ∈ J, γ v * (g v) ^ 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiv_le_M (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hSat : SatisfiesC K_adv μ γ I J p q C_row := by
    refine ⟨?_, ?_, ?_⟩
    · intro I' hI' J' hJ'
      rw [hrect_IJ, hrect_formula I' J']
      set a := ∑ u ∈ I', μ u
      set a' := ∑ u ∈ I \ I', μ u
      set b := ∑ v ∈ J', γ v
      set b' := ∑ v ∈ J \ J', γ v
      have ha_nn : 0 ≤ a := Finset.sum_nonneg fun u hu => hμ u (hI' hu)
      have ha'_nn : 0 ≤ a' :=
        Finset.sum_nonneg fun u hu => hμ u (Finset.mem_sdiff.mp hu).1
      have hb_nn : 0 ≤ b := Finset.sum_nonneg fun v hv => hγ v (hJ' hv)
      have hb'_nn : 0 ≤ b' :=
        Finset.sum_nonneg fun v hv => hγ v (Finset.mem_sdiff.mp hv).1
      have hmI_split : a' + a = mI := Finset.sum_sdiff hI'
      have hmJ_split : b' + b = mJ := Finset.sum_sdiff hJ'
      have hcorner :
          0 ≤ (B - p * mI - q * mJ) * (a' * b' + a' * b + a * b') +
            p * mI * (a * b') + q * mJ * (a' * b) := by
        have h1 : 0 ≤ (B - p * mI - q * mJ) * (a' * b' + a' * b + a * b') :=
          mul_nonneg (by linarith [hB_ge])
            (add_nonneg (add_nonneg (mul_nonneg ha'_nn hb'_nn) (mul_nonneg ha'_nn hb_nn))
              (mul_nonneg ha_nn hb'_nn))
        have h2 : 0 ≤ p * mI * (a * b') :=
          mul_nonneg (mul_nonneg hp.le hmI_pos.le) (mul_nonneg ha_nn hb'_nn)
        have h3 : 0 ≤ q * mJ * (a' * b) :=
          mul_nonneg (mul_nonneg hq.le hmJ_pos.le) (mul_nonneg ha'_nn hb_nn)
        linarith
      have hid :
          B * (mI * mJ - a * b) - (p * a' + q * b') * (mI * mJ) =
            (B - p * mI - q * mJ) * (a' * b' + a' * b + a * b') +
              p * mI * (a * b') + q * mJ * (a' * b) := by
        rw [← hmI_split, ← hmJ_split]
        ring
      have hnum : (p * a' + q * b') * (mI * mJ) ≤ B * (mI * mJ - a * b) := by linarith
      have hmul_rhs : (-(B / (mI * mJ)) * a * b) * (mI * mJ) = -(B * (a * b)) := by
        calc (-(B / (mI * mJ)) * a * b) * (mI * mJ)
            = -(B / (mI * mJ) * (mI * mJ)) * (a * b) := by ring
          _ = -(B * (a * b)) := by rw [div_mul_cancel₀ B hmIJ_pos.ne']; ring
      have hmul_le : (-B + p * a' + q * b') * (mI * mJ) ≤ (-(B / (mI * mJ)) * a * b) * (mI * mJ) := by
        calc (-B + p * a' + q * b') * (mI * mJ)
            = -B * (mI * mJ) + (p * a' + q * b') * (mI * mJ) := by ring
          _ ≤ -B * (mI * mJ) + B * (mI * mJ - a * b) := by linarith [hnum]
          _ = -(B * (a * b)) := by ring
          _ = (-(B / (mI * mJ)) * a * b) * (mI * mJ) := hmul_rhs.symm
      exact le_of_mul_le_mul_right hmul_le hmIJ_pos
    · intro u _hu
      have hrow_eq : (∑ v ∈ J, γ v * K_adv u v) = -(B / mI) := by
        dsimp only [K_adv]
        rw [← Finset.sum_mul]
        change mJ * -(B / (mI * mJ)) = -(B / mI)
        apply mul_right_cancel₀ hmI_pos.ne'
        calc (mJ * -(B / (mI * mJ))) * mI
            = -(B / (mI * mJ) * (mI * mJ)) := by ring
          _ = -B := by rw [div_mul_cancel₀ B hmIJ_pos.ne']
          _ = -(B / mI * mI) := by rw [div_mul_cancel₀ B hmI_pos.ne']
          _ = -(B / mI) * mI := by ring
      rw [hrow_eq]
      have hB_le_CI : B ≤ C_row * mI := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : B / mI ≤ C_row := (div_le_iff₀ hmI_pos).mpr hB_le_CI
      have hpI_le_B : p * mI ≤ B := by linarith [mul_pos hq hmJ_pos, hB_ge]
      have h2 : p ≤ B / mI := (le_div_iff₀ hmI_pos).mpr hpI_le_B
      exact ⟨by linarith, by linarith⟩
    · intro v _hv
      have hcol_eq : (∑ u ∈ I, μ u * K_adv u v) = -(B / mJ) := by
        dsimp only [K_adv]
        rw [← Finset.sum_mul]
        change mI * -(B / (mI * mJ)) = -(B / mJ)
        apply mul_right_cancel₀ hmJ_pos.ne'
        calc (mI * -(B / (mI * mJ))) * mJ
            = -(B / (mI * mJ) * (mI * mJ)) := by ring
          _ = -B := by rw [div_mul_cancel₀ B hmIJ_pos.ne']
          _ = -(B / mJ * mJ) := by rw [div_mul_cancel₀ B hmJ_pos.ne']
          _ = -(B / mJ) * mJ := by ring
      rw [hcol_eq]
      have hB_le_CJ : B ≤ C_row * mJ := (min_le_right _ _).trans (min_le_right _ _)
      have h1 : B / mJ ≤ C_row := (div_le_iff₀ hmJ_pos).mpr hB_le_CJ
      have hqJ_le_B : q * mJ ≤ B := by linarith [mul_pos hp hmI_pos, hB_ge]
      have h2 : q ≤ B / mJ := (le_div_iff₀ hmJ_pos).mpr hqJ_le_B
      exact ⟨by linarith, by linarith⟩
  exact ⟨hOp, hSat, hrect_IJ⟩

/-- Corollary specialized to `K11ClippingMargin.clipMargin2`: whenever
`p * mI + q * mJ ≤ B` and `clipMargin2 ≤ B`, there exists `K_adv` satisfying
`OpNormLe` and `SatisfiesC` with `rectSum K_adv μ γ I J ≤ -clipMargin2`. -/
theorem rankOne_beats_clipMargin2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (μ : α → ℝ) (γ : β → ℝ) (I : Finset α) (J : Finset β)
    (p q M C_row : ℝ)
    (hμ : ∀ u ∈ I, 0 ≤ μ u) (hγ : ∀ v ∈ J, 0 ≤ γ v)
    (hmI : 0 < ∑ u ∈ I, μ u) (hmJ : 0 < ∑ v ∈ J, γ v)
    (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M) (hC : 0 ≤ C_row)
    (hB : p * (∑ u ∈ I, μ u) + q * (∑ v ∈ J, γ v) ≤
      minimaxCap M C_row (∑ u ∈ I, μ u) (∑ v ∈ J, γ v))
    (hClip : (K11ClippingMargin.clipMargin2 : ℝ) ≤
      minimaxCap M C_row (∑ u ∈ I, μ u) (∑ v ∈ J, γ v)) :
    ∃ K_adv : α → β → ℝ,
      OpNormLe K_adv μ γ I J M ∧
      SatisfiesC K_adv μ γ I J p q C_row ∧
      rectSum K_adv μ γ I J ≤ -(K11ClippingMargin.clipMargin2 : ℝ) := by
  obtain ⟨hOp, hSat, hRect⟩ :=
    rankOne_attains_minimax μ γ I J p q M C_row hμ hγ hmI hmJ hp hq hM hC hB
  refine ⟨_, hOp, hSat, ?_⟩
  linarith

/-- Sign-flip obstruction for `A`: choosing `A_adv t = -sign(Kp t) * |A t|`
preserves `|A_adv t| = |A t|` and forces `∑ t ∈ E, A_adv t * Kp t = -(∑ t ∈ E, |A t| * |Kp t|)`. -/
theorem sign_flip_A_obstruction (E : Finset ℕ) (A Kp : ℕ → ℝ) :
    ∃ A_adv : ℕ → ℝ,
      (∀ t, |A_adv t| = |A t|) ∧
      ∑ t ∈ E, A_adv t * Kp t = -(∑ t ∈ E, |A t| * |Kp t|) := by
  let A_adv : ℕ → ℝ := fun t => if 0 ≤ Kp t then -|A t| else |A t|
  refine ⟨A_adv, ?_, ?_⟩
  · intro t
    dsimp only [A_adv]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (abs_nonneg (A t))]
    · exact abs_of_nonneg (abs_nonneg (A t))
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [A_adv]
    split_ifs with ht
    · rw [abs_of_nonneg ht]
      ring
    · rw [abs_of_neg (lt_of_not_ge ht)]
      ring

#print axioms minimax_rect_bounds
#print axioms rankOne_attains_minimax
#print axioms rankOne_beats_clipMargin2
#print axioms sign_flip_A_obstruction

end TwinPrimes.BoundedGapSieve.K11RectangularObstruction
