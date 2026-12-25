import TwinPrimes.ShortGapFrequency.GramMatrix47

/-!
# Boundary and Polylogarithmic Tail Estimates

Controls polylogarithmic row budgets (`row_budget`) and `X^δ * l1 A ^ 2`
boundary errors (`eventual_edge`) in the 48-site progression pipeline.

@domain ShortGapFrequency
@role boundary-error-estimates
@status proved
@requires GramMatrix47
@provides powers_lower_order, poly_error, row_budget, eventual_edge
@combines-with ShortInterval47, GramMatrix47
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

lemma powers_lower_order {a C : ℝ} (ha : 0 < a) (hc : 0 < C) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, Real.log X ^ k ≤ C * X ^ a := by
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    (tendsto_rpow_atTop ha)
  have he := ht.eventually (gt_mem_nhds (show (0:ℝ) < a^k * C by positivity))
  filter_upwards [he,eventually_gt_atTop (1:ℝ)] with X hh hx
  have hx0 := zero_lt_one.trans hx
  simp only [Function.comp_apply,one_mul,add_zero,Real.log_rpow hx0,mul_pow] at hh
  have hy := (div_lt_iff₀ (by positivity : 0 < X ^ a)).mp hh
  rw [mul_assoc] at hy
  exact (lt_of_mul_lt_mul_left hy (by positivity : 0 ≤ a^k)).le

lemma poly_error {C J : ℝ} (hc : 0 < C) (hj : 0 < J) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      X^(1/4:ℝ) * (X^(1/3:ℝ) * (J * Real.log X ^ k))^2 ≤
        (C * X / Real.log X ^ 48) / 100000000 := by
  have h := powers_lower_order (by norm_num : (0:ℝ) < 1/12)
    (show 0 < C / (100000000 * J^2) by positivity) (k*2+48)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hX hx
  have x0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have ht : X^(1/4:ℝ) * (X^(1/3:ℝ))^2 * X^(1/12:ℝ) = X := by
    rw [← Real.rpow_mul_natCast x0.le, ← Real.rpow_add x0, ← Real.rpow_add x0]
    norm_num
  have hh : 100000000 * J^2 * ((Real.log X ^ k)^2 * Real.log X ^ 48) ≤ C * X^(1/12:ℝ) := by
    rw [pow_add,pow_mul] at hX
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hX
    rwa [mul_comm]
  rw [le_div_iff₀ (by norm_num)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (X^(1/4:ℝ) * (X^(1/3:ℝ))^2) *
        (100000000 * J^2 * ((Real.log X ^ k)^2 * Real.log X ^ 48)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ X^(1/4:ℝ) * (X^(1/3:ℝ))^2)).trans_eq (by rw [mul_left_comm,ht])

lemma row_budget {X J : ℝ} {D Q : ℕ} (hX : 1 ≤ Real.log X) (hx : 1 < X)
    (hj : 0 < J) (hq : (Q:ℝ) ≤ Real.log X ^ 1129) (hd : (D:ℝ) ≤ X^(1/3:ℝ))
    (hD : 1 ≤ D) :
    (Q:ℝ) * ((D:ℝ) * (harmonic D:ℝ)^48 * J) ≤
      X^(1/3:ℝ) * ((2^48*J) * Real.log X ^ 1177) := by
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hD0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D from hD)
  have he : Real.log D ≤ Real.log X :=
    Real.log_le_log hD0 (hd.trans (by
      exact (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  have hh : (harmonic D:ℝ) ≤ 2*Real.log X :=
    (harmonic_le_one_add_log D).trans (by linarith)
  have hn : (0:ℝ) ≤ harmonic D := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ Real.log X ^ 1129 * (X^(1/3:ℝ) * (2 * Real.log X)^48 * J) :=
      mul_le_mul hq (mul_le_mul_of_nonneg_right
        (mul_le_mul hd (pow_le_pow_left₀ hn hh _) (by positivity) (by positivity)) hj.le)
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,show 1177 = 1129 + 48 by decide,pow_add]
      ring

theorem eventual_edge {δ C J : ℝ} (hc : 0 < C) (hj : 0 < J) (hd : δ ≤ 1/4) :
    ∀ᶠ X : ℝ in atTop, ∀ Q D : ℕ, (Q:ℝ) ≤ Real.log X ^ 1129 → 1 ≤ D →
      (D:ℝ) ≤ X^(1/3:ℝ) → ∀ A : Form,
      l1 A ≤ (Q:ℝ) * ((D:ℝ) * (harmonic D:ℝ)^48 * J) →
      X^δ * l1 A ^ 2 ≤ (C * X / Real.log X ^ 48) / 100000000 := by
  filter_upwards [poly_error hc (show 0 < (2:ℝ)^48 * J by positivity) 1177,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℝ)] with X hp hl hx
  intro Q D hq hD hd' A hA
  have hn : 0 ≤ l1 A := sum_nonneg fun _ _ => abs_nonneg _
  have hx0 := zero_lt_one.trans hx
  exact le_trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx.le hd)
    (pow_le_pow_left₀ hn (hA.trans (row_budget hl hx hj hq hd' hD)) 2)
    (sq_nonneg _) (by positivity)) hp

end C47.Progression

#print axioms C47.Progression.eventual_edge
