import TwinPrimes.ShortGapFrequency.SievePenalty

/-!
# Sieve Range and Cutoff Schedule

Defines `level`, `cutoff`, and `RangeOK X δ Y`, proving eventual admissibility `range_eventually` for `X → ∞`.

@domain ShortGapFrequency
@role sieve-range-cutoff-schedule
@status proved
@requires SievePenalty
@provides level, cutoff, RangeOK, level_pos, range_eventually
@combines-with SieveIndividual, SievePenalty, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def level (δ : ℝ) := min δ (1/3136)
def cutoff (X δ : ℝ) := ⌊X ^ level δ⌋₊

structure RangeOK (X δ : ℝ) (Y : ℕ) : Prop where
  large : 1 < X
  minY : 2 ≤ Y
  Yδ : (Y:ℝ) ≤ X^δ
  logY : Real.log X ≤ (2/level δ) * Real.log Y
  error : (((Y^392:ℕ):ℝ)+1)^4 * Real.log X^49 ≤ 16*X

lemma level_pos {δ : ℝ} (hd : 0 < δ) : 0 < level δ := lt_min hd (by norm_num)

lemma range_eventually {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, RangeOK X δ (cutoff X δ) := by
  have he := level_pos hd
  have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 98 one_ne_zero).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [eventually_gt_atTop (1:ℝ), hl,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (2:ℝ))] with X hx hlog h2
  have hx0 := zero_lt_one.trans hx
  let Y := cutoff X δ
  have hy : 2 ≤ Y := Nat.le_floor (by push_cast; exact h2)
  have hy2 : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have hy0 : 0 < (Y:ℝ) := by linarith
  have hyx : (Y:ℝ) ≤ X ^ level δ := Nat.floor_le (by positivity)
  refine ⟨hx,hy,hyx.trans (Real.rpow_le_rpow_of_exponent_le hx.le (min_le_left _ _)),?_,?_⟩
  · have hb : X ^ level δ ≤ (Y:ℝ)^2 :=
      (Nat.lt_floor_add_one (X ^ level δ)).le.trans (by change (Y:ℝ)+1 ≤ _; nlinarith)
    have h := Real.log_le_log (by positivity) hb
    rw [Real.log_rpow hx0, Real.log_pow] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    push_cast at h
    linarith only [h]
  · have hD : ((Y:ℝ)^392)^8 ≤ X := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (by positivity) hyx _).trans ?_
      rw [← Real.rpow_mul_natCast hx0.le]
      have hη : level δ ≤ 1/3136 := min_le_right _ _
      exact (Real.rpow_le_rpow_of_exponent_le hx.le
        (show level δ * ((392*8:ℕ):ℝ) ≤ 1 by norm_num; linarith)).trans_eq (Real.rpow_one X)
    have hL : Real.log X ^ 98 ≤ X := by
      simp only [one_mul,add_zero] at hlog
      exact ((div_lt_one hx0).mp hlog).le
    have hu : 1 ≤ (Y:ℝ)^392 := one_le_pow₀ (by linarith)
    have hl0 := (Real.log_pos hx).le
    rw [Nat.cast_pow]
    calc
      _ ≤ (2*(Y:ℝ)^392)^4 * (Real.log X)^49 := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith only [hu]) 4) (by positivity)
      _ = 16 * (((Y:ℝ)^392)^4 * (Real.log X)^49) := by rw [mul_pow,show (2:ℝ)^4 = 16 by norm_num,mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply le_of_sq_le_sq _ hx0.le
        rw [mul_pow,← pow_mul ((Y:ℝ)^392),← pow_mul (Real.log X)]
        exact mul_le_mul hD hL (by positivity) hx0.le |>.trans_eq (sq X).symm

end C47.Sieve

#print axioms C47.Sieve.level_pos
#print axioms C47.Sieve.range_eventually
