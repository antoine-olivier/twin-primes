import TwinPrimes.H1Record156.MangoldtWindow

/-!
# A necessary concentration bound for the 34-shift gain

Any bounded weight with positive excess must have small mass compared
with the window length. The result is uniform in the choice of weight
and also applies after subtracting any nonnegative endpoint penalty.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open TwinPrimes.H1Record156 Finset Filter Chebyshev
noncomputable section

private theorem site_le (N h : ℕ) (hN : 1 < N) (hh : h ∈ h34Set)
    (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1) :
    Real.log N * (∑ n ∈ Ico N (2*N) with (n+h).Prime, max 0 (w n)) ≤
      Real.log 4 * (shiftBound N : ℝ) := by
  refine le_trans ?_ (theta_le_log4_mul_x (Nat.cast_nonneg (shiftBound N)))
  rw [theta, Nat.floor_natCast, mul_sum]
  refine sum_le_sum_of_injOn (fun n => n+h) (fun _ _ _ _ he => Nat.add_right_cancel he)
    ?_ ?_ ?_
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    obtain ⟨hwnd, hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hwnd
    have := h34Set_le_156 h hh
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by unfold shiftBound; omega), hp⟩
  · intro n hn
    have hlow := (mem_Ico.mp (mem_filter.mp hn).1).1
    have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN.le)
    exact (mul_le_of_le_one_right hlog (max_le zero_le_one (hw n))).trans
      (Real.log_le_log hpos (Nat.cast_le.mpr (by omega)))
  · intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)

/-- Finite necessary condition, valid for arbitrary weights bounded above by one. -/
theorem mass_bound {N : ℕ} (hN : 1 < N) (w : ℕ → ℝ) (hw : ∀ n, w n ≤ 1)
    (hg : 0 < windowGain (Ico N (2*N)) w) :
    Real.log N * (∑ n ∈ Ico N (2*N), max 0 (w n)) <
      34 * (Real.log 4 * (shiftBound N : ℝ)) := by
  rw [windowGain_eq] at hg
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  refine (mul_lt_mul_of_pos_left (sub_pos.mp hg) hlog).trans_le ?_
  rw [mul_sum]
  have h := sum_le_sum (s := h34Set) (fun i hi => site_le N i hN hi w hw)
  rw [sum_const, h34Set_card, nsmul_eq_mul] at h
  simpa using h

/-- A fixed positive average on the dyadic windows rules out a successful
tail. This includes the constant test and bounded fixed-density masks. -/
theorem dense_fails (w : ℕ → ℕ → ℝ) (hw : ∀ N n, w N n ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ N in atTop, c * N ≤ ∑ n ∈ Ico N (2*N), max 0 (w N n)) :
    ∀ᶠ N in atTop, windowGain (Ico N (2*N)) (w N) ≤ 0 := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 156, hm,
    ht.eventually (eventually_ge_atTop (102 * Real.log 4 / c))] with N hN hmass hl
  change 102 * Real.log 4 / c ≤ Real.log N at hl
  by_contra! hgain
  have hb := mass_bound (N := N) (by omega) _ (hw N) hgain
  have hB : (shiftBound N : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show shiftBound N ≤ 3 * N by unfold shiftBound; omega)
  have hn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  apply hb.not_ge
  calc
    _ ≤ 34 * (Real.log 4 * (3 * (N : ℝ))) := by gcongr
    _ = (102 * Real.log 4) * N := by ring
    _ ≤ (Real.log N * c) * N := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hl)
      (Nat.cast_nonneg _)
    _ = Real.log N * (c * N) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass hn

#print axioms mass_bound
#print axioms dense_fails
end
end TwinPrimes.H1Record154
