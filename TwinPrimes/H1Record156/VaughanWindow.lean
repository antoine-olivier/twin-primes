import TwinPrimes.H1Record156.MangoldtWindow
import TwinPrimes.AnalyticFoundations.VaughanIdentity

/-!
# Vaughan decomposition on the 34 shifts

The shift sum is absorbed into one weight supported above the lower cutoff.
Vaughan's small term vanishes identically. The signed Type I and Type II
sums below are explicit, with no free discrepancy functions. Only their
combined lower estimate is needed. No such estimate is asserted here.

@domain H1Record156
@role weighted-vaughan-reduction
@status proved
@requires MangoldtWindow, VaughanIdentity
@provides foldedWeight, foldedWeight_eq_zero, vaughanI, vaughanII, mangoldtExcess_eq_vaughan, primeGapLiminf_le_156_of_vaughan
-/

namespace TwinPrimes.H1Record156
open Finset Filter ArithmeticFunction
open TwinPrimes.AnalyticFoundations.VaughanIdentity
noncomputable section

/-- All representations of m as n + h contribute, including overlaps. -/
def foldedWeight (w : ℕ → ℕ → ℝ) (N m : ℕ) : ℝ :=
  ∑ h ∈ h34Set, ∑ n ∈ Ico N (2 * N), if n + h = m then min 1 (w N n) else 0

theorem foldedWeight_eq_zero (w : ℕ → ℕ → ℝ) {N m : ℕ} (hm : m < N) :
    foldedWeight w N m = 0 := by
  refine sum_eq_zero fun h _ => sum_eq_zero fun n hn => ?_
  have := (mem_Ico.mp hn).1
  simp [show n + h ≠ m by omega]

/-- Folding works for every arithmetic sequence, with the full multiplicity. -/
theorem sum_foldedWeight (w : ℕ → ℕ → ℝ) (N : ℕ) (a : ℕ → ℝ) :
    (∑ m ∈ Icc 1 (shiftBound N), a m * foldedWeight w N m) =
      ∑ h ∈ h34Set, ∑ n ∈ Ico N (2 * N), a (n + h) * min 1 (w N n) := by
  simp only [foldedWeight, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have := h34Set_le_156 h hh
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  have hm : n + h ∈ Icc 1 (shiftBound N) := mem_Icc.mpr (by unfold shiftBound; omega)
  simp [sum_ite_eq, hm]

/-- Difference of the two Type I sums. -/
def vaughanI (f : ℕ → ℝ) (B U V : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 (min B U), (moebius d : ℝ) *
    ∑ m ∈ Icc 1 (B / d), Real.log m * f (d * m)) -
  ∑ d ∈ Icc 1 (min B (U * V)),
    (truncLe (moebius : ArithmeticFunction ℝ) U * truncLe vonMangoldt V) d *
      ∑ m ∈ Icc 1 (B / d), f (d * m)

/-- The bilinear part with k > U and m > V. -/
def vaughanII (f : ℕ → ℝ) (B U V : ℕ) : ℝ :=
  ∑ k ∈ Icc (U + 1) B, (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k *
    ∑ m ∈ Icc (V + 1) (B / k), vonMangoldt m * f (k * m)

/-- The type I/II balance after paying the ordinary mass. -/
def vaughanExcess (w : ℕ → ℕ → ℝ) (N U V : ℕ) : ℝ :=
  vaughanI (foldedWeight w N) (shiftBound N) U V +
  vaughanII (foldedWeight w N) (shiftBound N) U V -
  Real.log (shiftBound N) * ∑ n ∈ Ico N (2 * N), max 0 (min 1 (w N n))

theorem mangoldtExcess_eq_vaughan (w : ℕ → ℕ → ℝ) (N U V : ℕ) (hV : V < N) :
    mangoldtExcess w N = vaughanExcess w N U V := by
  have hz : (∑ m ∈ Icc 1 (min (shiftBound N) V),
      vonMangoldt m * foldedWeight w N m) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have h := (mem_Icc.mp hm).2.trans (min_le_right _ _)
    rw [foldedWeight_eq_zero w (h.trans_lt hV), mul_zero]
  unfold mangoldtExcess
  rw [← sum_foldedWeight w N vonMangoldt,
    sum_vonMangoldt_mul_vaughan _ _ U V, hz, zero_add]
  rfl

/-- Cutoffs can vary freely on each successful window. -/
theorem primeGapLiminf_le_156_of_vaughan (w : ℕ → ℕ → ℝ)
    (h : ∀ C : ℝ, ∃ᶠ N in atTop, ∃ U V : ℕ, V < N ∧
      C * Real.sqrt (shiftBound N) < vaughanExcess w N U V) :
    primeGapLiminf ≤ (156 : EReal) := by
  apply primeGapLiminf_le_156_of_mangoldt w
  intro C
  refine (h C).mono fun N hN => ?_
  obtain ⟨U, V, hV, hgain⟩ := hN
  rwa [mangoldtExcess_eq_vaughan w N U V hV]

end
#print axioms mangoldtExcess_eq_vaughan
#print axioms primeGapLiminf_le_156_of_vaughan
end TwinPrimes.H1Record156
