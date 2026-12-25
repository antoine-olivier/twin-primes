import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@provides: idx, term, q, grid, kernel, cell, quadrature
@combines-with: DelayScanMonotone, DepositScanRecursion, BuchstabSlices
-/
open MeasureTheory Set
open scoped Interval
namespace TwinPrimes.TwinUpperBound.IntervalQuadrature

/- Indices i = j - 1, hence N-i = N-j+1 for the Python loop.
   F is in integer table units, i.e. T times the analytic gain. -/
def idx (N a i : ℕ) := N*a/(N-i)
def term (H : ℕ → ℕ) (N a i : ℕ) := H (idx N a i)*N/(2*(i+1)*(N-i))
def q (H : ℕ → ℕ) (N a b : ℕ) := ∑ k ∈ Finset.range (b-a), term H N a (a+k)
noncomputable def grid (N i : ℕ) : ℝ := (i : ℝ)/N
noncomputable def kernel (F : ℝ → ℝ) (N a : ℕ) (x : ℝ) :=
  F (grid N a / (1-x)) / (2*x*(1-x))

theorem cell {H : ℕ → ℕ} {F : ℝ → ℝ} {N a i : ℕ}
    (ha : 0 < a) (hai : a ≤ i) (hi : 2*a+(i+1) ≤ N)
    (low : ∀ k, k ≤ N/2 → (H k : ℝ) ≤ F (grid N k))
    (mono : MonotoneOn F (Icc 0 (1/2)))
    {x : ℝ} (hx : x ∈ Icc (grid N i) (grid N (i+1))) :
    (term H N a i : ℝ)*N ≤ kernel F N a x := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hia : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hsub : i ≤ N := by omega
  have hb : 2*(a : ℝ) + (i+1) ≤ N := by exact_mod_cast hi
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have xl := (div_le_iff₀ hn).mp hx.1
  have xu := (le_div_iff₀ hn).mp hx.2
  push_cast at xu
  have xp : 0 < x := lt_of_lt_of_le (div_pos hia hn) hx.1
  have xm : 0 < 1-x := by nlinarith
  have hidx : (idx N a i : ℝ)*((N : ℝ)-i) ≤ (N : ℝ)*a := by
    have hh := Nat.div_mul_le_self (N*a) (N-i)
    unfold idx
    rw [← Nat.cast_sub hsub]
    exact_mod_cast hh
  have hk : (idx N a i : ℝ) / N ≤ grid N a / (1-x) := by
    unfold grid
    rw [div_right_comm, div_le_div_iff_of_pos_right hn, le_div_iff₀ xm]
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = (idx N a i : ℝ)*(N-x*N) := by ring
      _ ≤ (idx N a i : ℝ)*(N-i) := by gcongr
      _ ≤ _ := by linarith
  have top : grid N a / (1-x) ≤ 1/2 := by
    unfold grid
    rw [div_le_iff₀ xm, div_le_iff₀ hn]
    linarith
  have kr : (idx N a i : ℝ)*2 ≤ N := by
    have := (div_le_iff₀ hn).mp (hk.trans top)
    linarith
  have kn : idx N a i ≤ N/2 := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    (by exact_mod_cast kr)
  have kz : 0 ≤ grid N (idx N a i) := by unfold grid; positivity
  have hf := (low _ kn).trans (mono ⟨kz,hk.trans top⟩ ⟨kz.trans hk,top⟩ hk)
  have hterm : (term H N a i : ℝ)*(2*(i+1)*(N-i : ℝ)) ≤ (H (idx N a i) : ℝ)*N := by
    unfold term
    rw [← Nat.cast_sub hsub]
    exact_mod_cast Nat.div_mul_le_self (H (idx N a i)*N) (2*(i+1)*(N-i))
  unfold kernel
  rw [le_div_iff₀ (by positivity : 0 < 2*x*(1-x))]
  apply le_trans _ hf
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = (term H N a i : ℝ)*(2*(x*N)*((1-x)*N)) := by ring
    _ ≤ (term H N a i : ℝ)*(2*(i+1)*(N-i : ℝ)) := by
      have hh : (1-x)*N ≤ N-i := by linarith
      gcongr
    _ ≤ _ := hterm

theorem quadrature {H : ℕ → ℕ} {F : ℝ → ℝ} {N a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hb : 2*a+b ≤ N)
    (low : ∀ k, k ≤ N/2 → (H k : ℝ) ≤ F (grid N k))
    (mono : MonotoneOn F (Icc 0 (1/2)))
    (int : IntervalIntegrable (kernel F N a) volume (grid N a) (grid N b)) :
    (q H N a b : ℝ) ≤ ∫ x in grid N a..grid N b, kernel F N a x := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have gm : Monotone (grid N) := by
    intro i j hij
    unfold grid
    gcongr
  have restrict : ∀ i j, a ≤ i → i ≤ j → j ≤ b →
      IntervalIntegrable (kernel F N a) volume (grid N i) (grid N j) := by
    intro i j ai ij jb
    apply int.mono_set
    rw [uIcc_of_le (gm hab), uIcc_of_le (gm ij)]
    exact Icc_subset_Icc (gm ai) (gm jb)
  have aux : ∀ m : ℕ, a+m ≤ b →
      ((∑ k ∈ Finset.range m, term H N a (a+k) : ℕ) : ℝ) ≤
      ∫ x in grid N a..grid N (a+m), kernel F N a x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, Nat.cast_add, ← Nat.add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals
          (restrict a (a+m) (by omega) (by omega) (by omega))
          (restrict (a+m) (a+m+1) (by omega) (by omega) (by omega))]
      apply add_le_add (ih (by omega))
      have c := intervalIntegral.integral_mono_on
        (gm (show a+m ≤ a+m+1 by omega))
        (intervalIntegrable_const (c := (term H N a (a+m) : ℝ)*N))
        (restrict (a+m) (a+m+1) (by omega) (by omega) (by omega))
        (fun _ hx => cell ha (by omega) (by omega) low mono hx)
      rw [intervalIntegral.integral_const, smul_eq_mul] at c
      apply le_trans _ c
      unfold grid
      push_cast
      apply le_of_eq
      field_simp
      ring
  simpa only [q, Nat.add_sub_of_le hab] using aux (b-a) (by omega)

#print axioms quadrature
end TwinPrimes.TwinUpperBound.IntervalQuadrature

