import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Analysis.Convex.Integral
@provides: idx, ceil_bound, ceil_le, grid, old_increasing, old_decreasing, kernels_round, refine_upper
@combines-with: ChordQuadrature, ChordKernel1, ChordKernel2

Old-level quadrature in checks/kernel.py. The probability law is the
normalized cell law. The table entries below are already divided by M. -/
open MeasureTheory Set
namespace TwinPrimes.TwinUpperBound.ChordKernel3

def idx (m y d : ℕ) := (m*y + d - 1) / d

theorem ceil_bound {m y d : ℕ} (hd : 0 < d) :
    m*y ≤ idx m y d * d := by
  have h := Nat.mod_add_div (m*y+d-1) d
  have ht := Nat.mod_lt (m*y+d-1) hd
  unfold idx
  rw [Nat.mul_comm _ d]
  omega

theorem ceil_le {m y d k : ℕ} (hd : 0 < d) (h : m*y ≤ k*d) :
    idx m y d ≤ k := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).2
  rw [Nat.succ_mul]
  omega

theorem grid {m y d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (lo : d ≤ y) (hi : y ≤ 16*d) :
    idx m y d ∈ Icc m (16*m) ∧
    (y : ℝ) / d ≤ (idx m y d : ℝ) / m := by
  have h := ceil_bound (m := m) (y := y) hd
  refine ⟨⟨?_, ceil_le hd ?_⟩, ?_⟩
  · exact (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left m lo).trans h) hd)
  · simpa only [← Nat.mul_assoc, Nat.mul_comm m 16] using Nat.mul_le_mul_left m hi
  · apply (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hm)).2
    rw [mul_comm (y : ℝ)]
    exact_mod_cast h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {K : ℝ → ℝ} {m y d : ℕ}

theorem old_increasing (U : ℕ → ℝ)
    (hm : 0 < m) (hd : 0 < d) (lo : d ≤ y) (hi : y ≤ 16*d)
    (hc : ConcaveOn ℝ (Icc 1 16) K) (hk : ContinuousOn K (Icc 1 16))
    (hmon : MonotoneOn K (Icc 1 16))
    (ht : ∀ i ∈ Icc m (16*m), K ((i : ℝ) / m) ≤ U i)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc 1 16) (hint : Integrable X μ)
    (hki : Integrable (K ∘ X) μ) (he : (∫ x, X x ∂μ) ≤ (y : ℝ) / d) :
    (∫ x, K (X x) ∂μ) ≤ U (idx m y d) := by
  obtain ⟨hg, hb⟩ := grid hm hd lo hi
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hg' : (idx m y d : ℝ) / m ∈ Icc 1 16 := by
    exact ⟨(one_le_div hp).2 (by exact_mod_cast hg.1),
      (div_le_iff₀ hp).2 (by exact_mod_cast hg.2)⟩
  have hmean := (convex_Icc (1 : ℝ) 16).integral_mem isClosed_Icc hx hint
  exact (hc.le_map_integral hk isClosed_Icc hx hint hki).trans
    ((hmon hmean hg' (he.trans hb)).trans (ht _ hg))

theorem old_decreasing (L : ℕ → ℝ)
    (hm : 0 < m) (hd : 0 < d) (lo : d ≤ y) (hi : y ≤ 16*d)
    (hc : ConvexOn ℝ (Icc 1 16) K) (hk : ContinuousOn K (Icc 1 16))
    (hmon : AntitoneOn K (Icc 1 16))
    (ht : ∀ i ∈ Icc m (16*m), L i ≤ K ((i : ℝ) / m))
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc 1 16) (hint : Integrable X μ)
    (hki : Integrable (K ∘ X) μ) (he : (∫ x, X x ∂μ) ≤ (y : ℝ) / d) :
    L (idx m y d) ≤ ∫ x, K (X x) ∂μ := by
  obtain ⟨hg, hb⟩ := grid hm hd lo hi
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hg' : (idx m y d : ℝ) / m ∈ Icc 1 16 := by
    exact ⟨(one_le_div hp).2 (by exact_mod_cast hg.1),
      (div_le_iff₀ hp).2 (by exact_mod_cast hg.2)⟩
  have hmean := (convex_Icc (1 : ℝ) 16).integral_mem isClosed_Icc hx hint
  exact (ht _ hg).trans ((hmon hmean hg' (he.trans hb)).trans
    (hc.map_integral_le hk isClosed_Icc hx hint hki))

/-- Directed integer conversion in kernels(lo,hi), before division by M.
The input estimates are expressed in the same fixed-point units. -/
theorem kernels_round {i l u : ℕ} {a : ℝ} (hi : 0 < i)
    (hl : (l : ℝ) ≤ a) (hu : a ≤ (u : ℝ)) (m : ℕ) :
    ((2*m*l/i : ℕ) : ℝ) ≤ 2*m*a/i ∧
    2*m*a/i ≤ (( (2*m*u+i-1)/i : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < i := by exact_mod_cast hi
  have hn : (0 : ℝ) ≤ 2*m := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  constructor
  · apply (le_div_iff₀ hp).2
    apply le_trans _ (mul_le_mul_of_nonneg_left hl hn)
    exact_mod_cast Nat.div_mul_le_self (2*m*l) i
  · apply (div_le_iff₀ hp).2
    apply le_trans (mul_le_mul_of_nonneg_left hu hn)
    have h := ceil_bound (m := 2*m) (y := u) hi
    unfold idx at h
    exact_mod_cast h

/-- In refine.py the table bounds C, with the denominator evaluated at y/d
rather than the rounded mesh point. -/
theorem refine_upper {C : ℝ → ℝ} {U : ℕ → ℕ}
    (hm : 0 < m) (hd : 0 < d) (lo : d ≤ y) (hi : y ≤ 16*d)
    (hmon : MonotoneOn C (Icc 1 16))
    (ht : ∀ i ∈ Icc m (16*m), C ((i : ℝ) / m) ≤ U i) :
    2 * d * C ((y : ℝ) / d) / y ≤
      (( (2*d*U (idx m y d)+y-1)/y : ℕ) : ℝ) := by
  obtain ⟨hg, hb⟩ := grid hm hd lo hi
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : (0 : ℝ) < d := by exact_mod_cast hd
  have hg' : (idx m y d : ℝ) / m ∈ Icc 1 16 := by
    exact ⟨(one_le_div hp).2 (by exact_mod_cast hg.1),
      (div_le_iff₀ hp).2 (by exact_mod_cast hg.2)⟩
  have hy : (y : ℝ) / d ∈ Icc 1 16 := by
    exact ⟨(one_le_div hq).2 (by exact_mod_cast lo),
      (div_le_iff₀ hq).2 (by exact_mod_cast hi)⟩
  have hu := (hmon hy hg' hb).trans (ht _ hg)
  have hpos : (0 : ℝ) < y := by exact_mod_cast hd.trans_le lo
  apply (div_le_iff₀ hpos).2
  apply le_trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) hq.le))
  have h := ceil_bound (m := 2*d) (y := U (idx m y d)) (hd.trans_le lo)
  unfold idx at h ⊢
  exact_mod_cast h

end TwinPrimes.TwinUpperBound.ChordKernel3

#print axioms TwinPrimes.TwinUpperBound.ChordKernel3.old_decreasing
#print axioms TwinPrimes.TwinUpperBound.ChordKernel3.kernels_round
#print axioms TwinPrimes.TwinUpperBound.ChordKernel3.refine_upper
