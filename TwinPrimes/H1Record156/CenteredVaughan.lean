import TwinPrimes.H1Record156.TypeIIMoment
import TwinPrimes.H1Record156.VaughanWindow

/-!
# The centered Type II sum on its effective support

The comparison term g is arbitrary. Only the variance of the inner sums
about g enters the error bound. No estimate for this variance is assumed.

@domain H1Record156
@role type-II-dispersion
@status proved
@requires TypeIIMoment, VaughanWindow
-/

namespace TwinPrimes.H1Record156
open Finset ArithmeticFunction
open TwinPrimes.AnalyticFoundations.VaughanIdentity
noncomputable section

def innerMangoldt (f : ℕ → ℝ) (B V k : ℕ) : ℝ :=
  ∑ m ∈ Icc (V + 1) (B / k), vonMangoldt m * f (k * m)

theorem vaughanII_support (f : ℕ → ℝ) (B U V : ℕ) :
    vaughanII f B U V =
      ∑ k ∈ Icc (U + 1) (B / (V + 1)),
        (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k * innerMangoldt f B V k := by
  rw [vaughanII]
  change (∑ k ∈ Icc (U + 1) B, (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k *
    innerMangoldt f B V k) = _
  symm
  refine sum_subset (Icc_subset_Icc_right (Nat.div_le_self _ _)) ?_
  intro k hk hk'
  have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le U) (mem_Icc.mp hk).1
  have he : B / k < V + 1 := by
    by_contra! h
    exact hk' (mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (Nat.le_div_iff_mul_le (Nat.succ_pos V)).mpr
      (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hk0).mp h)⟩)
  simp [innerMangoldt, Icc_eq_empty_of_lt he]

/-- A direct estimate of the signed error for any choice of main term. -/
theorem vaughanII_centered_sq (f g : ℕ → ℝ) (B U V : ℕ) (hU : 0 < U) :
    (vaughanII f B U V -
      ∑ k ∈ Icc (U + 1) (B / (V + 1)),
        (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k * g k)^2 ≤
    ((↑(B / (V + 1)) : ℝ) * (∑ r ∈ Icc 1 U, (1 : ℝ) / r) + (U : ℝ)^2) *
      ∑ k ∈ Icc (U + 1) (B / (V + 1)), (innerMangoldt f B V k - g k)^2 := by
  rw [vaughanII_support, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (sum_mul_sq_le_sq_mul_sq (Icc (U + 1) (B / (V + 1)))
    (fun k => (truncGt (moebius : ArithmeticFunction ℝ) U * zeta) k)
    (fun k => innerMangoldt f B V k - g k)).trans
    (mul_le_mul_of_nonneg_right (typeII_mean_square _ _ hU)
      (sum_nonneg fun _ _ => sq_nonneg _))

end
#print axioms vaughanII_support
#print axioms vaughanII_centered_sq
end TwinPrimes.H1Record156
