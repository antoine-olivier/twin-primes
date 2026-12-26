import TwinPrimes.H1Record154.Endpoint
import TwinPrimes.H1Record156.VaughanWindow

/-!
# An exact divisor test at diameter 154

A squarefree factor removes proper prime powers exactly. A second,
independent divisor polynomial is squared only at the left endpoint.
It equals one if the right endpoint is prime. All weights may vary with
the window, and no asymptotic hypotheses about the 156 sieve are used.
The sign of the final Type I plus Type II expression is not proved.
-/

set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset Filter ArithmeticFunction
open TwinPrimes.H1Record156
open TwinPrimes.AnalyticFoundations.VaughanIdentity
noncomputable section

/-- A squarefree mask divided by the local logarithm. -/
def mask (m : ℕ) : ℝ := if Squarefree m then (Real.log m)⁻¹ else 0

def hit (m : ℕ) : ℝ := if m.Prime then 1 else 0

theorem mask_exact (m : ℕ) : vonMangoldt m * mask m = hit m := by
  by_cases hp : m.Prime
  · have hl := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1 : ℝ) < m)
    rw [hit, ite_eq_left hp, mask, ite_eq_left hp.prime.squarefree,
      vonMangoldt_apply_prime hp, mul_inv_cancel₀ hl.ne']
  rw [hit, ite_eq_right hp]
  by_cases hs : Squarefree m
  · have hz : vonMangoldt m = 0 := by
      apply vonMangoldt_eq_zero_iff.mpr
      rintro ⟨p, k, hpr, hk, rfl⟩
      by_cases he : k = 1
      · rw [he, pow_one] at hp
        exact hp (Nat.prime_iff.mpr hpr)
      exact hpr.not_unit (hs p (by rw [← sq]; exact pow_dvd_pow p (by omega)))
    rw [hz, zero_mul]
  · simp [mask, hs]

/-- Every divisor used in the correction is proper on the whole window. -/
def rightPoly (a : ℕ → ℝ) (N n : ℕ) : ℝ :=
  1 + ∑ d ∈ Icc 2 N, if d ∣ n + 156 then a d else 0

theorem rightPoly_prime (a : ℕ → ℝ) {N n : ℕ} (hn : N ≤ n)
    (hp : (n + 156).Prime) : rightPoly a N n = 1 := by
  unfold rightPoly
  rw [sum_eq_zero, add_zero]
  intro d hd
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
  apply ite_eq_right
  intro h
  rcases (Nat.dvd_prime hp).mp h with h | h <;> omega

/-- Only one primality test occurs in each summand. -/
def debit (w a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ico N (2*N), hit n * (w n * rightPoly a N n ^ 2)

/-- The corrected excess is nonpositive on every window without a short pair. -/
theorem gain_le_debit (N : ℕ) (w a : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hno : ¬ ShortPair N) : windowGain (Ico N (2*N)) w ≤ debit w a N := by
  apply sum_le_sum
  intro n hn
  have hn' := (mem_Ico.mp hn).1
  have hnone : ¬ ShortPair n := by
    rintro ⟨p,q,hp,hpq⟩
    exact hno ⟨p,q,hn'.trans hp,hpq⟩
  rw [max_eq_right (hw n)]
  by_cases hr : 2 ≤ h34PrimeCount n
  · obtain ⟨he,hc⟩ := only_endpoints n hnone hr
    rw [hc, hit, ite_eq_left he.1, rightPoly_prime a hn' he.2.1]
    norm_num
  have hle : (h34PrimeCount n : ℝ) ≤ 1 := by
    exact_mod_cast (show h34PrimeCount n ≤ 1 by omega)
  refine (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hw n)).trans ?_
  have hhit : 0 ≤ hit n := by unfold hit; split <;> norm_num
  exact mul_nonneg hhit (mul_nonneg (hw n) (sq_nonneg _))

/-- The mask and the entire endpoint correction are included before Vaughan
splitting, so all multi-shift contributions keep their multiplicities. -/
def testWeight (w a : ℕ → ℝ) (N m : ℕ) : ℝ :=
  mask m * (foldedWeight (fun _ => w) N m -
    if m ∈ Ico N (2*N) then w m * rightPoly a N m ^ 2 else 0)

def test (w a : ℕ → ℝ) (N U V : ℕ) : ℝ :=
  vaughanI (testWeight w a N) (shiftBound N) U V +
  vaughanII (testWeight w a N) (shiftBound N) U V -
  ∑ n ∈ Ico N (2*N), w n

theorem test_eq (w a : ℕ → ℝ) (N U V : ℕ) (hV : V < N)
    (hw : ∀ n, 0 ≤ w n) (hw' : ∀ n, w n ≤ 1) :
    test w a N U V = windowGain (Ico N (2*N)) w - debit w a N := by
  have hzero : (∑ m ∈ Icc 1 (min (shiftBound N) V),
      vonMangoldt m * testWeight w a N m) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have h := ((mem_Icc.mp hm).2.trans (min_le_right _ _)).trans_lt hV
    have hh : m ∉ Ico N (2*N) := fun hmem => h.not_ge (mem_Ico.mp hmem).1
    simp [testWeight, foldedWeight_eq_zero _ h, hh]
  have hv : (∑ m ∈ Icc 1 (shiftBound N), vonMangoldt m * testWeight w a N m) =
      vaughanI (testWeight w a N) (shiftBound N) U V +
      vaughanII (testWeight w a N) (shiftBound N) U V := by
    rw [sum_vonMangoldt_mul_vaughan _ _ U V, hzero, zero_add]
    rfl
  have hsub : Ico N (2*N) ⊆ Icc 1 (shiftBound N) := by
    intro m hm
    obtain ⟨hl,hu⟩ := mem_Ico.mp hm
    exact mem_Icc.mpr (by unfold shiftBound; omega)
  have hc : (∑ m ∈ Icc 1 (shiftBound N), hit m *
      (if m ∈ Ico N (2*N) then w m * rightPoly a N m ^ 2 else 0)) = debit w a N := by
    rw [← sum_subset hsub (fun m _ hm => by simp [hm])]
    exact sum_congr rfl fun m hm => by rw [ite_eq_left hm]
  unfold test
  rw [← hv, windowGain_eq]
  simp only [testWeight, ← mul_assoc, mask_exact]
  simp only [mul_sub, sum_sub_distrib]
  rw [hc, sum_foldedWeight (fun _ => w) N hit]
  simp only [min_eq_right (hw' _), max_eq_right (hw _), sum_filter, hit,
    ite_mul, one_mul, zero_mul]
  ring

/-- No lower bound on the size of the surplus is needed. -/
theorem pair_of_test (w a : ℕ → ℝ) (N U V : ℕ) (hV : V < N)
    (hw : ∀ n, 0 ≤ w n) (hw' : ∀ n, w n ≤ 1) (ht : 0 < test w a N U V) :
    ShortPair N := by
  rw [test_eq w a N U V hV hw hw'] at ht
  by_contra hno
  exact (not_lt.mpr (gain_le_debit N w a hw hno)) (sub_pos.mp ht)

theorem primeGapLiminf_le_154_of_test
    (h : ∃ᶠ N in atTop, ∃ (w a : ℕ → ℝ) (U V : ℕ), V < N ∧
      (∀ n, 0 ≤ w n) ∧ (∀ n, w n ≤ 1) ∧ 0 < test w a N U V) :
    primeGapLiminf ≤ (154 : EReal) := by
  apply primeGapLiminf_le_of_unbounded_pairs 154
  intro M
  obtain ⟨N,hN,w,a,U,V,hV,hw,hw',ht⟩ := frequently_atTop.mp h M
  obtain ⟨p,q,hp,hpq⟩ := pair_of_test w a N U V hV hw hw' ht
  exact ⟨p,q,hN.trans hp,hpq⟩

#print axioms mask_exact
#print axioms gain_le_debit
#print axioms test_eq
#print axioms pair_of_test
#print axioms primeGapLiminf_le_154_of_test
end
end TwinPrimes.H1Record154
