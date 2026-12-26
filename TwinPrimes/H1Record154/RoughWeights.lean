import TwinPrimes.H1Record154.OptimalDebit

/-!
# Explicit weights for the 154-gap test

Keep translates with at least two surviving sites, one of them interior.
The two endpoint sites count as one opportunity. All selection is by
divisibility and squarefreeness. The sign criterion at the end is open.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset Filter TwinPrimes.H1Record156
noncomputable section

def survivors (z n : ℕ) : Finset ℕ :=
  h34Set.filter fun h => ∀ d ∈ Icc 2 z, ¬ d ∣ n + h

def viable (z n : ℕ) : Prop :=
  2 ≤ (survivors z n).card ∧ ¬ survivors z n ⊆ ({0,156} : Finset ℕ)

open scoped Classical in
def trimmed (z : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if viable z n then w n else 0

def score (n : ℕ) : ℝ := (h34PrimeCount n : ℝ) - 1 - hit n * hit (n+156)

theorem score_positive_viable {n z : ℕ} (hz : z < n) (hp : 0 < score n) :
    viable z n := by
  let T := h34Set.filter (fun h => (n+h).Prime)
  have ht : T ⊆ survivors z n := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨h1, ?_⟩
    intro d hd hdv
    obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    rcases (Nat.dvd_prime h2).mp hdv with h | h <;> omega
  have h2 : 2 ≤ T.card := by
    by_contra! h
    have hc : (h34PrimeCount n : ℝ) ≤ 1 := by
      exact_mod_cast (show h34PrimeCount n ≤ 1 from Nat.le_of_lt_succ h)
    have hnn : ∀ m, 0 ≤ hit m := by intro m; unfold hit; split <;> norm_num
    exact hp.not_ge (sub_nonpos.mpr ((sub_nonpos.mpr hc).trans
      (mul_nonneg (hnn n) (hnn (n+156)))))
  refine ⟨h2.trans (card_le_card ht), fun hs => ?_⟩
  have he : T = ({0,156} : Finset ℕ) :=
    eq_of_subset_of_card_le (ht.trans hs)
      (by rw [show ({0,156} : Finset ℕ).card = 2 by decide]; exact h2)
  have h0 := (mem_filter.mp (show 0 ∈ T by rw [he]; simp)).2
  have h156 := (mem_filter.mp (show 156 ∈ T by rw [he]; simp)).2
  have hc : h34PrimeCount n = 2 := by change T.card = 2; rw [he]; decide
  simp only [Nat.add_zero] at h0
  norm_num [score, hc, hit, h0, h156] at hp

/-- Deleting impossible translates can only increase the ideal surplus. -/
theorem trim_improves {n z : ℕ} (hz : z < n) (w : ℕ → ℝ) (hw : 0 ≤ w n) :
    score n * w n ≤ score n * trimmed z w n := by
  unfold trimmed
  split
  · exact le_rfl
  next h =>
    rw [mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt fun hpos => h (score_positive_viable hz hpos)) hw

def coefficient (b : Bool) : ℕ → ℝ := if b then bernCoeff else mobCoeff

def trial (b : Bool) (z : ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  splitWeight b (trimmed z w)

theorem trial_bounds {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, w n ≤ 1)
    (b : Bool) (z : ℕ) (n : ℕ) : 0 ≤ trial b z w n ∧ trial b z w n ≤ 1 := by
  unfold trial splitWeight trimmed
  split_ifs <;> simp [hw,hu]

def value (w : ℕ → ℝ) (z N : ℕ) (b : Bool) : ℝ :=
  test (trial b z w) (coefficient b) N (Nat.sqrt N) (Nat.sqrt N)

private theorem sqrt_lt {N : ℕ} (hN : 156 ≤ N) : Nat.sqrt N < N := by
  have h := Nat.sqrt_le N
  nlinarith

theorem combined_value (N z : ℕ) (hN : 156 ≤ N) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, w n ≤ 1) :
    value w z N true + value w z N false =
      ∑ n ∈ Ico N (2*N), score n * trimmed z w n := by
  have hl := fun b n => (trial_bounds hw hu b z n).1
  have hh := fun b n => (trial_bounds hw hu b z n).2
  unfold value
  rw [test_eq _ _ _ _ _ (sqrt_lt hN) (hl true) (hh true),
      test_eq _ _ _ _ _ (sqrt_lt hN) (hl false) (hh false), sub_add_sub_comm]
  change _ - (debit (splitWeight true (trimmed z w)) bernCoeff N +
    debit (splitWeight false (trimmed z w)) mobCoeff N) = _
  rw [debit_optimal N hN]
  unfold windowGain pairMass
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [max_eq_right (hl true n), max_eq_right (hl false n)]
  unfold score trial splitWeight
  cases h : decide (Squarefree (n+156)) <;> simp <;> ring

/-- This lower bound is uniform over all previous endpoint polynomials.
The two explicit trials are independent of their coefficients. -/
theorem dominates (N z U V : ℕ) (hN : 156 ≤ N) (hz : z < N) (hV : V < N)
    (w a : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, w n ≤ 1) :
    test w a N U V ≤ value w z N true + value w z N false := by
  rw [test_eq w a N U V hV hw hu, combined_value N z hN w hw hu]
  unfold windowGain debit
  rw [← sum_sub_distrib]
  refine sum_le_sum fun n hn => le_trans ?_
    (trim_improves (hz.trans_le (mem_Ico.mp hn).1) w (hw n))
  rw [max_eq_right (hw n)]
  unfold score
  by_cases hp : n.Prime
  · rw [hit, ite_eq_left hp]
    by_cases hq : (n+156).Prime
    · rw [rightPoly_prime a (mem_Ico.mp hn).1 hq, hit, ite_eq_left hq]
      exact le_of_eq (by ring)
    · rw [hit, ite_eq_right hq, one_mul, mul_zero, sub_zero]
      exact sub_le_self _ (mul_nonneg (hw n) (sq_nonneg _))
  · simp [hit,hp]

/-- At every successful window one of the explicit branches is positive. -/
theorem short_of_combined {N z : ℕ} (hN : 156 ≤ N) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, w n ≤ 1)
    (hp : 0 < value w z N true + value w z N false) : ShortPair N := by
  have hex : ∃ b, 0 < value w z N b := by
    by_contra! h
    exact hp.not_ge (add_nonpos (h true) (h false))
  obtain ⟨b,hb⟩ := hex
  exact pair_of_test _ _ _ _ _ (sqrt_lt hN) (fun n => (trial_bounds hw hu b z n).1)
    (fun n => (trial_bounds hw hu b z n).2) hb

/-- With base weight one all weights and coefficients are prescribed by
the cutoff. The remaining assertion is positivity arbitrarily far out. -/
theorem of_rough_positivity (z : ℕ → ℕ)
    (h : ∃ᶠ N in atTop, 0 < value (fun _ => 1) (z N) N true +
      value (fun _ => 1) (z N) N false) : primeGapLiminf ≤ (154 : EReal) := by
  apply primeGapLiminf_le_of_unbounded_pairs 154
  intro M
  obtain ⟨N,hN,hpos⟩ := frequently_atTop.mp h (max M 156)
  obtain ⟨p,q,hp,hpq⟩ := short_of_combined ((le_max_right _ _).trans hN)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) hpos
  exact ⟨p,q,((le_max_left _ _).trans hN).trans hp,hpq⟩

#print axioms combined_value
#print axioms dominates
#print axioms short_of_combined
#print axioms of_rough_positivity
end
end TwinPrimes.H1Record154
