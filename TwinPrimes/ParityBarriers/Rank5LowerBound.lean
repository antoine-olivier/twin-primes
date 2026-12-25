import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-5 Parity Barrier Lower Bound (`theta_*^(5) > 5/8`)

Formalizes in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only) the
theoretical core and final reduction of the certified continuous rank-5 lower bound
`theta_*^(5) > 5/8` (`verifiers/05-parity/j1_r5_lower_cert.py`):

1. **Supporting hyperplane / convexity lemma for `(∏ x_i)⁻¹`**
   (`inv_prod_ge_supporting_hyperplane`, plus specializations `_3`, `_4`, `_5`):
   For all `x_i, c_i > 0` (`i : Fin k`),
   `(1 / ∏ i, c i) * (1 - ∑ i, (x i - c i) / c i) ≤ 1 / ∏ i, x i`,
   proved directly via `Real.add_one_le_exp` and `Real.log_le_sub_one_of_pos`.
   Integrating over any rational simplex `T` with barycenter `c` kills the linear term
   and yields the M1 Jensen lower bound `∫_T (∏ x_i)⁻¹ ≥ Vol(T) / ∏ c_i`.

2. **Exact algebraic identity of the 35-term integer gadget `G_8`**
   (`gadget_g8_structure`, `gadget_g8_erasure_balance`, `gadget_g8_visible_divisors_cancel`,
   `g8_invisible_div_gt_five_eighths`, `gadget_g8_le_five_eighths_cancel`):
   - `35` valid partitions of `{0,1,2,3,4}`: rank-5 weight `-1`, rank-4 weights all `> 0`
     (sum `+7`), rank-3 weights all `< 0` (sum `-18`), rank-2 weights all `> 0` (sum `+20`),
     rank-1 prime erasure `-8`, with exact `d = 1` balance `(-1) + 7 - 18 + 20 - 8 = 0`.
   - Exact cancellation of EVERY divisor with weight `≤ 5/8` on the `G_8` chamber
     `0 < x₀ < x₁ < x₂ < x₃ < x₄`, `∑ x_i = 1`, `x₄ < 3/8`, `x₃ + x₄ > 5/8`.

3. **Final certificate reduction for `theta_*^(5) > 5/8`**
   (`rank5_five_eighths_erasure_gt_one`, `rank5_rescaling_strict_positivity`,
   `delta3_load_le_one`, `delta5_bands_le_one`):
   - From the M1 lower bounds `E_R3 ≥ 71178104 / 10^9`, `E_Q4 ≥ 557819175 / 10^9`,
     `E_G8 ≥ 382151613 / 10^9`, we obtain
     `E_R3 + E_Q4 + E_G8 ≥ 1011148892 / 10^9 = 505574446 / 500000000 > 1 + 1114889 / 10^8 > 1`.
   - Rescaling `δ` by `1 / E < 1` gives exact prime erasure `ν₁ = 0` and strict
     positivity `ν_k > 0` on `Δ_2..Δ_5` from the `Δ_3` load bound `≤ 999940920 / 10^9 < 1`
     and the four `Δ_5` band sums `141/200, 957/1000, 399/1000, 49/100 ≤ 1`.

@domain ParityBarriers
@role reduction
@status verified
@requires Mathlib.Analysis.SpecialFunctions.Log.Basic, Mathlib.Algebra.BigOperators.Fin, Mathlib.Tactic.Linarith, Mathlib.Tactic.NormNum, Mathlib.Tactic.Ring
@provides inv_prod_ge_supporting_hyperplane, inv_prod_ge_supporting_hyperplane_3, inv_prod_ge_supporting_hyperplane_4, inv_prod_ge_supporting_hyperplane_5, gadget_g8_structure, gadget_g8_erasure_balance, gadget_g8_visible_divisors_cancel, g8_invisible_div_gt_five_eighths, gadget_g8_le_five_eighths_cancel, rank5_five_eighths_erasure_gt_one, rank5_rescaling_strict_positivity, delta3_load_le_one, delta5_bands_le_one
@combines-with TwinPrimes.ParityBarriers.Rank4DivisorTest, TwinPrimes.ParityBarriers.Rank4ThresholdCert, TwinPrimes.ParityBarriers.ParityObstruction
-/

namespace TwinPrimes.ParityBarriers.Rank5LowerBound

/-! ### 1. Supporting hyperplane lemma for `(∏ i, x i)⁻¹` (M1 Jensen foundation) -/

/-- For all `x, c : Fin k → ℝ` with strictly positive entries, the reciprocal product
`1 / ∏ i, x i` lies above its tangent hyperplane at `c`:
`(1 / ∏ i, c i) * (1 - ∑ i, (x i - c i) / c i) ≤ 1 / ∏ i, x i`. -/
theorem inv_prod_ge_supporting_hyperplane {k : ℕ} (x c : Fin k → ℝ)
    (hx : ∀ i, 0 < x i) (hc : ∀ i, 0 < c i) :
    (1 / ∏ i, c i) * (1 - ∑ i, (x i - c i) / c i) ≤ 1 / ∏ i, x i := by
  have hpc : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
  have hlog : ∀ i : Fin k, Real.log (x i / c i) ≤ (x i - c i) / c i := by
    intro i
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hx i) (hc i))
    have h2 : (x i - c i) / c i = x i / c i - 1 := by
      rw [sub_div, div_self (ne_of_gt (hc i))]
    linarith
  have hsum : ∑ i : Fin k, Real.log (x i / c i) ≤ ∑ i : Fin k, (x i - c i) / c i :=
    Finset.sum_le_sum fun i _ => hlog i
  have hexp1 :
      1 - ∑ i : Fin k, (x i - c i) / c i ≤ Real.exp (-∑ i : Fin k, (x i - c i) / c i) := by
    have := Real.add_one_le_exp (-∑ i : Fin k, (x i - c i) / c i)
    linarith
  have hexp2 :
      Real.exp (-∑ i : Fin k, (x i - c i) / c i) ≤
        Real.exp (-∑ i : Fin k, Real.log (x i / c i)) :=
    Real.exp_le_exp.mpr (neg_le_neg hsum)
  have hexp3 : Real.exp (-∑ i : Fin k, Real.log (x i / c i)) = (∏ i, c i) / (∏ i, x i) := by
    rw [Real.exp_neg, Real.exp_sum]
    have hprod : ∏ i : Fin k, Real.exp (Real.log (x i / c i)) = (∏ i, x i) / (∏ i, c i) := by
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          Real.exp (Real.log (x i / c i)) = x i / c i :=
        fun i _ => Real.exp_log (div_pos (hx i) (hc i))
      rw [Finset.prod_congr rfl heq, Finset.prod_div_distrib]
    rw [hprod, inv_div]
  have hmain : 1 - ∑ i : Fin k, (x i - c i) / c i ≤ (∏ i, c i) / (∏ i, x i) :=
    hexp1.trans (hexp2.trans_eq hexp3)
  have hmul := mul_le_mul_of_nonneg_left hmain (le_of_lt (div_pos one_pos hpc))
  have hcancel : (1 / ∏ i, c i) * ((∏ i, c i) / ∏ i, x i) = 1 / ∏ i, x i := by
    calc (1 / ∏ i, c i) * ((∏ i, c i) / ∏ i, x i)
        = (∏ i, c i)⁻¹ * ((∏ i, c i) / ∏ i, x i) := by rw [one_div]
      _ = ((∏ i, c i)⁻¹ * (∏ i, c i)) / ∏ i, x i := by rw [← mul_div_assoc]
      _ = 1 / ∏ i, x i := by rw [inv_mul_cancel₀ (ne_of_gt hpc)]
  exact hmul.trans_eq hcancel

/-- Rank-3 (`Δ_3`) specialization of the supporting hyperplane inequality. -/
theorem inv_prod_ge_supporting_hyperplane_3
    {x₁ x₂ x₃ c₁ c₂ c₃ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    (1 / (c₁ * c₂ * c₃)) *
      (1 - ((x₁ - c₁) / c₁ + (x₂ - c₂) / c₂ + (x₃ - c₃) / c₃))
      ≤ 1 / (x₁ * x₂ * x₃) := by
  let xv : Fin 3 → ℝ := fun i => match i with | 0 => x₁ | 1 => x₂ | 2 => x₃
  let cv : Fin 3 → ℝ := fun i => match i with | 0 => c₁ | 1 => c₂ | 2 => c₃
  have hx : ∀ i : Fin 3, 0 < xv i := fun i => by fin_cases i <;> assumption
  have hc : ∀ i : Fin 3, 0 < cv i := fun i => by fin_cases i <;> assumption
  have h := inv_prod_ge_supporting_hyperplane xv cv hx hc
  rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.sum_univ_three] at h
  simpa [xv, cv] using h

/-- Rank-4 (`Δ_4`) specialization of the supporting hyperplane inequality. -/
theorem inv_prod_ge_supporting_hyperplane_4
    {x₁ x₂ x₃ x₄ c₁ c₂ c₃ c₄ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) (hx₄ : 0 < x₄)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) :
    (1 / (c₁ * c₂ * c₃ * c₄)) *
      (1 - ((x₁ - c₁) / c₁ + (x₂ - c₂) / c₂ + (x₃ - c₃) / c₃ + (x₄ - c₄) / c₄))
      ≤ 1 / (x₁ * x₂ * x₃ * x₄) := by
  let xv : Fin 4 → ℝ := fun i => match i with | 0 => x₁ | 1 => x₂ | 2 => x₃ | 3 => x₄
  let cv : Fin 4 → ℝ := fun i => match i with | 0 => c₁ | 1 => c₂ | 2 => c₃ | 3 => c₄
  have hx : ∀ i : Fin 4, 0 < xv i := fun i => by fin_cases i <;> assumption
  have hc : ∀ i : Fin 4, 0 < cv i := fun i => by fin_cases i <;> assumption
  have h := inv_prod_ge_supporting_hyperplane xv cv hx hc
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four] at h
  simpa [xv, cv] using h

/-- Rank-5 (`Δ_5`) specialization of the supporting hyperplane inequality. -/
theorem inv_prod_ge_supporting_hyperplane_5
    {x₁ x₂ x₃ x₄ x₅ c₁ c₂ c₃ c₄ c₅ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) (hx₄ : 0 < x₄) (hx₅ : 0 < x₅)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hc₅ : 0 < c₅) :
    (1 / (c₁ * c₂ * c₃ * c₄ * c₅)) *
      (1 - ((x₁ - c₁) / c₁ + (x₂ - c₂) / c₂ + (x₃ - c₃) / c₃ +
            (x₄ - c₄) / c₄ + (x₅ - c₅) / c₅))
      ≤ 1 / (x₁ * x₂ * x₃ * x₄ * x₅) := by
  let xv : Fin 5 → ℝ := fun i => match i with | 0 => x₁ | 1 => x₂ | 2 => x₃ | 3 => x₄ | 4 => x₅
  let cv : Fin 5 → ℝ := fun i => match i with | 0 => c₁ | 1 => c₂ | 2 => c₃ | 3 => c₄ | 4 => c₅
  have hx : ∀ i : Fin 5, 0 < xv i := fun i => by fin_cases i <;> assumption
  have hc : ∀ i : Fin 5, 0 < cv i := fun i => by fin_cases i <;> assumption
  have h := inv_prod_ge_supporting_hyperplane xv cv hx hc
  rw [Fin.prod_univ_five, Fin.prod_univ_five, Fin.sum_univ_five] at h
  simpa [xv, cv] using h

/-! ### 2. Exact algebraic identity of the 35-term integer gadget `G_8` -/

/-- The 35 integer terms of the rank-5 gadget `G_8`, where each block of a partition of
`{0, 1, 2, 3, 4}` is encoded as its 5-bit mask (`1={0}, 2={1}, 4={2}, 8={3}, 16={4}`)
in strictly increasing order. -/
def g8Terms : List (List ℕ × ℤ) :=
  [ -- k = 5 (1 term, coeff -1)
    ([1, 2, 4, 8, 16], -1),
    -- k = 4 (7 terms, all coeff +1)
    ([2, 4, 9, 16], 1),
    ([2, 4, 8, 17], 1),
    ([1, 4, 10, 16], 1),
    ([1, 4, 8, 18], 1),
    ([1, 2, 12, 16], 1),
    ([1, 2, 8, 20], 1),
    ([1, 2, 4, 24], 1),
    -- k = 3 (15 terms: 12 of coeff -1, 3 of coeff -2)
    ([1, 14, 16], -1),
    ([1, 8, 22], -1),
    ([2, 13, 16], -1),
    ([2, 8, 21], -1),
    ([4, 11, 16], -1),
    ([4, 8, 19], -1),
    ([1, 10, 20], -1),
    ([1, 12, 18], -1),
    ([2, 9, 20], -1),
    ([2, 12, 17], -1),
    ([4, 9, 18], -1),
    ([4, 10, 17], -1),
    ([2, 4, 25], -2),
    ([1, 4, 26], -2),
    ([1, 2, 28], -2),
    -- k = 2 (11 terms: 8 of coeff +1, 3 of coeff +4)
    ([15, 16], 1),
    ([8, 23], 1),
    ([14, 17], 1),
    ([9, 22], 1),
    ([13, 18], 1),
    ([10, 21], 1),
    ([11, 20], 1),
    ([12, 19], 1),
    ([1, 30], 4),
    ([2, 29], 4),
    ([4, 27], 4),
    -- k = 1 (1 term, prime erasure coeff -8)
    ([31], -8) ]

/-- Strict increasing order check on a list of bitmasks. -/
def isStrictlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlySorted (b :: t)

/-- Pairwise bitwise disjointness check on a list of bitmasks. -/
def isPairwiseDisjoint : List ℕ → Bool
  | [] => true
  | a :: t => t.all (fun b => decide ((a &&& b) = 0)) && isPairwiseDisjoint t

/-- Valid canonical partition of `{0,1,2,3,4}` (bitmask union `31`). -/
def g8ValidPartition (sp : List ℕ) : Bool :=
  isStrictlySorted sp &&
  sp.all (fun m => decide (0 < m)) &&
  isPairwiseDisjoint sp &&
  decide (sp.foldl (· ||| ·) 0 = 31)

/-- Sum of coefficients of rank-`k` terms in `g8Terms`. -/
def g8RankSum (k : ℕ) : ℤ :=
  (g8Terms.filter (fun p => decide (p.1.length = k))).foldl (fun acc p => acc + p.2) 0

/-- Decidable sublist check `sub ⊆ sp` (preserving order). -/
def isSublist : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a = b then isSublist as bs else isSublist (a :: as) bs

/-- All sublists of a list (preserving order). -/
def sublists : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: t =>
    let rest := sublists t
    rest ++ rest.map (a :: ·)

/-- Proper non-empty sublists of a partition `l`. -/
def properNonemptySublists (l : List ℕ) : List (List ℕ) :=
  (sublists l).filter (fun s => !s.isEmpty && decide (s.length < l.length))

/-- Total weighted coefficient of a proper divisor `sub` across all 35 terms of `G_8`.
When `sub = []`, this is the empty-divisor (`d = 1`) total coefficient sum. -/
def g8DivCoeff (sub : List ℕ) : ℤ :=
  (g8Terms.filter (fun p => isSublist sub p.1 && decide (sub.length < p.1.length))).foldl
    (fun acc p => acc + p.2) 0

/-- Multiplicity of index `j ∈ {0,1,2,3,4}` across the blocks of `sub`. -/
def bitCount (sub : List ℕ) (j : ℕ) : ℕ :=
  (sub.filter (fun m => m.testBit j)).length

/-- Structural invisibility test on the `G_8` chamber (`x₄ < 3/8` and `x₃ + x₄ > 5/8`):
the divisor union contains `{3,4}`, or `{0,1,2,3}`, or `{0,1,2,4}`. -/
def isInvisibleDiv (sub : List ℕ) : Bool :=
  (decide (1 ≤ bitCount sub 3) && decide (1 ≤ bitCount sub 4)) ||
  ((decide (1 ≤ bitCount sub 0) && (decide (1 ≤ bitCount sub 1) &&
    (decide (1 ≤ bitCount sub 2) && decide (1 ≤ bitCount sub 3)))) ||
   (decide (1 ≤ bitCount sub 0) && (decide (1 ≤ bitCount sub 1) &&
    (decide (1 ≤ bitCount sub 2) && decide (1 ≤ bitCount sub 4)))))

/-- All proper non-empty divisors arising from the 35 partitions of `G_8`. -/
def g8AllProperDivisors : List (List ℕ) :=
  g8Terms.flatMap (fun p => properNonemptySublists p.1)

/-- Weight of a single bitmask block `m ⊆ {0,1,2,3,4}` at log-parts `(x₀, x₁, x₂, x₃, x₄)`. -/
def maskWeight (x₀ x₁ x₂ x₃ x₄ : ℝ) (m : ℕ) : ℝ :=
  (if m.testBit 0 then x₀ else 0) +
  (if m.testBit 1 then x₁ else 0) +
  (if m.testBit 2 then x₂ else 0) +
  (if m.testBit 3 then x₃ else 0) +
  (if m.testBit 4 then x₄ else 0)

/-- Total log-weight of a divisor `sub : List ℕ`. -/
def divWeight (x₀ x₁ x₂ x₃ x₄ : ℝ) (sub : List ℕ) : ℝ :=
  (sub.map (maskWeight x₀ x₁ x₂ x₃ x₄)).sum

/-- Structural certification of `G_8`: 35 valid partitions of `{0,1,2,3,4}`,
weight `-1` on `k = 5`, strictly positive on `k = 2, 4`, strictly negative on `k = 3`,
and prime erasure `-8` on `k = 1`. -/
theorem gadget_g8_structure :
    g8Terms.length = 35 ∧
    (∀ p ∈ g8Terms, g8ValidPartition p.1 = true) ∧
    (∀ p ∈ g8Terms, p.1.length = 5 → p.2 = -1) ∧
    (∀ p ∈ g8Terms, p.1.length = 4 → 0 < p.2) ∧
    (∀ p ∈ g8Terms, p.1.length = 3 → p.2 < 0) ∧
    (∀ p ∈ g8Terms, p.1.length = 2 → 0 < p.2) ∧
    (∀ p ∈ g8Terms, p.1.length = 1 → p.2 = -8) := by
  decide

/-- Exact rank-by-rank coefficient balance of `G_8`:
`(-1) + 7 + (-18) + 20 = 8` on ranks `k = 5, 4, 3, 2`, cancelled by `-8` on primes (`k = 1`),
giving exact `d = 1` balance `g8DivCoeff [] = 0`. -/
theorem gadget_g8_erasure_balance :
    g8RankSum 5 = -1 ∧
    g8RankSum 4 = 7 ∧
    g8RankSum 3 = -18 ∧
    g8RankSum 2 = 20 ∧
    g8RankSum 1 = -8 ∧
    g8RankSum 5 + g8RankSum 4 + g8RankSum 3 + g8RankSum 2 = 8 ∧
    g8DivCoeff [] = 0 := by
  decide

private lemma mem_sublists_of_isSublist :
    ∀ (sp sub : List ℕ), isSublist sub sp = true → sub ∈ sublists sp
  | [], [], _ => by simp [sublists]
  | [], _ :: _, h => by simp [isSublist] at h
  | b :: bs, [], _ => by
    simp only [sublists, List.mem_append]
    exact Or.inl (mem_sublists_of_isSublist bs [] (by simp [isSublist]))
  | b :: bs, a :: as, h => by
    simp only [isSublist] at h
    simp only [sublists, List.mem_append, List.mem_map]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true] at h
      exact Or.inr ⟨as, mem_sublists_of_isSublist bs as h, rfl⟩
    · simp only [hab, ite_false] at h
      exact Or.inl (mem_sublists_of_isSublist bs (a :: as) h)

set_option maxRecDepth 8000 in
private theorem g8_all_proper_divisors_check :
    ∀ s ∈ g8AllProperDivisors, isInvisibleDiv s = true ∨ g8DivCoeff s = 0 := by
  decide

/-- Every structurally visible divisor (`isInvisibleDiv sub = false`, including `sub = []`)
has exact total coefficient `0` in `G_8`. -/
theorem gadget_g8_visible_divisors_cancel (sub : List ℕ)
    (hvis : isInvisibleDiv sub = false) :
    g8DivCoeff sub = 0 := by
  cases sub with
  | nil => exact gadget_g8_erasure_balance.2.2.2.2.2.2
  | cons a as =>
    by_cases hhit :
        ∃ p ∈ g8Terms, isSublist (a :: as) p.1 = true ∧ (a :: as).length < p.1.length
    · rcases hhit with ⟨p, hp, hsub, hlen⟩
      have hmem : a :: as ∈ g8AllProperDivisors := by
        rw [g8AllProperDivisors, List.mem_flatMap]
        refine ⟨p, hp, ?_⟩
        rw [properNonemptySublists, List.mem_filter]
        refine ⟨mem_sublists_of_isSublist p.1 (a :: as) hsub, ?_⟩
        simp [List.length_cons] at hlen ⊢
        omega
      rcases g8_all_proper_divisors_check (a :: as) hmem with htrue | hzero
      · rw [hvis] at htrue
        exact Bool.noConfusion htrue
      · exact hzero
    · have hnil :
          g8Terms.filter
            (fun p => isSublist (a :: as) p.1 && decide ((a :: as).length < p.1.length)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hsub hlen
        exact hhit ⟨p, hp, hsub, hlen⟩
      unfold g8DivCoeff
      rw [hnil]
      rfl

private lemma bitCount_cons (m : ℕ) (ms : List ℕ) (j : ℕ) :
    (bitCount (m :: ms) j : ℝ) =
      (if m.testBit j then (1 : ℝ) else 0) + (bitCount ms j : ℝ) := by
  unfold bitCount
  cases hm : m.testBit j
  · simp [hm]
  · simp [hm]; ring

private lemma divWeight_eq_bitCount_sum (x₀ x₁ x₂ x₃ x₄ : ℝ) (sub : List ℕ) :
    divWeight x₀ x₁ x₂ x₃ x₄ sub =
      (bitCount sub 0 : ℝ) * x₀ + (bitCount sub 1 : ℝ) * x₁ +
      (bitCount sub 2 : ℝ) * x₂ + (bitCount sub 3 : ℝ) * x₃ +
      (bitCount sub 4 : ℝ) * x₄ := by
  induction sub with
  | nil => simp [divWeight, bitCount]
  | cons m ms ih =>
    have hcons : divWeight x₀ x₁ x₂ x₃ x₄ (m :: ms) =
        maskWeight x₀ x₁ x₂ x₃ x₄ m + divWeight x₀ x₁ x₂ x₃ x₄ ms := by
      simp [divWeight]
    rw [hcons, ih, bitCount_cons m ms 0, bitCount_cons m ms 1,
        bitCount_cons m ms 2, bitCount_cons m ms 3, bitCount_cons m ms 4]
    unfold maskWeight
    have hbit : ∀ (b : Bool) (v : ℝ), (if b then (1 : ℝ) else 0) * v = if b then v else 0 := by
      intro b v; cases b <;> simp
    rw [add_mul, add_mul, add_mul, add_mul, add_mul,
        hbit _ x₀, hbit _ x₁, hbit _ x₂, hbit _ x₃, hbit _ x₄]
    ring

/-- On the `G_8` chamber (`0 < x₀ < x₁ < x₂ < x₃ < x₄`, `∑ x_i = 1`, `x₄ < 3/8`,
`x₃ + x₄ > 5/8`), every structurally invisible divisor strictly exceeds `5/8`. -/
theorem g8_invisible_div_gt_five_eighths
    {x₀ x₁ x₂ x₃ x₄ : ℝ}
    (hx0 : 0 < x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 1)
    (hx4 : x₄ < (3 : ℝ) / 8)
    (hsB : (5 : ℝ) / 8 < x₃ + x₄)
    (sub : List ℕ)
    (hinv : isInvisibleDiv sub = true) :
    (5 : ℝ) / 8 < divWeight x₀ x₁ x₂ x₃ x₄ sub := by
  rw [divWeight_eq_bitCount_sum]
  have hx1 : 0 < x₁ := by linarith
  have hx2 : 0 < x₂ := by linarith
  have hx3 : 0 < x₃ := by linarith
  have hx4_pos : 0 < x₄ := by linarith
  have hc0 : (0 : ℝ) ≤ (bitCount sub 0 : ℝ) := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ (bitCount sub 1 : ℝ) := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ (bitCount sub 2 : ℝ) := Nat.cast_nonneg _
  have hc3 : (0 : ℝ) ≤ (bitCount sub 3 : ℝ) := Nat.cast_nonneg _
  have hc4 : (0 : ℝ) ≤ (bitCount sub 4 : ℝ) := Nat.cast_nonneg _
  simp only [isInvisibleDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hinv
  rcases hinv with ⟨h3, h4⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h4⟩
  · have h3' : (1 : ℝ) ≤ (bitCount sub 3 : ℝ) := Nat.one_le_cast.mpr h3
    have h4' : (1 : ℝ) ≤ (bitCount sub 4 : ℝ) := Nat.one_le_cast.mpr h4
    nlinarith
  · have h0' : (1 : ℝ) ≤ (bitCount sub 0 : ℝ) := Nat.one_le_cast.mpr h0
    have h1' : (1 : ℝ) ≤ (bitCount sub 1 : ℝ) := Nat.one_le_cast.mpr h1
    have h2' : (1 : ℝ) ≤ (bitCount sub 2 : ℝ) := Nat.one_le_cast.mpr h2
    have h3' : (1 : ℝ) ≤ (bitCount sub 3 : ℝ) := Nat.one_le_cast.mpr h3
    nlinarith
  · have h0' : (1 : ℝ) ≤ (bitCount sub 0 : ℝ) := Nat.one_le_cast.mpr h0
    have h1' : (1 : ℝ) ≤ (bitCount sub 1 : ℝ) := Nat.one_le_cast.mpr h1
    have h2' : (1 : ℝ) ≤ (bitCount sub 2 : ℝ) := Nat.one_le_cast.mpr h2
    have h4' : (1 : ℝ) ≤ (bitCount sub 4 : ℝ) := Nat.one_le_cast.mpr h4
    nlinarith

/-- On the `G_8` chamber, EVERY divisor of log-weight `≤ 5/8` cancels identically in `G_8`. -/
theorem gadget_g8_le_five_eighths_cancel
    {x₀ x₁ x₂ x₃ x₄ : ℝ}
    (hx0 : 0 < x₀) (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 1)
    (hx4 : x₄ < (3 : ℝ) / 8)
    (hsB : (5 : ℝ) / 8 < x₃ + x₄)
    (sub : List ℕ)
    (hle : divWeight x₀ x₁ x₂ x₃ x₄ sub ≤ (5 : ℝ) / 8) :
    g8DivCoeff sub = 0 := by
  cases hinv : isInvisibleDiv sub
  · exact gadget_g8_visible_divisors_cancel sub hinv
  · have hgt := g8_invisible_div_gt_five_eighths hx0 h01 h12 h23 h34 hsum hx4 hsB sub hinv
    linarith

/-! ### 3. Final reduction of the certified `theta_*^(5) > 5/8` bound -/

/-- Final total prime-erasure reduction at `theta = 5/8`:
from the three certified M1 lower bounds
`E_R3 ≥ 71178104 / 10^9`, `E_Q4 ≥ 557819175 / 10^9`, `E_G8 ≥ 382151613 / 10^9`,
their sum satisfies `E_R3 + E_Q4 + E_G8 ≥ 505574446 / 500000000 = 1011148892 / 10^9`,
with strict margin `> 1114889 / 10^8` above `1`. -/
theorem rank5_five_eighths_erasure_gt_one
    {E_R3 E_Q4 E_G8 : ℝ}
    (hR3 : (71178104 : ℝ) / 1000000000 ≤ E_R3)
    (hQ4 : (557819175 : ℝ) / 1000000000 ≤ E_Q4)
    (hG8 : (382151613 : ℝ) / 1000000000 ≤ E_G8) :
    (505574446 : ℝ) / 500000000 ≤ E_R3 + E_Q4 + E_G8 ∧
    1 + (1114889 : ℝ) / 100000000 < E_R3 + E_Q4 + E_G8 ∧
    (1 : ℝ) < E_R3 + E_Q4 + E_G8 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Rescaling a signed modification `δ` with total prime erasure `E > 1` by `1 / E < 1`
gives exact prime erasure (`1 - (1 / E) * E = 0`) and strict pointwise positivity
(`1 - (1 / E) * ρ > 0`) at every point where the unscaled load satisfies `ρ ≤ 1`. -/
theorem rank5_rescaling_strict_positivity
    {E ρ : ℝ} (hE : 1 < E) (hρ : ρ ≤ 1) :
    0 < 1 - (1 / E) * ρ ∧ 1 - (1 / E) * E = 0 := by
  have hE0 : 0 < E := by linarith
  have hinv_lt : 1 / E < 1 := by rw [div_lt_one hE0]; exact hE
  have hinv_pos : 0 < 1 / E := div_pos one_pos hE0
  constructor
  · nlinarith
  · rw [one_div, inv_mul_cancel₀ (ne_of_gt hE0), sub_self]

/-- Certified `Δ_3 \ R_{3,pur}` maximum load upper bound (`999940920 / 10^9 ≤ 1`,
in fact strictly `< 1`). -/
theorem delta3_load_le_one {load3 : ℝ}
    (hload : load3 ≤ (999940920 : ℝ) / 1000000000) :
    load3 ≤ 1 ∧ load3 < 1 := by
  constructor <;> linarith

/-- Exact rational verification of the four disjoint `Δ_5` band capacities of `G_8`:
`141/200 ≤ 1`, `957/1000 ≤ 1`, `399/1000 ≤ 1`, `49/100 ≤ 1`. -/
theorem delta5_bands_le_one :
    ((120 : ℚ) / 1000 + 141 / 1000 + 159 / 1000 + 285 / 1000 = 141 / 200 ∧
      (141 : ℚ) / 200 ≤ 1) ∧
    ((58 : ℚ) / 1000 + 63 / 1000 + 80 / 1000 + 138 / 1000 +
      106 / 1000 + 192 / 1000 + 320 / 1000 = 957 / 1000 ∧
      (957 : ℚ) / 1000 ≤ 1) ∧
    ((122 : ℚ) / 1000 + 251 / 1000 + 26 / 1000 = 399 / 1000 ∧
      (399 : ℚ) / 1000 ≤ 1) ∧
    ((444 : ℚ) / 1000 + 46 / 1000 = 49 / 100 ∧
      (49 : ℚ) / 100 ≤ 1) := by
  norm_num

#print axioms inv_prod_ge_supporting_hyperplane
#print axioms inv_prod_ge_supporting_hyperplane_3
#print axioms inv_prod_ge_supporting_hyperplane_4
#print axioms inv_prod_ge_supporting_hyperplane_5
#print axioms gadget_g8_structure
#print axioms gadget_g8_erasure_balance
#print axioms gadget_g8_visible_divisors_cancel
#print axioms g8_invisible_div_gt_five_eighths
#print axioms gadget_g8_le_five_eighths_cancel
#print axioms rank5_five_eighths_erasure_gt_one
#print axioms rank5_rescaling_strict_positivity
#print axioms delta3_load_le_one
#print axioms delta5_bands_le_one

end TwinPrimes.ParityBarriers.Rank5LowerBound
