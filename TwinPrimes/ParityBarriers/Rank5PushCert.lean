import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-5 Parity Barrier Push Certificate (`theta_*^(5) > 79/125 = 0.632 > 5/8`)

Formalizes in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only) the
algebraic core of the full Möbius lattice gadget `Π_5` and the final certificate reduction
for the continuous rank-5 lower bound `theta_*^(5) > 79/125 = 0.632`
(`verifiers/05-parity/j1_r5_lower_push.py`):

1. **Exact algebraic identity of the 52-term Möbius gadget `Π_5` (erasure 24)**
   (`pi5_structure`, `pi5_erasure_balance`, `pi5_visible_divisors_cancel`,
   `pi5_size4_div_gt_theta`, `pi5_le_theta_cancel`):
   - All `52` distinct valid partitions of `{0,1,2,3,4}` weighted by `-μ_{Π_5}(0̂, π)`:
     rank-5 weight `-1` (1 term), rank-4 weights all `> 0` (10 terms, sum `+10`),
     rank-3 weights all `< 0` (25 terms, sum `-35`), rank-2 weights all `> 0`
     (15 terms, sum `+50`), rank-1 prime erasure `-24` (1 term), with exact `d = 1`
     balance `(-1) + 10 - 35 + 50 - 24 = 0`.
   - Exact cancellation of EVERY proper divisor except those whose blocks partition one of
     the `5` subsets of size `4` of `{0,1,2,3,4}`.
   - Consequently, for EVERY `θ : ℝ` and EVERY `x₀ ≤ x₁ ≤ x₂ ≤ x₃ ≤ x₄` with `∑ x_i = 1`
     and `x₄ < 1 - θ` (including points outside `B_5(θ)`), every non-cancelling divisor has
     weight `1 - x_j ≥ 1 - x₄ > θ`, so EVERY divisor of weight `≤ θ` cancels identically
     in `Π_5`.

2. **Final certificate reduction for `theta_*^(5) > 79/125 = 0.632`**
   (`rank5_push_79_125_gt_one`, `delta3_push_load_le_one`, `delta5_push_bands_le_one`,
   `pascadi_five_eighths_lt_rank5_push`):
   - From the four certified M1 lower bounds
     `E_R3 ≥ 36664182 / 10^9`, `E_Q4 ≥ 433483572 / 10^9`,
     `E_G8 ≥ 447253227 / 10^9`, `E_Pi5 ≥ 87181294 / 10^9`,
     we obtain `E_R3 + E_Q4 + E_G8 + E_Pi5 ≥ 1004582275 / 10^9 > 1 + 458227 / 10^8 > 1`.
   - Certified `Δ_3` maximum load bound `≤ 999981000 / 10^9 < 1` and exact rational
     verification of the `5` `Δ_5` capacity bounds (`49793/50000`, `49743/50000`,
     `19343/50000`, `2487/2500`, `41/2500 ≤ 1`), which together with
     `Rank5LowerBound.rank5_rescaling_strict_positivity` yield `ν₁ = 0` and `ν_k > 0`
     on `Δ_2..Δ_5`.
   - **Pascadi corollary**: `(5 : ℝ) / 8 < 79 / 125` with exact gap `7 / 1000`, showing that
     the level `5/8` lies strictly below the certified rank `1..5` barrier threshold.

@domain ParityBarriers
@role reduction
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Tactic.Linarith, Mathlib.Tactic.NormNum, Mathlib.Tactic.Ring
@provides pi5_structure, pi5_erasure_balance, pi5_visible_divisors_cancel, pi5_size4_div_gt_theta, pi5_le_theta_cancel, rank5_push_79_125_gt_one, delta3_push_load_le_one, delta5_push_bands_le_one, pascadi_five_eighths_lt_rank5_push
@combines-with TwinPrimes.ParityBarriers.Rank5LowerBound, TwinPrimes.ParityBarriers.Rank4DivisorTest, TwinPrimes.ParityBarriers.Rank4ThresholdCert, TwinPrimes.ParityBarriers.ParityObstruction
-/

namespace TwinPrimes.ParityBarriers.Rank5PushCert

/-! ### 1. Exact algebraic identity of the 52-term Möbius gadget `Π_5` -/

/-- The 52 integer terms `-μ_{Π_5}(0̂, π)` of the full partition-lattice gadget `Π_5`,
where each block of a partition of `{0, 1, 2, 3, 4}` is encoded as its 5-bit mask
(`1={0}, 2={1}, 4={2}, 8={3}, 16={4}`) in strictly increasing order. -/
def pi5Terms : List (List ℕ × ℤ) :=
  [ -- k = 5 (1 term, coeff -1, sum = -1)
    ([1, 2, 4, 8, 16], -1),
    -- k = 4 (10 terms, shape 2+1+1+1, all coeff +1, sum = +10)
    ([3, 4, 8, 16], 1),
    ([2, 5, 8, 16], 1),
    ([2, 4, 9, 16], 1),
    ([2, 4, 8, 17], 1),
    ([1, 6, 8, 16], 1),
    ([1, 4, 10, 16], 1),
    ([1, 4, 8, 18], 1),
    ([1, 2, 12, 16], 1),
    ([1, 2, 8, 20], 1),
    ([1, 2, 4, 24], 1),
    -- k = 3 (25 terms: 10 of shape 3+1+1 with coeff -2, 15 of shape 2+2+1 with coeff -1, sum = -35)
    ([1, 2, 28], -2),
    ([1, 4, 26], -2),
    ([1, 8, 22], -2),
    ([1, 14, 16], -2),
    ([2, 4, 25], -2),
    ([2, 8, 21], -2),
    ([2, 13, 16], -2),
    ([4, 8, 19], -2),
    ([4, 11, 16], -2),
    ([7, 8, 16], -2),
    ([1, 6, 24], -1),
    ([1, 10, 20], -1),
    ([1, 12, 18], -1),
    ([2, 5, 24], -1),
    ([2, 9, 20], -1),
    ([2, 12, 17], -1),
    ([3, 4, 24], -1),
    ([4, 9, 18], -1),
    ([4, 10, 17], -1),
    ([3, 8, 20], -1),
    ([5, 8, 18], -1),
    ([6, 8, 17], -1),
    ([3, 12, 16], -1),
    ([5, 10, 16], -1),
    ([6, 9, 16], -1),
    -- k = 2 (15 terms: 5 of shape 4+1 with coeff +6, 10 of shape 3+2 with coeff +2, sum = +50)
    ([1, 30], 6),
    ([2, 29], 6),
    ([4, 27], 6),
    ([8, 23], 6),
    ([15, 16], 6),
    ([3, 28], 2),
    ([5, 26], 2),
    ([9, 22], 2),
    ([14, 17], 2),
    ([6, 25], 2),
    ([10, 21], 2),
    ([13, 18], 2),
    ([12, 19], 2),
    ([11, 20], 2),
    ([7, 24], 2),
    -- k = 1 (1 term, prime erasure coeff -24, sum = -24)
    ([31], -24) ]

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
def pi5ValidPartition (sp : List ℕ) : Bool :=
  isStrictlySorted sp &&
  sp.all (fun m => decide (0 < m)) &&
  isPairwiseDisjoint sp &&
  decide (sp.foldl (· ||| ·) 0 = 31)

/-- Sum of coefficients of rank-`k` terms in `pi5Terms`. -/
def pi5RankSum (k : ℕ) : ℤ :=
  (pi5Terms.filter (fun p => decide (p.1.length = k))).foldl (fun acc p => acc + p.2) 0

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

/-- Total weighted coefficient of a proper divisor `sub` across all 52 terms of `Π_5`.
When `sub = []`, this is the empty-divisor (`d = 1`) total coefficient sum. -/
def pi5DivCoeff (sub : List ℕ) : ℤ :=
  (pi5Terms.filter (fun p => isSublist sub p.1 && decide (sub.length < p.1.length))).foldl
    (fun acc p => acc + p.2) 0

/-- Multiplicity of index `j ∈ {0,1,2,3,4}` across the blocks of `sub`. -/
def bitCount (sub : List ℕ) (j : ℕ) : ℕ :=
  (sub.filter (fun m => m.testBit j)).length

/-- Structural invisibility test for `Π_5`: `sub` covers exactly one of the 5 subsets of
size 4 of `{0,1,2,3,4}` (multiplicity `1` on 4 indices and `0` on the omitted index). -/
def isPi5Size4Div (sub : List ℕ) : Bool :=
  (decide (bitCount sub 0 = 1) && (decide (bitCount sub 1 = 1) &&
    (decide (bitCount sub 2 = 1) && (decide (bitCount sub 3 = 1) && decide (bitCount sub 4 = 0))))) ||
  ((decide (bitCount sub 0 = 1) && (decide (bitCount sub 1 = 1) &&
    (decide (bitCount sub 2 = 1) && (decide (bitCount sub 3 = 0) && decide (bitCount sub 4 = 1))))) ||
  ((decide (bitCount sub 0 = 1) && (decide (bitCount sub 1 = 1) &&
    (decide (bitCount sub 2 = 0) && (decide (bitCount sub 3 = 1) && decide (bitCount sub 4 = 1))))) ||
  ((decide (bitCount sub 0 = 1) && (decide (bitCount sub 1 = 0) &&
    (decide (bitCount sub 2 = 1) && (decide (bitCount sub 3 = 1) && decide (bitCount sub 4 = 1))))) ||
   (decide (bitCount sub 0 = 0) && (decide (bitCount sub 1 = 1) &&
    (decide (bitCount sub 2 = 1) && (decide (bitCount sub 3 = 1) && decide (bitCount sub 4 = 1))))))))

/-- All proper non-empty divisors arising from the 52 partitions of `Π_5`. -/
def pi5AllProperDivisors : List (List ℕ) :=
  pi5Terms.flatMap (fun p => properNonemptySublists p.1)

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

/-- Structural certification of `Π_5`: 52 distinct valid partitions of `{0,1,2,3,4}`,
weight `-1` on `k = 5`, strictly positive on `k = 2, 4`, strictly negative on `k = 3`,
and prime erasure `-24` on `k = 1`. -/
theorem pi5_structure :
    pi5Terms.length = 52 ∧
    (pi5Terms.map Prod.fst).Nodup ∧
    (∀ p ∈ pi5Terms, pi5ValidPartition p.1 = true) ∧
    (∀ p ∈ pi5Terms, p.1.length = 5 → p.2 = -1) ∧
    (∀ p ∈ pi5Terms, p.1.length = 4 → 0 < p.2) ∧
    (∀ p ∈ pi5Terms, p.1.length = 3 → p.2 < 0) ∧
    (∀ p ∈ pi5Terms, p.1.length = 2 → 0 < p.2) ∧
    (∀ p ∈ pi5Terms, p.1.length = 1 → p.2 = -24) := by
  decide

/-- Exact rank-by-rank coefficient balance of `Π_5`:
`(-1) + 10 + (-35) + 50 = 24` on ranks `k = 5, 4, 3, 2`, cancelled by `-24` on primes (`k = 1`),
giving exact `d = 1` balance `pi5DivCoeff [] = 0`. -/
theorem pi5_erasure_balance :
    pi5RankSum 5 = -1 ∧
    pi5RankSum 4 = 10 ∧
    pi5RankSum 3 = -35 ∧
    pi5RankSum 2 = 50 ∧
    pi5RankSum 1 = -24 ∧
    pi5RankSum 5 + pi5RankSum 4 + pi5RankSum 3 + pi5RankSum 2 = 24 ∧
    pi5DivCoeff [] = 0 := by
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

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16000 in
private theorem pi5_all_proper_divisors_check :
    ∀ s ∈ pi5AllProperDivisors, isPi5Size4Div s = true ∨ pi5DivCoeff s = 0 := by
  decide

/-- Every proper divisor of `Π_5` whose union is not one of the 5 subsets of size 4
(including `sub = []`) has exact total coefficient `0` in `Π_5`. -/
theorem pi5_visible_divisors_cancel (sub : List ℕ)
    (hvis : isPi5Size4Div sub = false) :
    pi5DivCoeff sub = 0 := by
  cases sub with
  | nil => exact pi5_erasure_balance.2.2.2.2.2.2
  | cons a as =>
    by_cases hhit :
        ∃ p ∈ pi5Terms, isSublist (a :: as) p.1 = true ∧ (a :: as).length < p.1.length
    · rcases hhit with ⟨p, hp, hsub, hlen⟩
      have hmem : a :: as ∈ pi5AllProperDivisors := by
        rw [pi5AllProperDivisors, List.mem_flatMap]
        refine ⟨p, hp, ?_⟩
        rw [properNonemptySublists, List.mem_filter]
        refine ⟨mem_sublists_of_isSublist p.1 (a :: as) hsub, ?_⟩
        simp [List.length_cons] at hlen ⊢
        omega
      rcases pi5_all_proper_divisors_check (a :: as) hmem with htrue | hzero
      · rw [hvis] at htrue
        exact Bool.noConfusion htrue
      · exact hzero
    · have hnil :
          pi5Terms.filter
            (fun p => isSublist (a :: as) p.1 && decide ((a :: as).length < p.1.length)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hsub hlen
        exact hhit ⟨p, hp, hsub, hlen⟩
      unfold pi5DivCoeff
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

/-- On `{x₀ ≤ x₁ ≤ x₂ ≤ x₃ ≤ x₄, ∑ x_i = 1, x₄ < 1 - θ}`, every size-4 divisor of `Π_5`
has weight `1 - x_j ≥ 1 - x₄ > θ`. -/
theorem pi5_size4_div_gt_theta
    {θ x₀ x₁ x₂ x₃ x₄ : ℝ}
    (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (h34 : x₃ ≤ x₄)
    (hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 1)
    (hx4 : x₄ < 1 - θ)
    (sub : List ℕ)
    (hsize4 : isPi5Size4Div sub = true) :
    θ < divWeight x₀ x₁ x₂ x₃ x₄ sub := by
  rw [divWeight_eq_bitCount_sum]
  simp only [isPi5Size4Div, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsize4
  rcases hsize4 with
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
      ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · simp only [h0, h1, h2, h3, h4, Nat.cast_one, Nat.cast_zero]; linarith
  · simp only [h0, h1, h2, h3, h4, Nat.cast_one, Nat.cast_zero]; linarith
  · simp only [h0, h1, h2, h3, h4, Nat.cast_one, Nat.cast_zero]; linarith
  · simp only [h0, h1, h2, h3, h4, Nat.cast_one, Nat.cast_zero]; linarith
  · simp only [h0, h1, h2, h3, h4, Nat.cast_one, Nat.cast_zero]; linarith

/-- For every `θ : ℝ` and every `x₀ ≤ x₁ ≤ x₂ ≤ x₃ ≤ x₄` with `∑ x_i = 1` and `x₄ < 1 - θ`,
EVERY divisor of log-weight `≤ θ` cancels identically in `Π_5` (establishing validity of `Π_5`
everywhere on `{x₄ < 1 - θ}`, including outside `B_5(θ)`). -/
theorem pi5_le_theta_cancel
    {θ x₀ x₁ x₂ x₃ x₄ : ℝ}
    (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) (h34 : x₃ ≤ x₄)
    (hsum : x₀ + x₁ + x₂ + x₃ + x₄ = 1)
    (hx4 : x₄ < 1 - θ)
    (sub : List ℕ)
    (hle : divWeight x₀ x₁ x₂ x₃ x₄ sub ≤ θ) :
    pi5DivCoeff sub = 0 := by
  cases hsize4 : isPi5Size4Div sub
  · exact pi5_visible_divisors_cancel sub hsize4
  · have hgt := pi5_size4_div_gt_theta h01 h12 h23 h34 hsum hx4 sub hsize4
    linarith

/-! ### 2. Final reduction of the certified `theta_*^(5) > 79/125 = 0.632` bound -/

/-- Final total prime-erasure reduction at `theta = 79/125 = 0.632`:
from the four certified M1 lower bounds
`E_R3 ≥ 36664182 / 10^9`, `E_Q4 ≥ 433483572 / 10^9`,
`E_G8 ≥ 447253227 / 10^9`, `E_Pi5 ≥ 87181294 / 10^9`,
their sum satisfies `E_R3 + E_Q4 + E_G8 + E_Pi5 ≥ 1004582275 / 10^9`,
with strict margin `> 458227 / 10^8` above `1`. -/
theorem rank5_push_79_125_gt_one
    {E_R3 E_Q4 E_G8 E_Pi5 : ℝ}
    (hR3  : (36664182 : ℝ) / 1000000000 ≤ E_R3)
    (hQ4  : (433483572 : ℝ) / 1000000000 ≤ E_Q4)
    (hG8  : (447253227 : ℝ) / 1000000000 ≤ E_G8)
    (hPi5 : (87181294 : ℝ) / 1000000000 ≤ E_Pi5) :
    (1004582275 : ℝ) / 1000000000 ≤ E_R3 + E_Q4 + E_G8 + E_Pi5 ∧
    1 + (458227 : ℝ) / 100000000 < E_R3 + E_Q4 + E_G8 + E_Pi5 ∧
    (1 : ℝ) < E_R3 + E_Q4 + E_G8 + E_Pi5 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Certified `Δ_3` maximum load upper bound at `theta = 79/125`
(`999981000 / 10^9 ≤ 1`, in fact strictly `< 1`). -/
theorem delta3_push_load_le_one {load3 : ℝ}
    (hload : load3 ≤ (999981000 : ℝ) / 1000000000) :
    load3 ≤ 1 ∧ load3 < 1 := by
  constructor <;> linarith

/-- Exact rational verification of the five `Δ_5` capacity bounds at `theta = 79/125`
(4 disjoint `G_8` bands plus overlapping `Π_5` boxes, and pure `Π_5` outside `G_8`):
`49793/50000 ≤ 1`, `49743/50000 ≤ 1`, `19343/50000 ≤ 1`, `2487/2500 ≤ 1`, `41/2500 ≤ 1`,
together with the `Π_5`-box disjointness thresholds `2*(79/250) ≤ 79/125` and
`2*(86/250) ≤ 177/250`. -/
theorem delta5_push_bands_le_one :
    ((990 : ℚ) / 1000 + 280 / 100000 + 306 / 100000 = 49793 / 50000 ∧
      (49793 : ℚ) / 50000 ≤ 1) ∧
    ((551 : ℚ) / 1000 + 324 / 1000 + 114 / 1000 + 280 / 100000 + 306 / 100000 = 49743 / 50000 ∧
      (49743 : ℚ) / 50000 ≤ 1) ∧
    ((331 : ℚ) / 1000 + 50 / 1000 + 280 / 100000 + 306 / 100000 = 19343 / 50000 ∧
      (19343 : ℚ) / 50000 ≤ 1) ∧
    ((556 : ℚ) / 1000 + 101 / 1000 + 325 / 1000 + 10 / 1000 + 280 / 100000 = 2487 / 2500 ∧
      (2487 : ℚ) / 2500 ≤ 1) ∧
    ((280 : ℚ) / 100000 + 1054 / 100000 + 306 / 100000 = 41 / 2500 ∧
      (41 : ℚ) / 2500 ≤ 1) ∧
    (2 * ((79 : ℚ) / 250) ≤ 79 / 125 ∧ 2 * ((86 : ℚ) / 250) ≤ 177 / 250) := by
  norm_num

/-- Pascadi corollary: `5/8 = 0.625` lies strictly below the certified rank-5 threshold
`79/125 = 0.632`, with exact gap `7/1000`. -/
theorem pascadi_five_eighths_lt_rank5_push :
    (5 : ℝ) / 8 < (79 : ℝ) / 125 ∧
    (79 : ℝ) / 125 - (5 : ℝ) / 8 = (7 : ℝ) / 1000 := by
  norm_num

#print axioms pi5_structure
#print axioms pi5_erasure_balance
#print axioms pi5_visible_divisors_cancel
#print axioms pi5_size4_div_gt_theta
#print axioms pi5_le_theta_cancel
#print axioms rank5_push_79_125_gt_one
#print axioms delta3_push_load_le_one
#print axioms delta5_push_bands_le_one
#print axioms pascadi_five_eighths_lt_rank5_push

end TwinPrimes.ParityBarriers.Rank5PushCert
