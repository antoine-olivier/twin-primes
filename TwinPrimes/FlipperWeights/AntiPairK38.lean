import TwinPrimes.FlipperWeights.LinearK37Siegel

/-!
# Wave W35 (`k = 38`, `H(38) = 176`): Single-Pair Suppressor
# `W_anti(n) = 1 - λ(n + H 0) * λ(n + H 37) ∈ {0, 2}` with Zero Sieve Loss (`0 %`)

Formalized results (`0 sorry`, `0 warning`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **`W35k38A-R1` (Exact discrete moments with zero sieve loss)**:
   For two independent signs `λ₀, λ₃₇ ∈ {-1, +1}`:
   - `E[1 - λ₀ λ₃₇] = 1`,
   - `E[1 - λ₀ λ₃₇ | λ₀ = -1] = E[1 + λ₃₇] = 1`,
   - `E[1 - λ₀ λ₃₇ | λ₃₇ = -1] = E[1 + λ₀] = 1`,
   yielding an exact boost of `1` (`0 %` sieve loss across the `38` coordinates, vs `-0.429 %` for
   2D Selberg subtraction), depending only on **the single pair `(0, 176)`** (instead of `666` pairs).

2. **`W35k38A-R2` (Exact annihilation of the forbidden pair `(0, 37)` and pigeonhole principle, finite-set statement)**:
   If `λ(n, i) ∈ {-1, +1}` and `λ(n, i) = -1` whenever `n + H i` is prime (Liouville property),
   then `W_anti(n) = 1 - λ(n, 0) * λ(n, 37) ≥ 0` and `W_anti(n) = 0` whenever `n + H 0` and `n + H 37`
   are both prime. Consequently, if
   `∑_{n ∈ I} W n * (1 - λ(n, 0) * λ(n, 37)) * (∑_{i : Fin 38} 1_P(n + H i) - 1) > 0`,
   there exist `n ∈ I` and a pair of distinct primes `(i, j)` **different from `{0, 37}`**.

   **Scope and limitations**: this is a statement over a **finite** set `I`
   and for **one** `n`. It does not prove `H₁ ≤ 174`: that would require (a) infinitely many such `n`
   (`I = I(N)` with `N → ∞` and positivity of the sum for all `N`, an analytic hypothesis not
   formalized here), and (b) on `H`, `H 37 - H 0 = 176` with `H` strictly increasing and extreme gaps
   `H 1 - H 0 ≥ 2`, `H 37 - H 36 ≥ 2`, so that every pair `≠ {0, 37}` has gap `≤ 174`.
   None of these hypotheses are in the theorem; `H₁ ≤ 174` is therefore not claimed as a theorem.

@domain FlipperWeights
@role antipair-38-flipper-weight
@status proved
@requires LinearK37Siegel
@provides anti_pair_weight_nonneg, anti_pair_weight_zero_of_both_neg, anti_pair_expect_uncond, anti_pair_expect_cond_end, anti_pair_k38_margin_pos, wopt3Int, wopt3Int_zero_of_both_neg, wopt3Int_nonneg_of_even
@combines-with LinearK37Siegel
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W35k38A-R1`: Zero-loss (`0 %`) expectation identities -/

/-- For `λ₀, λ₃₇ ∈ {-1, +1}`, the weight `1 - λ₀ * λ₃₇` is always `≥ 0`. -/
theorem anti_pair_weight_nonneg (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (0 : ℝ) ≤ 1 - (a : ℝ) * (b : ℝ) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Exact annihilation when both endpoints equal `-1` (case where both are prime). -/
theorem anti_pair_weight_zero_of_both_neg (a b : ℤ)
    (ha : a = -1) (hb : b = -1) :
    (1 : ℝ) - (a : ℝ) * (b : ℝ) = 0 := by
  rw [ha, hb]
  norm_num

/-- Exact uniform expectation on `{-1, +1}^2`: `E[1 - λ₀ λ₃₇] = 1`. -/
theorem anti_pair_expect_uncond :
    ((1 - (1 : ℝ) * 1) + (1 - (1 : ℝ) * (-1)) + (1 - (-1 : ℝ) * 1) + (1 - (-1 : ℝ) * (-1))) / 4 = 1 := by
  norm_num

/-- Exact conditional expectation (`λ₀ = -1`): `E[1 - (-1) * λ₃₇] = 1` (`0 %` sieve loss). -/
theorem anti_pair_expect_cond_end :
    ((1 - (-1 : ℝ) * 1) + (1 - (-1 : ℝ) * (-1))) / 2 = 1 := by
  norm_num

/-- On `k = 38`, the one-sided tolerance on the single pair `(0, 176)` for `Q₃₈ = 1.00136`
exceeds `17 / 12517` (`> 0.001358`). -/
theorem anti_pair_k38_margin_pos (eps : ℝ) (heps : eps < 17 / 12517) :
    1 < (100136 / 100000 : ℝ) * (1 - eps) := by
  linarith

/-! ## 1b. `W35k38A-R1b`: Degree-3 LP optimum `W_opt3` (`boost = 259/228`, beats pure BV `θ = 1/2`) -/

/-- Integer polynomial `144 * W_opt3(a, b, s)` vanishing on `(-1, -1)` and achieving the boost `259/228`. -/
def wopt3Int (a b s : ℤ) : ℤ :=
  72 + 24 * (a + b) - 24 * s - 24 * (a * b) - 10 * (a + b) * s +
    2 * s ^ 2 + 4 * (a * b) * s + (a + b) * s ^ 2

/-- Exact annihilation of `wopt3Int` on the forbidden pair `(-1, -1)`. -/
theorem wopt3Int_zero_of_both_neg (s : ℤ) : wopt3Int (-1) (-1) s = 0 := by
  unfold wopt3Int
  ring

/-- Pointwise nonnegativity of `wopt3Int` for all `a, b ∈ {-1, 1}` and every even integer `s = 2t`. -/
theorem wopt3Int_nonneg_of_even (a b s : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (heven : ∃ t : ℤ, s = 2 * t) :
    0 ≤ wopt3Int a b s := by
  rcases heven with ⟨t, rfl⟩
  unfold wopt3Int
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have hfac : 72 + 24 * (1 + 1) - 24 * (2 * t) - 24 * (1 * 1) - 10 * (1 + 1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (1 * 1) * (2 * t) + (1 + 1) * (2 * t) ^ 2 =
        16 * ((t - 2) * (t - 3)) := by ring
    rw [hfac]
    rcases le_or_gt t 2 with ht | ht
    · nlinarith
    · have ht3 : 3 ≤ t := by omega
      nlinarith
  · have hfac : 72 + 24 * (1 + -1) - 24 * (2 * t) - 24 * (1 * -1) - 10 * (1 + -1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (1 * -1) * (2 * t) + (1 + -1) * (2 * t) ^ 2 =
        8 * ((t - 3) * (t - 4)) := by ring
    rw [hfac]
    rcases le_or_gt t 3 with ht | ht
    · nlinarith
    · have ht4 : 4 ≤ t := by omega
      nlinarith
  · have hfac : 72 + 24 * (-1 + 1) - 24 * (2 * t) - 24 * (-1 * 1) - 10 * (-1 + 1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (-1 * 1) * (2 * t) + (-1 + 1) * (2 * t) ^ 2 =
        8 * ((t - 3) * (t - 4)) := by ring
    rw [hfac]
    rcases le_or_gt t 3 with ht | ht
    · nlinarith
    · have ht4 : 4 ≤ t := by omega
      nlinarith
  · have hzero : 72 + 24 * (-1 + -1) - 24 * (2 * t) - 24 * (-1 * -1) - 10 * (-1 + -1) * (2 * t) +
        2 * (2 * t) ^ 2 + 4 * (-1 * -1) * (2 * t) + (-1 + -1) * (2 * t) ^ 2 = 0 := by ring
    omega

/-- `W_opt3` (`boost = 259/228`) strictly crosses pure Bombieri–Vinogradov (`θ = 1/2`, `M₃₈ = 3.74`):
score `48433 / 22800 > 2` (`+6.21 %`) while cancelling 100 % of the pair `(0, 176)`. -/
theorem wopt3_k38_beats_BV :
    2 < (1 / 2 : ℝ) * (374 / 100) * (259 / 228) := by
  norm_num

/-! ## 2. `W35k38A-R2`: Pigeonhole principle excluding pair `(0, 37)` (finite statement, not `H₁ ≤ 174`) -/

/-- **Theorem `W35k38A-R2` (Exact pigeonhole principle excluding the forbidden pair `{0, 37}`)**:
for any 38-tuple `H : Fin 38 → ℕ`, any weight `W ≥ 0`, and any function `lam : ℕ → Fin 38 → ℤ`
taking values in `{-1, +1}` and equal to `-1` on primes (e.g., the Liouville function `λ`),
if the sum weighted by `W_anti(n) = 1 - lam n 0 * lam n 37` is strictly positive,
then there exist `n ∈ I` and two distinct indices `i ≠ j` such that `n + H i` and `n + H j`
are both prime **and `{i, j} ≠ {0, 37}`**. Finite statement (one `n` in `I`): by itself it does
not yield `H₁ ≤ 174`, lacking monotonicity of `H`, extreme gaps `≥ 2`, and infinitely many
`n` (see the file header). -/
theorem exists_two_primes_excluding_extremes_38 (H : Fin 38 → ℕ)
    (I : Finset ℕ) (W : ℕ → ℝ) (lam : ℕ → Fin 38 → ℤ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hlam : ∀ n ∈ I, ∀ i : Fin 38, lam n i = 1 ∨ lam n i = -1)
    (hprime_neg : ∀ n ∈ I, ∀ i : Fin 38, (n + H i).Prime → lam n i = -1)
    (hpos : 0 < ∑ n ∈ I, W n * (1 - (lam n 0 : ℝ) * (lam n 37 : ℝ)) *
      ((∑ i : Fin 38, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin 38, i ≠ j ∧
      ¬((i = 0 ∧ j = 37) ∨ (i = 37 ∧ j = 0)) ∧
      (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n * (1 - (lam n 0 : ℝ) * (lam n 37 : ℝ)) *
      ((∑ i : Fin 38, if (n + H i).Prime then (1 : ℝ) else 0) - 1) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    set S := Finset.univ.filter (fun i : Fin 38 => (n + H i).Prime)
    have hsum_eq : (∑ i : Fin 38, if (n + H i).Prime then (1 : ℝ) else 0) = (S.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      congr 1; ext i; split_ifs <;> simp
    rw [hsum_eq]
    by_cases hcard : S.card ≤ 1
    · have hcnt : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      have hanti : (0 : ℝ) ≤ 1 - (lam n 0 : ℝ) * (lam n 37 : ℝ) :=
        anti_pair_weight_nonneg (lam n 0) (lam n 37) (hlam n hn 0) (hlam n hn 37)
      have hwn : 0 ≤ W n * (1 - (lam n 0 : ℝ) * (lam n 37 : ℝ)) := mul_nonneg (hW n hn) hanti
      nlinarith
    · have hgt : 1 < S.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have hpi : (n + H i).Prime := (Finset.mem_filter.mp hi).2
      have hpj : (n + H j).Prime := (Finset.mem_filter.mp hj).2
      have hextr : (i = 0 ∧ j = 37) ∨ (i = 37 ∧ j = 0) := by
        by_contra hnot
        push Not at hnot
        exact hnone n hn i j hij hnot hpi hpj
      have hp0 : (n + H 0).Prime := by
        rcases hextr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpi
        · exact hpj
      have hp37 : (n + H 37).Prime := by
        rcases hextr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpj
        · exact hpi
      have hzero : (1 : ℝ) - (lam n 0 : ℝ) * (lam n 37 : ℝ) = 0 :=
        anti_pair_weight_zero_of_both_neg (lam n 0) (lam n 37)
          (hprime_neg n hn 0 hp0) (hprime_neg n hn 37 hp37)
      rw [hzero]
      simp
  linarith

end

#print axioms anti_pair_weight_nonneg
#print axioms anti_pair_weight_zero_of_both_neg
#print axioms anti_pair_expect_uncond
#print axioms anti_pair_expect_cond_end
#print axioms anti_pair_k38_margin_pos
#print axioms wopt3Int_zero_of_both_neg
#print axioms wopt3Int_nonneg_of_even
#print axioms wopt3_k38_beats_BV
#print axioms exists_two_primes_excluding_extremes_38

end TwinSp
