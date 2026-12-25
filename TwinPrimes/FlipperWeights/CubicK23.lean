import TwinPrimes.FlipperWeights.QuarticK23

/-!
# Wave W35: Pure Order-3 Cubic Liouville Flipper `(23 - S)(2S - 7)²` and `(23 - S)(S - 4)²`
# for `k = 23`, Diameter `H(23) = 94`: Comparison to Pure Bombieri–Vinogradov (`θ = 1/2`), i.i.d. Model

Formalized results (`0 sorry`, `0 warning`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **`W35-R1` (Exact discrete cubic moments on `{-1, +1}^k` — order 3 only, zero order-4 moments)**:
   For `S = ∑_{j=1}^k λ_j` (`λ_j ∈ {-1, +1}` i.i.d. uniform), the nonnegative non-square cubic weight
   `W_r(S) = (k - S) * (S - r)² ≥ 0` (always `≥ 0` since `S ≤ k`) satisfies:
   - `E[(k - S)(S - r)²] = k * (k + r² + 2r)`,
   - `E[(k - S)(S - r)² | λ₁ = -1] = k² + k r² + 4 k r + 3k - 2 + r²`,
   - `B₃(k, r) = (k² + k r² + 4 k r + 3k - 2 + r²) / (k * (k + r² + 2r))`.

2. **`W35-R2` (Comparison to the Bombieri–Vinogradov threshold `θ = 1/2` at `k = 23`, diameter `H(23) = 94`, at order 3, i.i.d. model)**:
   Whereas `W34` used a degree-4 square `(S² - 8S)²` (order-4 moments), the pure cubic weights
   - **`(23 - S)(2S - 7)²`** (`r = 7/2`): `B₃(23, 7/2) = 4848 / 3887 ≈ 1.24723`, BV score `≈ 2.04422 > 2` (`+2.21 %`),
   - **`(23 - S)(S - 4)²`** (`r = 4`, 100 % monic integers): `B₃(23, 4) = 1348 / 1081 ≈ 1.24699`, BV score `≈ 2.04382 > 2` (`+2.19 %`),
   strictly cross pure Bombieri–Vinogradov in the i.i.d. sign model, using moments of **order at most 3**.
   Scope: no statement of Chowla's conjecture is formalized here, nor its link to these moments.
   Passing to recurrent prime gaps would require positivity of the `W35-R3` sum
   over arbitrarily far sets, for an injective admissible `23`-tuple; this is not proved.

3. **`W35-R3` (Pointwise nonnegativity on `{-1, +1}^k` and order-3 cubic Maynard–Tao pigeonhole principle)**:
   For any `k`-tuple `H : Fin k → ℕ`, any function `S n ≤ k`, and any weight `W n ≥ 0`, if
   `∑_{n ∈ I} W n * ((k : ℝ) - S n) * (S n - r)² * (∑_i 1_P(n + H i) - 1) > 0`,
   then there exist `n ∈ I` and two distinct indices `i ≠ j` such that `n + H i` and `n + H j` are both prime.

@domain FlipperWeights
@role cubic-23-flipper-weight
@status proved
@requires QuarticK23
@provides hypercubeExpect_cubic_uncond, hypercubeExpect_cubic_cond, cubicFlipperBoost, hypercubeExpect_cubic_ratio_eq, cubicFlipperBoost_23_7halves_eq, cubic_flipper_23_7halves_beats_BV, cubicFlipperBoost_23_4_eq, cubic_flipper_23_4_beats_BV
@combines-with QuadraticK37, QuarticK23
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W35-R1`: Exact discrete cubic moments on `{-1, +1}^k` (order ≤ 3) -/

/-- **Unconditional cubic moment identity on `{-1, +1}^k`**:
`E[(k - S)(S - r)²] = k * (k + r² + 2r)`. Uses only moments of order `≤ 3`. -/
theorem hypercubeExpect_cubic_uncond (k : ℕ) (r : ℝ) :
    hypercubeExpect k (fun s => ((k : ℝ) - s) * (s - r) ^ 2) =
      (k : ℝ) * ((k : ℝ) + r ^ 2 + 2 * r) := by
  have heq : (fun s : ℝ => ((k : ℝ) - s) * (s - r) ^ 2) =
      (fun s : ℝ => (-1 : ℝ) * s ^ 3 + (((k : ℝ) + 2 * r) * s ^ 2 +
        ((-2 * (k : ℝ) * r - r ^ 2) * s + (k : ℝ) * r ^ 2))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  ring

/-- **Conditional cubic moment identity (`λ₁ = -1`, i.e., `S_{k+1} = S_k - 1`)**:
`E[(n - S)(S - r)² | λ₁ = -1] = n² + n r² + 4 n r + 3n - 2 + r²` for `n = k + 1`. -/
theorem hypercubeExpect_cubic_cond (k : ℕ) (r : ℝ) :
    hypercubeExpect k (fun s => (((k + 1 : ℕ) : ℝ) - (s - 1)) * ((s - 1) - r) ^ 2) =
      ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) * r ^ 2 +
      4 * ((k + 1 : ℕ) : ℝ) * r + 3 * ((k + 1 : ℕ) : ℝ) - 2 + r ^ 2 := by
  set n : ℝ := ((k + 1 : ℕ) : ℝ)
  have heq : (fun s : ℝ => (n - (s - 1)) * ((s - 1) - r) ^ 2) =
      (fun s : ℝ => (-1 : ℝ) * s ^ 3 + ((n + 3 + 2 * r) * s ^ 2 +
        ((-2 * n - 3 - 2 * n * r - 4 * r - r ^ 2) * s +
         (n + 1 + 2 * n * r + 2 * r + n * r ^ 2 + r ^ 2)))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  have hn : n = (k : ℝ) + 1 := by simp [n]
  rw [hn]
  ring

/-- Exact boost of the non-square cubic weight `(k - S) * (S - r)² ≥ 0` on `{-1, +1}^k`. -/
def cubicFlipperBoost (k r : ℝ) : ℝ :=
  (k ^ 2 + k * r ^ 2 + 4 * k * r + 3 * k - 2 + r ^ 2) / (k * (k + r ^ 2 + 2 * r))

/-- **Exact hypercube → `cubicFlipperBoost` bridge**: for every `n = k + 1 ≥ 1` and `r ≥ 0`,
the exact ratio `E[(n - S)(S - r)² | λ₁ = -1] / E[(n - S)(S - r)²]` equals `cubicFlipperBoost (k + 1) r`. -/
theorem hypercubeExpect_cubic_ratio_eq (k : ℕ) (r : ℝ) :
    hypercubeExpect k (fun s => (((k + 1 : ℕ) : ℝ) - (s - 1)) * ((s - 1) - r) ^ 2) /
    hypercubeExpect (k + 1) (fun s => (((k + 1 : ℕ) : ℝ) - s) * (s - r) ^ 2) =
      cubicFlipperBoost ((k + 1 : ℕ) : ℝ) r := by
  rw [hypercubeExpect_cubic_cond, hypercubeExpect_cubic_uncond]
  rfl

/-! ## 2. `W35-R2`: Comparison to the Bombieri–Vinogradov threshold (`θ = 1/2`) at `k = 23` at pure order 3, i.i.d. model -/

/-- For `k = 23` and `r = 7/2` (integer cubic polynomial `(23 - S)(2S - 7)²`), `B₃(23, 7/2) = 4848 / 3887`. -/
theorem cubicFlipperBoost_23_7halves_eq :
    cubicFlipperBoost 23 (7 / 2) = 4848 / 3887 := by
  unfold cubicFlipperBoost
  norm_num

/-- **Theorem `W35-R2a` (Strict crossing of pure BV threshold `θ = 1/2` at order 3 by `(23 - S)(2S - 7)²`)**:
at `k = 23`, `θ = 1/2`, `M₂₃ = 3.278`, `cubicFlipperBoost 23 (7/2) = 4848 / 3887` gives `2.04422 > 2` (`+2.21 %`). -/
theorem cubic_flipper_23_7halves_beats_BV :
    2 < (1 / 2 : ℝ) * (3278 / 1000) * cubicFlipperBoost 23 (7 / 2) := by
  rw [cubicFlipperBoost_23_7halves_eq]
  norm_num

/-- For `k = 23` and `r = 4` (monic integer cubic polynomial `(23 - S)(S - 4)²`), `B₃(23, 4) = 1348 / 1081`. -/
theorem cubicFlipperBoost_23_4_eq :
    cubicFlipperBoost 23 4 = 1348 / 1081 := by
  unfold cubicFlipperBoost
  norm_num

/-- **Theorem `W35-R2b` (Strict crossing of pure BV threshold `θ = 1/2` at order 3 by `(23 - S)(S - 4)²`)**:
at `k = 23`, `θ = 1/2`, `M₂₃ = 3.278`, `cubicFlipperBoost 23 4 = 1348 / 1081` gives `2.04382 > 2` (`+2.19 %`). -/
theorem cubic_flipper_23_4_beats_BV :
    2 < (1 / 2 : ℝ) * (3278 / 1000) * cubicFlipperBoost 23 4 := by
  rw [cubicFlipperBoost_23_4_eq]
  norm_num

/-! ## 3. `W35-R3`: Pointwise nonnegativity on `{-1, +1}^k` and cubic pigeonhole principle -/

/-- **Pointwise nonnegativity of the cubic weight**: for every family `lam : Fin k → ℝ` bounded above by `1`
(in particular `lam i = λ(n + h_i) ∈ {-1, +1}`), we have `((k : ℝ) - ∑ i, lam i) * (∑ i, lam i - r)² ≥ 0`. -/
theorem cubic_weight_nonneg_of_sum_le {k : ℕ} (lam : Fin k → ℝ)
    (hlam : ∀ i : Fin k, lam i ≤ 1) (r : ℝ) :
    0 ≤ ((k : ℝ) - ∑ i : Fin k, lam i) * ((∑ i : Fin k, lam i) - r) ^ 2 := by
  have hsum : ∑ i : Fin k, lam i ≤ (k : ℝ) := by
    calc ∑ i : Fin k, lam i
        ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hlam i)
      _ = (k : ℝ) := by simp
  exact mul_nonneg (sub_nonneg.mpr hsum) (sq_nonneg _)

/-- **Theorem `W35-R3` (Exact pigeonhole principle for the order-3 cubic weight `(k - S n) * (S n - r)² ≥ 0`)**:
if the weighted sum `∑_{n ∈ I} W n * ((k : ℝ) - S n) * (S n - r)² * (∑_{i : Fin k} 1_P(n + H i) - 1) > 0`
with `W n ≥ 0` and `S n ≤ k`, then there exist `n ∈ I` and two distinct indices `i ≠ j` such that
`n + H i` and `n + H j` are both prime. -/
theorem exists_two_primes_of_cubic_flipper_pos {k : ℕ} (H : Fin k → ℕ)
    (I : Finset ℕ) (W S : ℕ → ℝ) (r : ℝ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hS : ∀ n ∈ I, S n ≤ (k : ℝ))
    (hpos : 0 < ∑ n ∈ I, W n * (((k : ℝ) - S n) * (S n - r) ^ 2) *
      ((∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin k, i ≠ j ∧ (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n * (((k : ℝ) - S n) * (S n - r) ^ 2) *
      ((∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) - 1) ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    have hcnt : (∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) ≤ 1 := by
      have hcard : (Finset.univ.filter (fun i : Fin k => (n + H i).Prime)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        by_contra hne
        exact hnone n hn i j hne (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hsum_eq : (∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun i : Fin k => (n + H i).Prime)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        congr 1; ext i; split_ifs <;> simp
      rw [hsum_eq]
      exact_mod_cast hcard
    have hcub : 0 ≤ ((k : ℝ) - S n) * (S n - r) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hS n hn)) (sq_nonneg _)
    have hwn : 0 ≤ W n * (((k : ℝ) - S n) * (S n - r) ^ 2) := mul_nonneg (hW n hn) hcub
    nlinarith
  linarith

end

#print axioms hypercubeExpect_cubic_uncond
#print axioms hypercubeExpect_cubic_cond
#print axioms hypercubeExpect_cubic_ratio_eq
#print axioms cubicFlipperBoost_23_7halves_eq
#print axioms cubic_flipper_23_7halves_beats_BV
#print axioms cubicFlipperBoost_23_4_eq
#print axioms cubic_flipper_23_4_beats_BV
#print axioms cubic_weight_nonneg_of_sum_le
#print axioms exists_two_primes_of_cubic_flipper_pos

end TwinSp
