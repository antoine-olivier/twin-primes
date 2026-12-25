import TwinPrimes.TwistedWeights.SexticEisenstein

/-!
# Wave W34: Quartic Liouville Flipper `(S² - 8S)²` for `k = 23`, Diameter `H(23) = 94`: Comparison to the Pure Bombieri–Vinogradov Threshold (`θ = 1/2`), i.i.d. Model

Formalized results (`0 sorry`, `0 warning`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **`W34-R1` (Universal closed form for the quartic boost `B₄(k, c)` and exact optimum `1 + √(3k - 2) / k`)**:
   For `S = ∑_{j=1}^k λ_j` (`λ_j ∈ {-1, +1}` i.i.d. uniform), the nonnegative squared weight `P(S)² = (S² - c * S)² ≥ 0`
   satisfies:
   - `E[(S² - c S)²] = k (3k - 2) + c² k`,
   - `E[(S² - c S)² | λ₁ = -1] = k (3k - 2) + c² k + 2 c (3k - 2)`,
   - `B₄(k, c) = 1 + 2 c (3k - 2) / (k (3k - 2) + c² k) ≤ 1 + √(3k - 2) / k` (exact AM-GM, attained at `c = √(3k - 2)`).

2. **`W34-R2` (Comparison to the Bombieri–Vinogradov threshold `θ = 1/2` for `k = 23`, diameter `H(23) = 94`, i.i.d. model)**:
   - The quadratic flipper `(1 - β S)²` (`B₂(23) = 1 + 1/√23 ≈ 1.20851`) strictly fails under pure BV
     (`(1/2) * 3.278 * (1 + 1/√23) < 2`).
   - The integer quartic flipper **`(S² - 8 S)²`** (`c = 8`, no irrationals) achieves the exact rational boost
     **`B₄(23, 8) = 4085 / 3013 ≈ 1.35579`** and strictly crosses the pure BV threshold:
     **`(1/2) * (3278 / 1000) * (4085 / 3013) > 2`** (`≈ 2.22214 > 2`, `+11.1 %` margin!).
   Scope: numerical comparison in the i.i.d. sign model. No statement of Chowla's conjecture
   is formalized here. Passing to recurrent prime gaps would require positivity of the
   `W34-R3` sum over arbitrarily far sets; this is not proved.

3. **`W34-R3` (Maynard–Tao pigeonhole principle weighted by `(S² - 8 S)² ≥ 0`)**:
   For any `k`-tuple `H : Fin k → ℕ` and any weight `W ≥ 0`, if
   `∑_{n ∈ I} W n * (S n ^ 2 - 8 * S n) ^ 2 * (∑_{i} 1_P(n + H i) - 1) > 0`,
   then there exist `n ∈ I` and two distinct indices `i ≠ j` such that `n + H i` and `n + H j` are both prime.

@domain FlipperWeights
@role quartic-23-flipper-weight
@status proved
@requires SexticEisenstein
@provides hypercubeExpect, hypercubeExpect_const, hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_s, hypercubeExpect_s2, hypercubeExpect_scale_s, hypercubeExpect_s3
@combines-with CubicK23, SexticEisenstein
-/

namespace TwinSp

noncomputable section

/-! ## 1. `W34-R1`: Exact discrete moments on `{-1, +1}^k` and universal quartic boost `B₄(k, c)` -/

/-- Exact expectation on the discrete hypercube `{-1, +1}^k` endowed with the uniform measure
(`S₀ = 0`, `S_{k+1} = S_k ± 1` with probability `1/2` each). -/
def hypercubeExpect : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | k + 1, f => (hypercubeExpect k (fun s => f (s + 1)) + hypercubeExpect k (fun s => f (s - 1))) / 2

lemma hypercubeExpect_const (k : ℕ) (a : ℝ) : hypercubeExpect k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [hypercubeExpect, ih]

lemma hypercubeExpect_add (k : ℕ) (f g : ℝ → ℝ) :
    hypercubeExpect k (fun s => f s + g s) = hypercubeExpect k f + hypercubeExpect k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [hypercubeExpect, ih]
    ring

lemma hypercubeExpect_mul_const (k : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    hypercubeExpect k (fun s => a * f s) = a * hypercubeExpect k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [hypercubeExpect, ih]
    ring

lemma hypercubeExpect_s (k : ℕ) : hypercubeExpect k (fun s => s) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : hypercubeExpect k (fun s => s + 1) = hypercubeExpect k (fun s => s) + 1 := by
      rw [hypercubeExpect_add, hypercubeExpect_const]
    have h2 : hypercubeExpect k (fun s => s - 1) = hypercubeExpect k (fun s => s) + (-1) := by
      have : (fun s : ℝ => s - 1) = (fun s : ℝ => s + (-1)) := by ext s; ring
      rw [this, hypercubeExpect_add, hypercubeExpect_const]
    rw [h1, h2, ih]; ring

lemma hypercubeExpect_s2 (k : ℕ) : hypercubeExpect k (fun s => s ^ 2) = k := by
  induction k with
  | zero => simp [hypercubeExpect]
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : (fun s : ℝ => (s + 1) ^ 2) = (fun s : ℝ => s ^ 2 + (2 * s + 1)) := by ext s; ring
    have h2 : (fun s : ℝ => (s - 1) ^ 2) = (fun s : ℝ => s ^ 2 + ((-2) * s + 1)) := by ext s; ring
    rw [h1, h2, hypercubeExpect_add, hypercubeExpect_add, hypercubeExpect_add, hypercubeExpect_add,
        hypercubeExpect_mul_const, hypercubeExpect_mul_const, hypercubeExpect_const,
        hypercubeExpect_s, ih]
    push_cast; ring

lemma hypercubeExpect_scale_s (k : ℕ) (a : ℝ) : hypercubeExpect k (HMul.hMul a) = 0 := by
  have h : (HMul.hMul a : ℝ → ℝ) = (fun s => a * s) := rfl
  rw [h, hypercubeExpect_mul_const, hypercubeExpect_s, mul_zero]

lemma hypercubeExpect_s3 (k : ℕ) : hypercubeExpect k (fun s => s ^ 3) = 0 := by
  induction k with
  | zero => simp [hypercubeExpect]
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : (fun s : ℝ => (s + 1) ^ 3) = (fun s : ℝ => s ^ 3 + (3 * s ^ 2 + (3 * s + 1))) := by ext s; ring
    have h2 : (fun s : ℝ => (s - 1) ^ 3) = (fun s : ℝ => s ^ 3 + ((-3) * s ^ 2 + (3 * s + (-1)))) := by ext s; ring
    rw [h1, h2]
    simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
               hypercubeExpect_scale_s, hypercubeExpect_s2, ih]
    ring

lemma hypercubeExpect_s4 (k : ℕ) : hypercubeExpect k (fun s => s ^ 4) = k * (3 * k - 2) := by
  induction k with
  | zero => simp [hypercubeExpect]
  | succ k ih =>
    simp only [hypercubeExpect]
    have h1 : (fun s : ℝ => (s + 1) ^ 4) =
        (fun s : ℝ => s ^ 4 + (4 * s ^ 3 + (6 * s ^ 2 + (4 * s + 1)))) := by ext s; ring
    have h2 : (fun s : ℝ => (s - 1) ^ 4) =
        (fun s : ℝ => s ^ 4 + ((-4) * s ^ 3 + (6 * s ^ 2 + ((-4) * s + 1)))) := by ext s; ring
    rw [h1, h2]
    simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
               hypercubeExpect_scale_s, hypercubeExpect_s2, hypercubeExpect_s3, ih]
    push_cast; ring

/-- **Unconditional moment identity on `{-1, +1}^k`**:
`E[(S² - c S)²] = k * (3k - 2) + c² * k`. -/
theorem hypercubeExpect_quartic_uncond (k : ℕ) (c : ℝ) :
    hypercubeExpect k (fun s => (s ^ 2 - c * s) ^ 2) = (k : ℝ) * (3 * k - 2) + c ^ 2 * k := by
  have heq : (fun s : ℝ => (s ^ 2 - c * s) ^ 2) =
      (fun s : ℝ => s ^ 4 + ((-2 * c) * s ^ 3 + c ^ 2 * s ^ 2)) := by ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_s4,
             hypercubeExpect_s3, hypercubeExpect_s2]
  ring

/-- **Conditional moment identity (`λ₁ = -1`, i.e., `S_{k+1} = S_k - 1`)**:
`E[(S² - c S)² | λ₁ = -1] = (k+1) * (3(k+1) - 2) + c² * (k+1) + 2c * (3(k+1) - 2)`. -/
theorem hypercubeExpect_quartic_cond (k : ℕ) (c : ℝ) :
    hypercubeExpect k (fun s => ((s - 1) ^ 2 - c * (s - 1)) ^ 2) =
      ((k + 1 : ℕ) : ℝ) * (3 * (k + 1 : ℕ) - 2) + c ^ 2 * (k + 1 : ℕ) +
      2 * c * (3 * (k + 1 : ℕ) - 2) := by
  have heq : (fun s : ℝ => ((s - 1) ^ 2 - c * (s - 1)) ^ 2) =
      (fun s : ℝ => s ^ 4 + ((-4 - 2 * c) * s ^ 3 +
        ((6 + 6 * c + c ^ 2) * s ^ 2 + ((-4 - 6 * c - 2 * c ^ 2) * s + (1 + 2 * c + c ^ 2))))) := by
    ext s; ring
  rw [heq]
  simp only [hypercubeExpect_add, hypercubeExpect_mul_const, hypercubeExpect_const,
             hypercubeExpect_s4, hypercubeExpect_s3, hypercubeExpect_s2, hypercubeExpect_scale_s]
  push_cast; ring

/-- Exact boost of the squared weight `(S² - c * S)² ≥ 0` on `{-1, +1}^k` without Chowla correlation. -/
def quarticFlipperBoost (k c : ℝ) : ℝ :=
  1 + (2 * c * (3 * k - 2)) / (k * (3 * k - 2) + c ^ 2 * k)

/-- **Exact hypercube → `quarticFlipperBoost` bridge**: for every `n = k + 1 ≥ 1`, the exact ratio
`E[(S² - c S)² | λ₁ = -1] / E[(S² - c S)²]` equals `quarticFlipperBoost (k + 1) c`. -/
theorem hypercubeExpect_quartic_ratio_eq (k : ℕ) (c : ℝ) :
    hypercubeExpect k (fun s => ((s - 1) ^ 2 - c * (s - 1)) ^ 2) /
    hypercubeExpect (k + 1) (fun s => (s ^ 2 - c * s) ^ 2) =
      quarticFlipperBoost ((k + 1 : ℕ) : ℝ) c := by
  rw [hypercubeExpect_quartic_cond, hypercubeExpect_quartic_uncond]
  unfold quarticFlipperBoost
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h3k : (0 : ℝ) < 3 * ((k + 1 : ℕ) : ℝ) - 2 := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have hden : ((k + 1 : ℕ) : ℝ) * (3 * ((k + 1 : ℕ) : ℝ) - 2) + c ^ 2 * ((k + 1 : ℕ) : ℝ) ≠ 0 := by
    positivity
  rw [div_eq_iff hden, add_mul, one_mul, div_mul_cancel₀ _ hden]

/-- **Theorem `W34-R1a` (Exact AM-GM upper bound)**:
for all `k ≥ 2` and all `c ∈ ℝ`, `quarticFlipperBoost k c ≤ 1 + Real.sqrt (3 * k - 2) / k`. -/
theorem quarticFlipperBoost_le_opt {k c : ℝ} (hk : 2 ≤ k) :
    quarticFlipperBoost k c ≤ 1 + Real.sqrt (3 * k - 2) / k := by
  unfold quarticFlipperBoost
  have hk0 : 0 < k := by linarith
  have h3k : 0 < 3 * k - 2 := by linarith
  have hsq_nonneg : 0 ≤ (c - Real.sqrt (3 * k - 2)) ^ 2 := sq_nonneg _
  have hsqrt_sq : Real.sqrt (3 * k - 2) ^ 2 = 3 * k - 2 := Real.sq_sqrt (le_of_lt h3k)
  have hamgm : 2 * c * Real.sqrt (3 * k - 2) ≤ (3 * k - 2) + c ^ 2 := by nlinarith
  have hden_pos : 0 < k * (3 * k - 2) + c ^ 2 * k := by positivity
  rw [add_le_add_iff_left, div_le_div_iff₀ hden_pos hk0]
  have hmul : 2 * c * (3 * k - 2) * k ≤ Real.sqrt (3 * k - 2) * (k * (3 * k - 2) + c ^ 2 * k) := by
    have h1 : 2 * c * (3 * k - 2) * k = (2 * c * Real.sqrt (3 * k - 2)) * (Real.sqrt (3 * k - 2) * k) := by
      have hsq_r : (2 * c * Real.sqrt (3 * k - 2)) * (Real.sqrt (3 * k - 2) * k) =
          2 * c * Real.sqrt (3 * k - 2) ^ 2 * k := by ring
      rw [hsq_r, hsqrt_sq]
    have h2 : Real.sqrt (3 * k - 2) * (k * (3 * k - 2) + c ^ 2 * k) =
        ((3 * k - 2) + c ^ 2) * (Real.sqrt (3 * k - 2) * k) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hamgm (by positivity)
  linarith

/-- **Theorem `W34-R1b` (Exact attainment of the optimum)**:
at `c = Real.sqrt (3 * k - 2)`, `quarticFlipperBoost k (Real.sqrt (3 * k - 2)) = 1 + Real.sqrt (3 * k - 2) / k`. -/
theorem quarticFlipperBoost_eq_opt {k : ℝ} (hk : 2 ≤ k) :
    quarticFlipperBoost k (Real.sqrt (3 * k - 2)) = 1 + Real.sqrt (3 * k - 2) / k := by
  unfold quarticFlipperBoost
  have hk0 : k ≠ 0 := by linarith
  have h3k : 0 < 3 * k - 2 := by linarith
  have h3k_ne : 3 * k - 2 ≠ 0 := ne_of_gt h3k
  rw [Real.sq_sqrt (le_of_lt h3k)]
  field_simp [hk0, h3k_ne]
  ring

/-! ## 2. `W34-R2`: Comparison to the Bombieri–Vinogradov threshold (`θ = 1/2`) at `k = 23` (diameter `H(23) = 94`, i.i.d. model) -/

/-- For `k = 23` and `c = 8` (pure integer polynomial `S² - 8 S`), `quarticFlipperBoost 23 8 = 4085 / 3013`. -/
theorem quarticFlipperBoost_23_8_eq :
    quarticFlipperBoost 23 8 = 4085 / 3013 := by
  unfold quarticFlipperBoost
  norm_num

/-- **Theorem `W34-R2a` (Failure of the quadratic flipper under pure BV)**:
at `k = 23`, `θ = 1/2`, `M₂₃ = 3.278`, the maximal quadratic boost `1 + 1/√23` strictly fails (`< 2`). -/
theorem quadratic_flipper_23_fails_BV :
    (1 / 2 : ℝ) * (3278 / 1000) * (1 + 1 / Real.sqrt 23) < 2 := by
  have hsq : (479 / 100 : ℝ) < Real.sqrt 23 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv : 1 / Real.sqrt 23 < 100 / 479 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  linarith

/-- **Theorem `W34-R2b` (Strict crossing of the pure BV threshold `θ = 1/2` by `(S² - 8 S)²`)**:
at `k = 23`, `θ = 1/2`, `M₂₃ = 3.278`, the integer squared weight `(S² - 8 S)²` gives `2.22214 > 2` (`+11.1 %` margin). -/
theorem quartic_flipper_23_8_beats_BV :
    2 < (1 / 2 : ℝ) * (3278 / 1000) * quarticFlipperBoost 23 8 := by
  rw [quarticFlipperBoost_23_8_eq]
  norm_num

/-! ## 3. `W34-R3`: Maynard–Tao criterion weighted by `(S² - 8 S)² ≥ 0` -/

/-- **Theorem `W34-R3` (Exact pigeonhole principle for any squared weight `(S n ^ 2 - c * S n) ^ 2 ≥ 0`)**:
if the weighted sum `∑_{n ∈ I} W n * (S n ^ 2 - c * S n) ^ 2 * (∑_{i : Fin k} 1_P(n + H i) - 1) > 0`
with `W n ≥ 0`, then there exist `n ∈ I` and two distinct indices `i ≠ j` such that `n + H i` and `n + H j`
are both prime. -/
theorem exists_two_primes_of_quartic_flipper_pos {k : ℕ} (H : Fin k → ℕ)
    (I : Finset ℕ) (W S : ℕ → ℝ) (c : ℝ)
    (hW : ∀ n ∈ I, 0 ≤ W n)
    (hpos : 0 < ∑ n ∈ I, W n * (S n ^ 2 - c * S n) ^ 2 *
      ((∑ i : Fin k, if (n + H i).Prime then (1 : ℝ) else 0) - 1)) :
    ∃ n ∈ I, ∃ i j : Fin k, i ≠ j ∧ (n + H i).Prime ∧ (n + H j).Prime := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ n ∈ I, W n * (S n ^ 2 - c * S n) ^ 2 *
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
    have hwn : 0 ≤ W n * (S n ^ 2 - c * S n) ^ 2 := mul_nonneg (hW n hn) (sq_nonneg _)
    nlinarith
  linarith

end

#print axioms hypercubeExpect_quartic_uncond
#print axioms hypercubeExpect_quartic_cond
#print axioms hypercubeExpect_quartic_ratio_eq
#print axioms quarticFlipperBoost_le_opt
#print axioms quarticFlipperBoost_eq_opt
#print axioms quarticFlipperBoost_23_8_eq
#print axioms quadratic_flipper_23_fails_BV
#print axioms quartic_flipper_23_8_beats_BV
#print axioms exists_two_primes_of_quartic_flipper_pos

end TwinSp
