import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import TwinPrimes.BoundedGapSieve.K11ClippingMargin

/-!
# Exact rational certificates for the 45.95x / 46.83x K11 fixed-kernel margins and K_hat theta ceilings

Certifies over `ℚ` (zero floating-point arithmetic, zero `sorry`, zero `native_decide`):

1. **Global rank-constant Taylor check `M_glob = 647647 / 200000 = 3.238235`** (`rank_taylor_M_glob`):
   for every `n ∈ Finset.Icc 12 22`, the 19-term (degree-18) Taylor partial sum
   `∑ k ∈ Finset.range 19, (M_glob * (n - 1) / n)^k / k!` strictly exceeds `n`,
   together with the negative control `rank_taylor_M_glob_neg_22` showing `M = 647646 / 200000`
   remains strictly below `22` at `n = 22` for every truncation degree (via the exact geometric tail bound).
2. **Fixed-kernel `K'` margin with `M_glob` (`clipMargin45x_cert`, `quad` and `secant`)**:
   room `2079416767130 - 160178409063 - 71032355510 = 1848206002557` (`10^-15` units),
   exact Cauchy ceiling `(442437580243 + 796868545153) * (502645655802 + 982736463450) ≤ 1356776753539^2`
   (and secant `1356776330805`), margin `491429249018 / 10^15` (`> 45.95 × baselineMargin`,
   `+10859883765 / 10^15` over `clipMargin2`).
3. **Fixed-kernel `K'` margin with `M_perj` (`clipMargin46x_cert`, `quad` and `secant`)**:
   room `2079416767130 - 160175803150 - 70058422717 = 1849182541263` (`10^-15` units),
   exact Cauchy ceiling `(427103504669 + 796868545153) * (502645655802 + 982736463450) ≤ 1348356850864^2`
   (and secant `1348356425490`), margin `500825690399 / 10^15` (`> 46.82 × baselineMargin` and `> 5 / 10^4`).
4. **Second-kernel `K_hat_theta` thresholds (`k = 8, N = 14`, `bands = 30198`, `octets = 15063114`)**:
   - `theta5978493_cert` (`M_glob`, `θ = 0.5978493`, net `+99458846 / 10^15 > 0`) and negative control
     `theta5978492_neg_cert` (`θ = 0.5978492`, net `-21211063 / 10^15 < 0`).
   - `theta5978417_cert` (`M_perj`, `θ = 0.5978417`, net `+45120573 / 10^15 > 0`) and negative control
     `theta5978416_neg_cert` (`θ = 0.5978416`, net `-75908931 / 10^15 < 0`).

Scope: exact rational arithmetic certificates reproducing the outputs of `k11_margin_push.py`
recorded in `runs/2026-12-25-k11-margin-push.tsv`.

@domain BoundedGapSieve
@role margin-push-46x-and-theta-ceilings
@status proved
@requires K11ClippingMargin
@provides M_glob, clipMargin45x_quad, clipMargin45x_secant, clipMargin46x_quad, clipMargin46x_secant, theta5978493Margin, theta5978417Margin, rank_taylor_M_glob, rank_taylor_M_glob_neg_22, clipMargin45x_cert, clipMargin46x_cert, theta5978493_cert, theta5978492_neg_cert, theta5978417_cert, theta5978416_neg_cert
@combines-with K11ClippingMargin, K11Margin46xCert, K11ProjectionCauchy
-/

namespace TwinPrimes.BoundedGapSieve.K11Margin46x

open TwinPrimes.BoundedGapSieve.K11ClippingMargin

/-- Global rank constant `M_glob = 647647 / 200000 = 3.238235`. -/
def M_glob : ℚ := 647647 / 200000

/-- Fixed-kernel `K'` margin with `M_glob` and quadratic `h` (`491429249018 / 10^15`). -/
def clipMargin45x_quad : ℚ := 491429249018 / 10 ^ 15

/-- Fixed-kernel `K'` margin with `M_glob` and secant `h` (`491429671752 / 10^15`). -/
def clipMargin45x_secant : ℚ := 491429671752 / 10 ^ 15

/-- Fixed-kernel `K'` margin with `M_perj` and quadratic `h` (`500825690399 / 10^15`). -/
def clipMargin46x_quad : ℚ := 500825690399 / 10 ^ 15

/-- Fixed-kernel `K'` margin with `M_perj` and secant `h` (`500826115773 / 10^15`). -/
def clipMargin46x_secant : ℚ := 500826115773 / 10 ^ 15

/-- Second-kernel `K_hat_theta` net margin at `θ = 0.5978493` under `M_glob`: `99458846 / 10^15`. -/
def theta5978493Margin : ℚ := 99458846 / 10 ^ 15

/-- Second-kernel `K_hat_theta` net margin at `θ = 0.5978417` under `M_perj`: `45120573 / 10^15`. -/
def theta5978417Margin : ℚ := 45120573 / 10 ^ 15

/-! ## 1. Rank-constant Taylor certification -/

/-- 19-term (degree-18) Taylor rank-constant check justifying `M_glob = 647647 / 200000`
for all `n ∈ [12, 22]`. -/
theorem rank_taylor_M_glob :
    ∀ n ∈ Finset.Icc (12 : ℕ) 22,
      (n : ℚ) < ∑ k ∈ Finset.range 19,
        ((647647 / 200000 : ℚ) * ((n : ℚ) - 1) / (n : ℚ)) ^ k / (Nat.factorial k : ℚ) := by
  intro n hn
  fin_cases hn <;> norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma taylor_tail_bound {x : ℚ} (hx0 : 0 ≤ x) (m : ℕ) :
    ∑ k ∈ Finset.range (19 + m), x ^ k / (Nat.factorial k : ℚ) ≤
      ∑ k ∈ Finset.range 19, x ^ k / (Nat.factorial k : ℚ) +
        x ^ 19 / (Nat.factorial 19 : ℚ) * ∑ j ∈ Finset.range m, (x / 20) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_range_succ]
    have hstep : x ^ (19 + m) / (Nat.factorial (19 + m) : ℚ) ≤
        x ^ 19 / (Nat.factorial 19 : ℚ) * (x / 20) ^ m := by
      clear ih
      induction m with
      | zero => simp
      | succ m ihm =>
        have hfac : (Nat.factorial (19 + (m + 1)) : ℚ) =
            (Nat.factorial (19 + m) : ℚ) * ((19 + m + 1 : ℕ) : ℚ) := by
          rw [← add_assoc, Nat.factorial_succ, mul_comm]
          push_cast
          ring
        have hge20 : (20 : ℚ) ≤ ((19 + m + 1 : ℕ) : ℚ) := by
          norm_cast
          omega
        have hpos_fac : (0 : ℚ) < (Nat.factorial (19 + m) : ℚ) := by positivity
        have h1 : x ^ (19 + (m + 1)) / (Nat.factorial (19 + (m + 1)) : ℚ) =
            (x ^ (19 + m) / (Nat.factorial (19 + m) : ℚ)) *
              (x / ((19 + m + 1 : ℕ) : ℚ)) := by
          rw [hfac, ← add_assoc, pow_succ]
          ring
        have hpow : (x / 20) ^ (m + 1) = (x / 20) ^ m * (x / 20) := pow_succ _ _
        rw [h1, hpow, ← mul_assoc]
        calc
          (x ^ (19 + m) / (Nat.factorial (19 + m) : ℚ)) * (x / ((19 + m + 1 : ℕ) : ℚ))
              ≤ (x ^ 19 / (Nat.factorial 19 : ℚ) * (x / 20) ^ m) *
                  (x / ((19 + m + 1 : ℕ) : ℚ)) := by
                gcongr
          _ ≤ (x ^ 19 / (Nat.factorial 19 : ℚ) * (x / 20) ^ m) * (x / 20) := by
                gcongr
    have hsum : ∑ j ∈ Finset.range (m + 1), (x / 20) ^ j =
        ∑ j ∈ Finset.range m, (x / 20) ^ j + (x / 20) ^ m := Finset.sum_range_succ _ _
    rw [hsum, mul_add]
    linarith

private lemma geom_sum_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (∑ j ∈ Finset.range m, r ^ j) * (1 - r) = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  have hr_pos : 0 ≤ r ^ m := pow_nonneg hr0 m
  have hle : (∑ j ∈ Finset.range m, r ^ j) * (1 - r) ≤ 1 := by
    rw [hmul]
    linarith
  exact (le_div_iff₀ h1r).mpr (by simpa using hle)

/-- Negative control at `n = 22`: `M = 647646 / 200000` fails at degree 18 (`range 19`),
and its exact geometric-tail exponential upper bound is strictly below `22`, so every partial sum
`∑ k ∈ Finset.range N, ...` (including degree 39 / 40 terms in `k11_margin_push.py`) is `< 22`. -/
theorem rank_taylor_M_glob_neg_22 :
    let x : ℚ := (647646 / 200000 : ℚ) * 21 / 22
    (∑ k ∈ Finset.range 19, x ^ k / (Nat.factorial k : ℚ) < 22) ∧
    (∑ k ∈ Finset.range 19, x ^ k / (Nat.factorial k : ℚ) +
      x ^ 19 / ((Nat.factorial 19 : ℚ) * (1 - x / 20)) < 22) ∧
    (∀ N : ℕ, ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℚ) < 22) := by
  intro x
  have h19 : ∑ k ∈ Finset.range 19, x ^ k / (Nat.factorial k : ℚ) < 22 := by
    dsimp only [x]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have htail : ∑ k ∈ Finset.range 19, x ^ k / (Nat.factorial k : ℚ) +
      x ^ 19 / ((Nat.factorial 19 : ℚ) * (1 - x / 20)) < 22 := by
    dsimp only [x]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine ⟨h19, htail, ?_⟩
  intro N
  have hx0 : 0 ≤ x := by dsimp only [x]; norm_num
  have hx20 : x < 20 := by dsimp only [x]; norm_num
  by_cases hN : N ≤ 19
  · have hsub : ∑ k ∈ Finset.range N, x ^ k / (Nat.factorial k : ℚ) ≤
        ∑ k ∈ Finset.range 19, x ^ k / (Nat.factorial k : ℚ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) ?_
      intro k _ _
      positivity
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, N = 19 + m := ⟨N - 19, by omega⟩
    have hbd := taylor_tail_bound hx0 m
    have hr0 : 0 ≤ x / 20 := by linarith
    have hr1 : x / 20 < 1 := by linarith
    have hg := geom_sum_le hr0 hr1 m
    have hcoeff : 0 ≤ x ^ 19 / (Nat.factorial 19 : ℚ) := by positivity
    have hmul : x ^ 19 / (Nat.factorial 19 : ℚ) * ∑ j ∈ Finset.range m, (x / 20) ^ j ≤
        x ^ 19 / ((Nat.factorial 19 : ℚ) * (1 - x / 20)) := by
      have h1 := mul_le_mul_of_nonneg_left hg hcoeff
      have h2 : x ^ 19 / (Nat.factorial 19 : ℚ) * (1 / (1 - x / 20)) =
          x ^ 19 / ((Nat.factorial 19 : ℚ) * (1 - x / 20)) := by ring
      linarith
    linarith

/-! ## 2. Fixed-kernel `K'` margin under `M_glob` (`45.95x`) -/

/-- Exact rational certificate for the `K'` fixed-kernel margin under `M_glob` (`quad` and `secant`):
budget, exact tight Cauchy square roots, `> 45.95x` baseline ratio, and `+10859883765 / 10^15`
gain over `clipMargin2`. -/
theorem clipMargin45x_cert :
    -- Room budget after full and cut
    (2079416767130 : ℚ) / 10 ^ 15 - 160178409063 / 10 ^ 15 - 71032355510 / 10 ^ 15 =
      1848206002557 / 10 ^ 15 ∧
    -- Tight Cauchy ceiling and net margin (quad)
    ((1356776753538 : ℚ) ^ 2 <
      (442437580243 + 796868545153) * (502645655802 + 982736463450) ∧
     ((442437580243 : ℚ) + 796868545153) * (502645655802 + 982736463450) ≤
      (1356776753539 : ℚ) ^ 2) ∧
    (1848206002557 : ℚ) / 10 ^ 15 - 1356776753539 / 10 ^ 15 = clipMargin45x_quad ∧
    -- Tight Cauchy ceiling and net margin (secant)
    ((1356776330804 : ℚ) ^ 2 <
      (442437580243 + 796867772886) * (502645655802 + 982736463450) ∧
     ((442437580243 : ℚ) + 796867772886) * (502645655802 + 982736463450) ≤
      (1356776330805 : ℚ) ^ 2) ∧
    (1848206002557 : ℚ) / 10 ^ 15 - 1356776330805 / 10 ^ 15 = clipMargin45x_secant ∧
    -- Ratio vs baseline (> 45.95x) and gain over clipMargin2
    (4595 / 100 : ℚ) * baselineMargin < clipMargin45x_quad ∧
    clipMargin45x_quad < (4596 / 100 : ℚ) * baselineMargin ∧
    (4595 / 100 : ℚ) * baselineMargin < clipMargin45x_secant ∧
    clipMargin45x_secant < (4596 / 100 : ℚ) * baselineMargin ∧
    clipMargin45x_quad - clipMargin2 = 10859883765 / 10 ^ 15 ∧
    clipMargin45x_secant - clipMargin2 = 10860306499 / 10 ^ 15 := by
  unfold baselineMargin clipMargin2 clipMargin45x_quad clipMargin45x_secant
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
          ⟨by norm_num, by norm_num⟩, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 3. Fixed-kernel `K'` margin under `M_perj` (`46.83x`) -/

/-- Exact rational certificate for the `K'` fixed-kernel margin under `M_perj` (`quad` and `secant`):
budget, exact tight Cauchy square roots, `> 46.82x` baseline ratio (rounds to `46.83x`),
and crossing the `5 / 10^4` (`0.0005`) threshold. -/
theorem clipMargin46x_cert :
    -- Room budget after full and cut
    (2079416767130 : ℚ) / 10 ^ 15 - 160175803150 / 10 ^ 15 - 70058422717 / 10 ^ 15 =
      1849182541263 / 10 ^ 15 ∧
    -- Tight Cauchy ceiling and net margin (quad)
    ((1348356850863 : ℚ) ^ 2 <
      (427103504669 + 796868545153) * (502645655802 + 982736463450) ∧
     ((427103504669 : ℚ) + 796868545153) * (502645655802 + 982736463450) ≤
      (1348356850864 : ℚ) ^ 2) ∧
    (1849182541263 : ℚ) / 10 ^ 15 - 1348356850864 / 10 ^ 15 = clipMargin46x_quad ∧
    -- Tight Cauchy ceiling and net margin (secant)
    ((1348356425489 : ℚ) ^ 2 <
      (427103504669 + 796867772886) * (502645655802 + 982736463450) ∧
     ((427103504669 : ℚ) + 796867772886) * (502645655802 + 982736463450) ≤
      (1348356425490 : ℚ) ^ 2) ∧
    (1849182541263 : ℚ) / 10 ^ 15 - 1348356425490 / 10 ^ 15 = clipMargin46x_secant ∧
    -- Ratio vs baseline (> 46.82x, < 46.83x) and crossing 0.0005
    (4682 / 100 : ℚ) * baselineMargin < clipMargin46x_quad ∧
    clipMargin46x_quad < (4683 / 100 : ℚ) * baselineMargin ∧
    (4682 / 100 : ℚ) * baselineMargin < clipMargin46x_secant ∧
    clipMargin46x_secant < (4683 / 100 : ℚ) * baselineMargin ∧
    (5 / 10 ^ 4 : ℚ) < clipMargin46x_quad ∧
    (5 / 10 ^ 4 : ℚ) < clipMargin46x_secant := by
  unfold baselineMargin clipMargin46x_quad clipMargin46x_secant
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
          ⟨by norm_num, by norm_num⟩, by norm_num,
          by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## 4. Second-kernel `K_hat_theta` threshold certificates and negative controls -/

/-- Exact rational certificate for `θ = 0.5978493` under `M_glob` (`k = 8, N = 14`,
`bands = 30198`, `octets = 15063114`): `D_mass` identity, tight Cauchy root, and positive net margin
`+99458846 / 10^15`. -/
theorem theta5978493_cert :
    (6 / 10 - 5978493 / 10 ^ 7 : ℚ) / (600 / 2133) = 15291477 / 2000000000 ∧
    (2079416767130 : ℚ) / 10 ^ 15 - 160178409063 / 10 ^ 15 - 71032355510 / 10 ^ 15 =
      1848206002557 / 10 ^ 15 ∧
    ((1848091450398 : ℚ) ^ 2 <
      (468232282044 + 1379859168355) * (468232282044 + 1379859168355) ∧
     ((468232282044 : ℚ) + 1379859168355) * (468232282044 + 1379859168355) ≤
      (1848091450399 : ℚ) ^ 2) ∧
    (1848206002557 : ℚ) / 10 ^ 15 - 1848091450399 / 10 ^ 15 -
      30198 / 10 ^ 15 - 15063114 / 10 ^ 15 = theta5978493Margin ∧
    0 < theta5978493Margin := by
  unfold theta5978493Margin
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Negative control at `θ = 0.5978492` under `M_glob` (`k = 8, N = 14`):
exact root lower bound gives strictly negative net balance `-21211063 / 10^15 < 0`. -/
theorem theta5978492_neg_cert :
    (6 / 10 - 5978492 / 10 ^ 7 : ℚ) / (600 / 2133) = 3823047 / 500000000 ∧
    (1848212120308 : ℚ) ^ 2 ≤
      (468232282044 + 1379979838264) * (468232282044 + 1379979838264) ∧
    (1848206002557 : ℚ) / 10 ^ 15 - 1848212120308 / 10 ^ 15 -
      30198 / 10 ^ 15 - 15063114 / 10 ^ 15 = (-21211063 : ℚ) / 10 ^ 15 ∧
    ((-21211063 : ℚ) / 10 ^ 15) < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact rational certificate for `θ = 0.5978417` under `M_perj` (`k = 8, N = 14`,
`bands = 30198`, `octets = 15063114`): `D_mass` identity, tight Cauchy root, and positive net margin
`+45120573 / 10^15`. -/
theorem theta5978417_cert :
    (6 / 10 - 5978417 / 10 ^ 7 : ℚ) / (600 / 2133) = 15345513 / 2000000000 ∧
    (2079416767130 : ℚ) / 10 ^ 15 - 160175803150 / 10 ^ 15 - 70058422717 / 10 ^ 15 =
      1849182541263 / 10 ^ 15 ∧
    ((1849122327377 : ℚ) ^ 2 <
      (460078759220 + 1389043568158) * (460078759220 + 1389043568158) ∧
     ((460078759220 : ℚ) + 1389043568158) * (460078759220 + 1389043568158) ≤
      (1849122327378 : ℚ) ^ 2) ∧
    (1849182541263 : ℚ) / 10 ^ 15 - 1849122327378 / 10 ^ 15 -
      30198 / 10 ^ 15 - 15063114 / 10 ^ 15 = theta5978417Margin ∧
    0 < theta5978417Margin := by
  unfold theta5978417Margin
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- Negative control at `θ = 0.5978416` under `M_perj` (`k = 8, N = 14`):
exact root lower bound gives strictly negative net balance `-75908931 / 10^15 < 0`. -/
theorem theta5978416_neg_cert :
    (6 / 10 - 5978416 / 10 ^ 7 : ℚ) / (600 / 2133) = 959139 / 125000000 ∧
    (1849243356882 : ℚ) ^ 2 ≤
      (460078759220 + 1389164597662) * (460078759220 + 1389164597662) ∧
    (1849182541263 : ℚ) / 10 ^ 15 - 1849243356882 / 10 ^ 15 -
      30198 / 10 ^ 15 - 15063114 / 10 ^ 15 = (-75908931 : ℚ) / 10 ^ 15 ∧
    ((-75908931 : ℚ) / 10 ^ 15) < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

#print axioms rank_taylor_M_glob
#print axioms rank_taylor_M_glob_neg_22
#print axioms clipMargin45x_cert
#print axioms clipMargin46x_cert
#print axioms theta5978493_cert
#print axioms theta5978492_neg_cert
#print axioms theta5978417_cert
#print axioms theta5978416_neg_cert

end TwinPrimes.BoundedGapSieve.K11Margin46x
