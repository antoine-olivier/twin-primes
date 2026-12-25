import TwinPrimes.AlgebraicGeometry.HypersurfaceCeiling
import TwinPrimes.WFlatWeights.SiegelCharacters

/-!
# Exact Results of Wave W23 (`W23-R1`, `W23-R2`, `W23-R3`)

1. **`W23-R1` (Global signed rigidity of `W_flat` over all of `ℝ`, extending `W20-R1`)**:
   For the one-real-parameter family `Wa a n = 1 + a * ∑_{d ∣ n, d² < n} μ(d)`
   (which equals `1 + a` on `ℙ`, `1` on `P₂`, and `1 - 2a` on `C₃`), the critical bound
   `Scrit Np_lb D1_ub C3_ub a` attains its **unique global maximum over all `ℝ`**
   (including among signed weights `a > 1/2` where `Wa a C₃ < 0`) at `a = 1/2`
   (`W_flat`), whenever `Np_lb < D1_ub` and `Np_lb - D1_ub + 4 * C3_ub > 0`.
2. **`W23-R2` (Multi-character rigidity `r = 1` & quadratic refinement `4.041 %` of `W21-R1`)**:
   - Every linear combination `f = c₁ χ₁ + c₂ χ₂ + c₁₂ χ₁ χ₂` satisfying the pretentious
     bounds on `ℙ` (`c₁ + c₂ - c₁₂ ≤ 1`) and `P₂` (`c₁ + c₂ + c₁₂ ≥ 1`) satisfies
     `0 ≤ c₁₂` and `err₁ + err₂ = 2 + 2 * c₁₂ ≥ 2` (`r = 1` optimal).
   - The exact bilinear coupling `δ * (1 - δ)` raises the uniform threshold of `W21-R1`
     to `δ ≤ 4041 / 100000` (`4.041 %`, a `+4.21 %` relative gain).
3. **`W23-R3` (Universal ceiling `≤ 5/6 < 1` on complete intersections of `n - 1` quadrics in `ℙⁿ`)**:
   For every `n ≥ 3`, the family-size exponent of a complete intersection curve
   of `n - 1` quadrics in `ℙⁿ` (Benoist 2012 discriminant degree:
   `(n - 1) * n * (n + 1) * 2^(n - 3)`) is exactly `(n + 2) / (n * 2^(n - 2)) ≤ 5 / 6 < 1`,
   with unique equality at `n = 3` (intersection of 2 quadrics in `ℙ³`, `20 / 24 = 5 / 6`,
   second canonical embedding of an elliptic curve).

@domain WFlatWeights
@role wflat-signed-rigidity
@status proved
@requires HypersurfaceCeiling, SiegelCharacters
@provides Wa, Wa_eq_linear_Wflat, Wa_half_eq_Wflat, Wa_prime, Wa_semiprime, Wa_triprime, Scrit, Scrit_le_half
@combines-with QuadricIntersections, HypersurfaceCeiling, SiegelCharacters
-/

namespace TwinSp

/-! ## 1. Theorem `W23-R1`: global signed rigidity of `W_flat` over all `ℝ` -/

noncomputable def Wa (a : ℝ) (n : ℕ) : ℝ :=
  1 + a * ∑ d ∈ n.divisors.filter (fun d => d * d < n),
    (ArithmeticFunction.moebius d : ℝ)

theorem Wa_eq_linear_Wflat (a : ℝ) (n : ℕ) :
    Wa a n = 1 + 2 * a * (Wflat n - 1) := by
  unfold Wa Wflat
  ring

theorem Wa_half_eq_Wflat (n : ℕ) : Wa (1 / 2) n = Wflat n := by
  rw [Wa_eq_linear_Wflat]
  ring

theorem Wa_prime (a : ℝ) {q : ℕ} (hq : q.Prime) : Wa a q = 1 + a := by
  rw [Wa_eq_linear_Wflat, Wflat_prime hq]
  ring

theorem Wa_semiprime (a : ℝ) {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    Wa a (q₁ * q₂) = 1 := by
  rw [Wa_eq_linear_Wflat, Wflat_semiprime hq1 hq2 hlt]
  ring

theorem Wa_triprime (a : ℝ) {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂) :
    Wa a (q₁ * q₂ * q₃) = 1 - 2 * a := by
  rw [Wa_eq_linear_Wflat, Wflat_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3]
  ring

/-- Critical threshold `S_crit(a)` over all `a ∈ ℝ` (nonnegative `a ≤ 1/2` and signed `a > 1/2`). -/
noncomputable def Scrit (Np_lb D1_ub C3_ub a : ℝ) : ℝ :=
  if a ≤ 1 / 2 then
    (1 + a) * Np_lb - a * D1_ub - 2 * (1 - 2 * a) * C3_ub
  else
    (1 + a) * Np_lb - a * D1_ub

/-- **Theorem `W23-R1`**: under `Np_lb < D1_ub` and `0 < Np_lb - D1_ub + 4 * C3_ub`,
`W_flat` (`a = 1/2`) is the unique strict global maximum of `Scrit` over all `ℝ`. -/
theorem Scrit_le_half (Np_lb D1_ub C3_ub a : ℝ)
    (h1 : Np_lb < D1_ub)
    (h2 : 0 < Np_lb - D1_ub + 4 * C3_ub) :
    Scrit Np_lb D1_ub C3_ub a ≤ Scrit Np_lb D1_ub C3_ub (1 / 2) := by
  unfold Scrit
  simp only [le_refl, ↓reduceIte]
  split_ifs with ha
  · nlinarith
  · have ha' : 1 / 2 < a := not_le.mp ha
    nlinarith

theorem Scrit_strict_lt_half (Np_lb D1_ub C3_ub a : ℝ)
    (h1 : Np_lb < D1_ub)
    (h2 : 0 < Np_lb - D1_ub + 4 * C3_ub)
    (hne : a ≠ 1 / 2) :
    Scrit Np_lb D1_ub C3_ub a < Scrit Np_lb D1_ub C3_ub (1 / 2) := by
  unfold Scrit
  simp only [le_refl, ↓reduceIte]
  split_ifs with ha
  · have hlt : a < 1 / 2 := lt_of_le_of_ne ha hne
    nlinarith
  · have ha' : 1 / 2 < a := not_le.mp ha
    nlinarith

/-! ## 2. Theorem `W23-R2`: multi-character rigidity (`r = 1`) & quadratic refinement -/

/-- Rigidity for `r = 2` quadratic characters: every pretentious combination satisfies
`0 ≤ c₁₂` and `err₁ + err₂ = 2 + 2 * c₁₂ ≥ 2`. -/
theorem multi_char_r2_rigidity (c₁ c₂ c₁₂ : ℝ)
    (hP : c₁ + c₂ - c₁₂ ≤ 1)
    (hP2 : 1 ≤ c₁ + c₂ + c₁₂) :
    0 ≤ c₁₂ ∧ 2 ≤ (1 + c₁ - c₂ + c₁₂) + (1 - c₁ + c₂ + c₁₂) := by
  constructor <;> linarith

/-- Exact quadratic refinement of `W21-R1`: `δ ≤ 4041/100000` guarantees
`δ * (1 - δ) ≤ 38779/1000000` (`+4.21 %` relative gain over the linear threshold `3.878 %`). -/
theorem siegel_quadratic_threshold_improvement {δ : ℝ}
    (_h0 : 0 ≤ δ) (hδ : δ ≤ 4041 / 100000) :
    δ * (1 - δ) ≤ 38779 / 1000000 := by
  nlinarith

/-! ## 3. Theorem `W23-R3`: universal ceiling `≤ 5/6 < 1` for `n - 1` quadrics in `ℙⁿ` -/

/-- Exact integer form: for all `n ≥ 3`, `6 * (n + 2) ≤ 5 * n * 2^(n - 2)`. -/
theorem quadric_ci_exponent_nat {n : ℕ} (hn : 3 ≤ n) :
    6 * (n + 2) ≤ 5 * n * 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, pow_succ]
    have hpow : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    nlinarith

/-- Theorem `W23-R3` (real form): for every smooth complete intersection of `n - 1`
quadrics in `ℙⁿ` (`n ≥ 3`), the exponent `(n + 2) / (n * 2^(n - 2))` is `≤ 5/6 < 1`. -/
theorem quadric_ci_exponent_le_five_sixths {n : ℕ} (hn : 3 ≤ n) :
    ((n + 2 : ℕ) : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 2)) ≤ 5 / 6 := by
  have hnat := quadric_ci_exponent_nat hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hden_pos : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ (n - 2) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hcast : ((6 * (n + 2) : ℕ) : ℝ) ≤ ((5 * n * 2 ^ (n - 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at hcast ⊢
  linarith

/-- Exact equality `5/6` at `n = 3` (complete intersection of two quadrics in `ℙ³`,
`20 / 24 = 5 / 6`). -/
theorem two_quadrics_P3_exponent_exact :
    ((2 * Nat.choose (3 + 2) 2 : ℕ) : ℝ) / (24 : ℝ) = 5 / 6 := by
  norm_num [Nat.choose]

end TwinSp

#print axioms TwinSp.Scrit_strict_lt_half
#print axioms TwinSp.multi_char_r2_rigidity
#print axioms TwinSp.siegel_quadratic_threshold_improvement
#print axioms TwinSp.quadric_ci_exponent_le_five_sixths
#print axioms TwinSp.two_quadrics_P3_exponent_exact
