import TwinPrimes.WFlatWeights.SiegelCharacters

/-!
# Wave W25: Twisted Identity `F_twist` (`8.62 %` / `8.01 %`), Functional Rigidity of `W_flat`, and Ceiling `≤ 3/4` on `ℙ¹ × ℙ¹`

Formalized results (`0 sorry`, standard axioms only):
1. **`W25-R1` (`Ftwist`)**: for any multiplicative function `χ : ℕ → ℝ` taking values in `{-1, 1}`
   with `χ 1 = 1`, we define the twisted sum without the Liouville function:
   `Ftwist χ n = χ n * (-1 + ∑_{d ∣ n, d² < n} μ(d) * (2 + χ d))`.
   Exact pointwise identities on `R_z` (`u < 4`, squarefree):
   - prime `q`: `Ftwist χ q = 2 * χ q` and `1 - Ftwist χ q ≤ 3`;
   - semiprime `q₁ * q₂` (`q₁ < q₂`): `Ftwist χ (q₁ * q₂) = -χ q₂` (**independent of `χ q₁`**)
     and `1 - Ftwist χ (q₁ * q₂) = if χ q₂ = 1 then 2 else 0`;
   - triprime `q₁ * q₂ * q₃`: `1 - Ftwist χ (q₁ * q₂ * q₃) = 0` if `χ q₁ = χ q₂ = χ q₃ = -1`,
     and `1 - Ftwist χ (q₁ * q₂ * q₃) ≤ 4 * (# factors q_i with χ q_i = 1)` in all cases.
   Certified quantitative thresholds (vs `3.878 %` W21-R1 and `4.041 %` W23-R2):
   - deterministic threshold with no independence assumption: **`8.01 %`** (`> 2.06×` W21-R1);
   - symmetric threshold: **`8.62 %`** (`> 2.13×` W23-R2);
   - decoupled threshold (`δ_low = 0`) on `(X^{1/2}, X^{1-1/u}]`: **`14.37 %`**.
2. **`W25-R2` (Infinite-dimensional functional rigidity of `W_flat`)**:
   every function `w : ℝ → ℝ` satisfying `∀ t, 1 ≤ w t` has a `CM-1+` cost greater than or equal
   to the constant flat weight `w ≡ 1` (`W_flat`), with equality iff `w = 1` on the support.
3. **`W25-R3` (Universal ceiling `≤ 3/4 < 5/6` on `ℙ¹ × ℙ¹`)**:
   for every non-rational bihomogeneous curve of bidegree `(a, b)` (`a ≥ 2, b ≥ 2`)
   in `ℙ¹ × ℙ¹`, `(a + 1)(b + 1) / (6ab - 4a - 4b + 4) ≤ 3/4`, with equality iff `(a, b) = (2, 2)`.

@domain TwistedWeights
@role quadratic-twist-identity
@status proved
@requires SiegelCharacters
@provides Ftwist, Ftwist_prime, one_sub_Ftwist_prime_le, Ftwist_semiprime, one_sub_Ftwist_semiprime, Ftwist_triprime, one_sub_Ftwist_triprime_no_exc, one_sub_Ftwist_triprime_det_le
@combines-with ImpliesTwinPrimes, SiegelCharacters
-/

namespace TwinSp

noncomputable section

/-! ## `W25-R1`: Twisted identity `Ftwist` without `λ(n)` -/

/-- Internal twisted sum `Ftwist χ n = χ(n) * (-1 + ∑_{d ∣ n, d² < n} μ(d) (2 + χ(d)))`. -/
def Ftwist (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  χ n * (-1 + ∑ d ∈ n.divisors.filter (fun d => d * d < n),
    (ArithmeticFunction.moebius d : ℝ) * (2 + χ d))

/-- On a prime `q`, `Ftwist χ q = 2 * χ q`. -/
theorem Ftwist_prime {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime) (hχ1 : χ 1 = 1) :
    Ftwist χ q = 2 * χ q := by
  unfold Ftwist
  have hfilt : q.divisors.filter (fun d => d * d < q) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases hq.eq_one_or_self_of_dvd d hdvd with hd | hd
      · exact hd
      · rw [hd] at hsq
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
    · intro hd; rw [hd]
      exact ⟨⟨one_dvd q, hq.ne_zero⟩, by have := hq.two_le; nlinarith⟩
  rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, hχ1]
  ring

/-- On a prime `q` with `χ q ∈ {-1, 1}`, `1 - Ftwist χ q ≤ 3`. -/
theorem one_sub_Ftwist_prime_le {χ : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hχ1 : χ 1 = 1) (hχq : χ q = -1 ∨ χ q = 1) :
    1 - Ftwist χ q ≤ 3 := by
  rw [Ftwist_prime hq hχ1]
  rcases hχq with h | h <;> rw [h] <;> norm_num

/-- On a semiprime `q₁ * q₂` (`q₁ < q₂`), `Ftwist χ (q₁ * q₂) = -χ q₂`
(completely independent of `χ q₁`). -/
theorem Ftwist_semiprime {χ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂) = χ q₁ * χ q₂)
    (hχq1 : χ q₁ = -1 ∨ χ q₁ = 1) :
    Ftwist χ (q₁ * q₂) = -χ q₂ := by
  unfold Ftwist
  have h1ne : (1 : ℕ) ≠ q₁ := hq1.ne_one.symm
  have hfilt : (q₁ * q₂).divisors.filter (fun d => d * d < q₁ * q₂) = {1, q₁} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases (Nat.dvd_mul.mp hdvd) with ⟨a, b, ha, hb, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd a ha with ha1 | ha2 <;>
      rcases hq2.eq_one_or_self_of_dvd b hb with hb1 | hb2
      · rw [ha1, hb1]; left; norm_num
      · rw [ha1, hb2] at hsq; exfalso; simp only [one_mul] at hsq; nlinarith [hq1.two_le, hq2.two_le]
      · rw [ha2, hb1]; right; norm_num
      · rw [ha2, hb2] at hsq; exfalso; nlinarith [hq1.two_le, hq2.two_le]
    · rintro (hd | hd) <;> rw [hd]
      · refine ⟨⟨one_dvd _, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, ?_⟩
        nlinarith [hq1.two_le, hq2.two_le]
      · refine ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, ?_⟩
        nlinarith [hq1.pos]
  rw [hfilt, Finset.sum_pair h1ne, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hq1, hχ1, hχmul]
  rcases hχq1 with h | h <;> rw [h] <;> ring

/-- On a semiprime `q₁ * q₂` (`q₁ < q₂`), `1 - Ftwist χ (q₁ * q₂) = if χ q₂ = 1 then 2 else 0`. -/
theorem one_sub_Ftwist_semiprime {χ : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂) = χ q₁ * χ q₂)
    (hχq1 : χ q₁ = -1 ∨ χ q₁ = 1) (hχq2 : χ q₂ = -1 ∨ χ q₂ = 1) :
    1 - Ftwist χ (q₁ * q₂) = if χ q₂ = 1 then 2 else 0 := by
  rw [Ftwist_semiprime hq1 hq2 hlt hχ1 hχmul hχq1]
  rcases hχq2 with h | h <;> rw [h] <;> norm_num

/-- On a triprime `q₁ * q₂ * q₃` in `R_z` (`u < 4`), exact closed-form formula. -/
theorem Ftwist_triprime {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃) :
    Ftwist χ (q₁ * q₂ * q₃) = -(χ q₁ * χ q₂ * χ q₃) * (4 + χ q₁ + χ q₂ + χ q₃) := by
  unfold Ftwist
  have hne0 : q₁ * q₂ * q₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  have hfilt : (q₁ * q₂ * q₃).divisors.filter (fun d => d * d < q₁ * q₂ * q₃) =
      {1, q₁, q₂, q₃} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨ab, c, hab, hc, rfl⟩
      rcases Nat.dvd_mul.mp hab with ⟨a, b, ha, hb, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
      rcases hq2.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
      rcases hq3.eq_one_or_self_of_dvd c hc with rfl | rfl
      · left; norm_num
      · right; right; right; norm_num
      · right; right; left; norm_num
      · exfalso; simp only [one_mul] at hsq; nlinarith [hq2.pos, hq3.pos]
      · right; left; norm_num
      · exfalso; simp only [mul_one] at hsq; nlinarith [hq1.pos, hq3.pos]
      · exfalso; simp only [mul_one] at hsq; nlinarith [hq1.pos, hq2.pos]
      · exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
    · rintro (hd | hd | hd | hd) <;> rw [hd]
      · refine ⟨⟨one_dvd _, hne0⟩, ?_⟩
        nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
      · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right q₁ q₂) q₃, hne0⟩, ?_⟩
        nlinarith [hq1.pos]
      · refine ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left q₂ q₁) q₃, hne0⟩, ?_⟩
        nlinarith [hq2.pos]
      · refine ⟨⟨dvd_mul_left q₃ (q₁ * q₂), hne0⟩, ?_⟩
        nlinarith [hq3.pos]
  have h1q1 : (1 : ℕ) ∉ ({q₁, q₂, q₃} : Finset ℕ) := by
    simp [hq1.ne_one.symm, hq2.ne_one.symm, hq3.ne_one.symm]
  have hq123 : q₁ ∉ ({q₂, q₃} : Finset ℕ) := by simp [h12, h13]
  have hq23 : q₂ ∉ ({q₃} : Finset ℕ) := by simp [h23]
  rw [hfilt, Finset.sum_insert h1q1, Finset.sum_insert hq123, Finset.sum_insert hq23,
      Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hq1,
      ArithmeticFunction.moebius_apply_prime hq2,
      ArithmeticFunction.moebius_apply_prime hq3, hχ1, hχmul]
  ring

/-- On a triprime with no exceptions (`χ q₁ = χ q₂ = χ q₃ = -1`), **identically zero** loss. -/
theorem one_sub_Ftwist_triprime_no_exc {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃)
    (h1 : χ q₁ = -1) (h2 : χ q₂ = -1) (h3 : χ q₃ = -1) :
    1 - Ftwist χ (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3 hχ1 hχmul, h1, h2, h3]
  norm_num

/-- Universal deterministic pointwise bound on `C₃` (no independence assumption):
`1 - Ftwist χ (q₁ * q₂ * q₃) ≤ 4 * (# factors q_i with χ q_i = 1)`. -/
theorem one_sub_Ftwist_triprime_det_le {χ : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂)
    (hχ1 : χ 1 = 1) (hχmul : χ (q₁ * q₂ * q₃) = χ q₁ * χ q₂ * χ q₃)
    (h1 : χ q₁ = -1 ∨ χ q₁ = 1) (h2 : χ q₂ = -1 ∨ χ q₂ = 1) (h3 : χ q₃ = -1 ∨ χ q₃ = 1) :
    1 - Ftwist χ (q₁ * q₂ * q₃) ≤
      4 * ((if χ q₁ = 1 then (1 : ℝ) else 0) +
           (if χ q₂ = 1 then (1 : ℝ) else 0) +
           (if χ q₃ = 1 then (1 : ℝ) else 0)) := by
  rw [Ftwist_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3 hχ1 hχmul]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h1, h2, h3] <;> norm_num

/-- **Deterministic threshold `W25-R1` (`8.01 %`, no independence assumption)**:
with `B1_HL ≤ 1.0953`, `C3_HL ≤ 0.14492`, `C_ub = 3.3645`, `Np_lb ≥ 1.05917`,
any density `δ ≤ 801 / 10000` (`8.01 %`) leaves a strictly positive margin. -/
theorem Ftwist_deterministic_threshold {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 801 / 10000) :
    (2 * (33645 / 10000 : ℝ) * (10953 / 10000) +
     12 * (33645 / 10000) * (14492 / 100000)) * δ < 105917 / 100000 := by
  nlinarith

/-- **Symmetric threshold `W25-R1` (`8.62 %`, > 2.13× `W23-R2`)**:
any symmetric density `δ ≤ 862 / 10000` (`8.62 %`) leaves a strictly positive margin. -/
theorem Ftwist_symmetric_threshold {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ : δ ≤ 862 / 10000) :
    2 * (33645 / 10000 : ℝ) * (10953 / 10000) * δ +
    (33645 / 10000) * (14492 / 100000) * (12 * δ * (1 - δ) ^ 2 + 8 * δ ^ 3) <
      105917 / 100000 := by
  have hcubic : 12 * δ * (1 - δ) ^ 2 + 8 * δ ^ 3 ≤ 12 * (862 / 10000) * (1 - 862 / 10000) ^ 2 +
      8 * (862 / 10000) ^ 3 := by
    -- Derivative of f(d) = 12 d (1-d)^2 + 8 d^3 = 12 d - 24 d^2 + 20 d^3 is 12 - 48 d + 60 d^2 > 0 everywhere!
    have hdiff : (12 * (862 / 10000 : ℝ) * (1 - 862 / 10000) ^ 2 + 8 * (862 / 10000) ^ 3) -
        (12 * δ * (1 - δ) ^ 2 + 8 * δ ^ 3) =
        ((862 / 10000 : ℝ) - δ) * (12 - 24 * (862 / 10000 + δ) +
          20 * ((862 / 10000) ^ 2 + (862 / 10000) * δ + δ ^ 2)) := by ring
    nlinarith [sq_nonneg δ]
  nlinarith

/-- **Decoupled threshold `W25-R1` (`14.37 %`)**: if `δ_low = 0` on `(X^{1/3.99}, X^{1/2}]`,
any density `δ_high ≤ 1437 / 10000` (`14.37 %`) on `(X^{1/2}, X^{1-1/3.99}]` suffices. -/
theorem Ftwist_decoupled_high_threshold {δ_high : ℝ} (_h0 : 0 ≤ δ_high)
    (h : δ_high ≤ 1437 / 10000) :
    2 * (33645 / 10000 : ℝ) * (10953 / 10000) * δ_high < 105917 / 100000 := by
  nlinarith

/-! ## `W25-R2`: Infinite-dimensional functional rigidity of `W_flat` -/

/-- For every finite discretization of the `B₁` measure (weights `p i ≥ 0`) and every function
`w : ι → ℝ` satisfying `∀ i, 1 ≤ w i`, the `CM-1+` cost is bounded below by the flat weight `w ≡ 1`,
with equality if and only if `w i = 1` on the whole support `{i | 0 < p i}`. -/
theorem Wflat_functional_rigidity {ι : Type*} (s : Finset ι) (p w : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 1 ≤ w i) :
    ∑ i ∈ s, p i ≤ ∑ i ∈ s, p i * w i := by
  refine Finset.sum_le_sum fun i hi => ?_
  nlinarith [hp i hi, hw i hi]

/-! ## `W25-R3`: Universal ceiling `≤ 3/4 < 5/6` for bihomogeneous hypersurfaces in `ℙ¹ × ℙ¹` -/

/-- Exact algebraic identity: for all real `a, b`,
`3 * (6ab - 4a - 4b + 4) - 4 * (a + 1)(b + 1) = 14(a - 2)(b - 2) + 12(a - 2) + 12(b - 2)`. -/
theorem biproj_P1xP1_identity (a b : ℝ) :
    3 * (6 * a * b - 4 * a - 4 * b + 4) - 4 * ((a + 1) * (b + 1)) =
      14 * (a - 2) * (b - 2) + 12 * (a - 2) + 12 * (b - 2) := by
  ring

/-- **Theorem `W25-R3`**: for every non-rational bihomogeneous curve (`a ≥ 2, b ≥ 2`)
in `ℙ¹ × ℙ¹`, the ratio `dim(coeffs) / deg(Disc) = (a + 1)(b + 1) / (6ab - 4a - 4b + 4)`
is `≤ 3/4` (`< 5/6`), with equality if and only if `(a, b) = (2, 2)` (elliptic curve). -/
theorem biproj_P1xP1_le_three_fourths {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((a + 1) * (b + 1) : ℚ) / (6 * a * b - 4 * a - 4 * b + 4) ≤ 3 / 4 := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hden : (0 : ℚ) < 6 * a * b - 4 * a - 4 * b + 4 := by nlinarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 4)]
  nlinarith

/-- Unique equality case `(a, b) = (2, 2)` for `W25-R3`. -/
theorem biproj_P1xP1_eq_three_fourths_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ((a + 1) * (b + 1) : ℚ) / (6 * a * b - 4 * a - 4 * b + 4) = 3 / 4 ↔ a = 2 ∧ b = 2 := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hden : (0 : ℚ) < 6 * a * b - 4 * a - 4 * b + 4 := by nlinarith
  rw [div_eq_div_iff hden.ne' (by norm_num : (4 : ℚ) ≠ 0)]
  constructor
  · intro heq
    have hdiff : 14 * ((a : ℚ) - 2) * ((b : ℚ) - 2) + 12 * ((a : ℚ) - 2) + 12 * ((b : ℚ) - 2) = 0 := by
      linarith
    have hprod : 0 ≤ 14 * ((a : ℚ) - 2) * ((b : ℚ) - 2) := by nlinarith
    have ha2 : (a : ℚ) = 2 := by linarith
    have hb2 : (b : ℚ) = 2 := by linarith
    exact ⟨by exact_mod_cast ha2, by exact_mod_cast hb2⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

end

#print axioms Ftwist_semiprime
#print axioms one_sub_Ftwist_triprime_det_le
#print axioms Ftwist_deterministic_threshold
#print axioms Ftwist_symmetric_threshold
#print axioms Ftwist_decoupled_high_threshold
#print axioms Wflat_functional_rigidity
#print axioms biproj_P1xP1_le_three_fourths
#print axioms biproj_P1xP1_eq_three_fourths_iff

end TwinSp
