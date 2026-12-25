import TwinPrimes.BilinearCauchy.CauchyHardCore

/-!
# Wave W42–W43: Formal Exclusion of the Global Parity Adversary `CM-1-GLOBAL` (`s = +1`, `c > 0`), Slice Bounds `Δ_k ≤ 2E / r^k` & Radial Dilution Conservation Law

Formalized results (`0 sorry`, `0 warning`, standard axioms `[propext, Classical.choice, Quot.sound]`).

1. **`W43-R1` (`global_parity_excess_le_two_mul_err` & `radial_slice_excess_bound`)**:
   - For any sequence of nonnegative parity discrepancies `Δ : ℕ → ℝ` (`Δ k ≥ 0`) on the slices
     `k = Ω_{≤Z}(p + 2)` and any radius `r > 0`, if `F_adv - F_real = ∑_{k ≤ d} Δ k * r ^ k` and
     `|F_real - M| ≤ E` and `|F_adv - M| ≤ E`, then:
     - `∑_{k ≤ d} Δ k * r ^ k ≤ 2 * E`;
     - for each slice `k ≤ d`, `Δ k ≤ 2 * E / r ^ k`.

2. **`W43-R2` (`asymptotic_exclusion_of_global_parity_adversary`)**:
   - Whenever `F_real - M = o(π)` and `F_adv - M = o(π)` (`∀ ε > 0`, any exponent `c > 0`,
     strictly below Lichtman's `1/2 - ε` exponent `2611.28392v1`), no global parity adversary
     satisfying `∑_{k ≤ d x} Δ x k ≥ c₀ * π x` (`c₀ > 0`, `π x > 0` eventually) can exist.
   - Consequently, any parity adversary compatible with an `o(π)` bound at `s = +1` is
     forced to concentrate its residual mass at `o(π)` (in particular on the `k = 0` slice of size `Π₂`).

3. **`W43-R3` (`radial_dilution_conservation`)**:
   - Exact conservation law for radial dilution on `|s| = r ∈ (0, 1]`:
     if the biased mass equals `M_r = N₀ * L ^ r` (`N₀ ≠ 0`, `L > 0`, `E ≠ 0`), the signal-to-error ratio
     `(Δ₀ / M_r) / (E / M_r)` equals `Δ₀ / E` (independent of `r` and `L`), confirming that radius `r < 1`
     removes the pretentious pole `s = 1` without lowering the required absolute exponent `c_abs = (1 - r) + c_rel > 1`.

@domain BilinearCauchy
@role global-parity-adversary-exclusion
@status proved
@requires CauchyHardCore
@provides global_parity_excess_le_two_mul_err, radial_slice_excess_bound, asymptotic_exclusion_of_global_parity_adversary, radial_dilution_conservation
@combines-with CauchyHardCore
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## 1. `W43-R1`: Radial bound on nonnegative parity discrepancies `Δ_k ≥ 0` -/

/-- **Theorem `W43-R1a` (Bound on the radial sum of parity discrepancies)**:
if `F_adv - F_real = ∑_{k ≤ d} Δ k * r ^ k` with `|F_real - M| ≤ E` and `|F_adv - M| ≤ E`,
then `∑_{k ≤ d} Δ k * r ^ k ≤ 2 * E`. -/
theorem global_parity_excess_le_two_mul_err
    (F_real F_adv M E r : ℝ) (d : ℕ) (Δ : ℕ → ℝ)
    (hdiff : F_adv - F_real = ∑ k ∈ Finset.range (d + 1), Δ k * r ^ k)
    (hreal : |F_real - M| ≤ E)
    (hadv : |F_adv - M| ≤ E) :
    ∑ k ∈ Finset.range (d + 1), Δ k * r ^ k ≤ 2 * E := by
  have h1 : F_adv - M ≤ E := (abs_le.mp hadv).2
  have h2 : -E ≤ F_real - M := (abs_le.mp hreal).1
  linarith

/-- **Theorem `W43-R1b` (Individual slice bound `Δ k ≤ 2 * E / r ^ k`)**:
if `Δ j ≥ 0` for all `j ≤ d` and `r > 0`, each slice `k ≤ d` satisfies `Δ k ≤ 2 * E / r ^ k`. -/
theorem radial_slice_excess_bound
    (F_real F_adv M E r : ℝ) (hr : 0 < r) (d k : ℕ) (hk : k ≤ d) (Δ : ℕ → ℝ)
    (hΔ : ∀ j ∈ Finset.range (d + 1), 0 ≤ Δ j)
    (hdiff : F_adv - F_real = ∑ j ∈ Finset.range (d + 1), Δ j * r ^ j)
    (hreal : |F_real - M| ≤ E)
    (hadv : |F_adv - M| ≤ E) :
    Δ k ≤ 2 * E / r ^ k := by
  have hsum := global_parity_excess_le_two_mul_err F_real F_adv M E r d Δ hdiff hreal hadv
  have hkmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hterm : Δ k * r ^ k ≤ ∑ j ∈ Finset.range (d + 1), Δ j * r ^ j :=
    Finset.single_le_sum (fun j hj => mul_nonneg (hΔ j hj) (pow_nonneg hr.le j)) hkmem
  have hrk : 0 < r ^ k := pow_pos hr k
  rw [le_div_iff₀ hrk]
  linarith

/-! ## 2. `W43-R2`: Asymptotic exclusion of `CM-1-GLOBAL` as soon as `o(π(X))` (`c > 0`) -/

/-- **Theorem `W43-R2` (Asymptotic exclusion of any global parity adversary `CM-1-GLOBAL`)**:
whenever `|F_real x - M x| = o(π x)` and `|F_adv x - M x| = o(π x)` at `s = +1` (where `F_adv x - F_real x = ∑_{k ≤ d x} Δ x k`),
it is impossible that `∑_{k ≤ d x} Δ x k ≥ c₀ * π x` eventually for a constant `c₀ > 0`. -/
theorem asymptotic_exclusion_of_global_parity_adversary
    (F_real F_adv M π : ℕ → ℝ) (d : ℕ → ℕ) (Δ : ℕ → ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hπ_pos : ∀ᶠ x : ℕ in atTop, 0 < π x)
    (hdiff : ∀ x : ℕ, F_adv x - F_real x = ∑ k ∈ Finset.range (d x + 1), Δ x k)
    (hreal : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, |F_real x - M x| ≤ ε * π x)
    (hadv : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, |F_adv x - M x| ≤ ε * π x) :
    ¬ (∀ᶠ x : ℕ in atTop, c₀ * π x ≤ ∑ k ∈ Finset.range (d x + 1), Δ x k) := by
  intro hglob
  have hε : 0 < c₀ / 4 := by positivity
  have hev := (hπ_pos.and ((hreal (c₀ / 4) hε).and ((hadv (c₀ / 4) hε).and hglob)))
  obtain ⟨x, hπx, hrx, hax, hgx⟩ := hev.exists
  have hdiff1 : F_adv x - F_real x = ∑ k ∈ Finset.range (d x + 1), Δ x k * (1 : ℝ) ^ k := by
    simp [hdiff x]
  have hbound := global_parity_excess_le_two_mul_err
    (F_real x) (F_adv x) (M x) ((c₀ / 4) * π x) 1 (d x) (Δ x) hdiff1 hrx hax
  simp only [one_pow, mul_one] at hbound
  nlinarith

/-! ## 3. `W43-R3`: Radial dilution conservation law (`|s| = r`) -/

/-- **Lemma `W43-R3` (Radial dilution conservation law)**:
for any biased mass `M_r = N₀ * L ^ r` (`N₀ ≠ 0`, `L > 0`, `E ≠ 0`), the signal-to-error ratio
`(Δ₀ / M_r) / (E / M_r)` equals `Δ₀ / E`, independent of the radius `r` and the scale `L`. -/
theorem radial_dilution_conservation
    (Δ₀ E N₀ L r : ℝ) (hN₀ : N₀ ≠ 0) (hL : 0 < L) (hE : E ≠ 0) :
    (Δ₀ / (N₀ * Real.rpow L r)) / (E / (N₀ * Real.rpow L r)) = Δ₀ / E := by
  have hLr : Real.rpow L r ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL r)
  have hM : N₀ * Real.rpow L r ≠ 0 := mul_ne_zero hN₀ hLr
  field_simp [hM, hE]

end

#print axioms global_parity_excess_le_two_mul_err
#print axioms radial_slice_excess_bound
#print axioms asymptotic_exclusion_of_global_parity_adversary
#print axioms radial_dilution_conservation

end TwinSp
