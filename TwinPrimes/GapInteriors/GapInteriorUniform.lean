import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Uniform Gap-Interior Bound — Formal Reduction (Theorem 7 of `gap-interiors.typ`)

Formal Lean 4 certification of the combinatorial and fourth-moment reduction
underlying Theorem 7 (`writing/gap-interiors.typ`, §10):
  `F_r(X) <= C * min (X / L) (r * log(2r) * X / L^2)` uniformly for all `r >= 1`.

Theorems proved (0 `sorry`, standard axioms only):
1. `markov_fourth_moment_card`: fourth-moment Markov bound on any finite set of starts.
2. `disagreement_fourth_moment_bound`: unified bound for both disagreement directions
   (`M n < r` when `mu > r`, and `r <= M n` when `mu < r`).
3. `dyadic_shell_geometric_sum`: exact geometric tail bound
   `sum_{j < J} (1/8)^j * w <= (8/7) * w` for the dyadic shells `2^j w <= |h - H| < 2^(j+1) w`.
4. `disjoint_large_gaps_card`: disjointness bound `|I| <= X / T` for giant gaps `g n >= T`.
5. `card_filter_le_add_disagreement`: comparison `|A| <= |B| + |A ∆ B|` on finite sets.
6. `uniform_nr_bound_three_regimes`: complete 3-regime + trivial-regime reduction
   yielding `F_r <= C * min (X / L) (R * X / L^2)` uniformly in `R > 0`.

@domain GapInteriors
@role reduction
@status verified
@requires Mathlib.Tactic, Mathlib.Algebra.BigOperators.Group.Finset.Basic
@provides markov_fourth_moment_card, disagreement_fourth_moment_bound, dyadic_shell_geometric_sum, disjoint_large_gaps_card, card_filter_le_add_disagreement, uniform_nr_bound_three_regimes
@combines-with TwinPrimes.Contracts.GapInteriorContract, TwinPrimes.GapInteriors.EmptyGridBlock, TwinPrimes.GapInteriors.PairStrictKernel
-/

namespace TwinPrimes.GapInteriors.GapInteriorUniform

open Finset

/-- Fourth-moment Markov bound on a finite set `I`: if every `n ∈ I` satisfying `P n`
has `δ ≤ |M n - μ|` with `0 < δ`, then `|I.filter P| ≤ (∑ n ∈ I, (M n - μ)^4) / δ^4`. -/
theorem markov_fourth_moment_card {ι : Type*} (I : Finset ι) (P : ι → Prop) [DecidablePred P]
    (M : ι → ℝ) (μ δ : ℝ) (hδ : 0 < δ)
    (hdev : ∀ n ∈ I, P n → δ ≤ |M n - μ|) :
    ((I.filter P).card : ℝ) ≤ (∑ n ∈ I, (M n - μ) ^ 4) / δ ^ 4 := by
  have hδ4 : 0 < δ ^ 4 := pow_pos hδ 4
  rw [le_div_iff₀ hδ4]
  have hpoint : ∀ n ∈ I, (if P n then (1 : ℝ) else 0) * δ ^ 4 ≤ (M n - μ) ^ 4 := by
    intro n hn
    by_cases hP : P n
    · simp only [hP, ↓reduceIte, one_mul]
      have h1 : δ ≤ |M n - μ| := hdev n hn hP
      have h4 : δ ^ 4 ≤ |M n - μ| ^ 4 :=
        pow_le_pow_left₀ (le_of_lt hδ) h1 4
      have habs4 : |M n - μ| ^ 4 = (M n - μ) ^ 4 := by
        have hsq : |M n - μ| ^ 2 = (M n - μ) ^ 2 := sq_abs (M n - μ)
        calc |M n - μ| ^ 4 = (|M n - μ| ^ 2) ^ 2 := by ring
          _ = ((M n - μ) ^ 2) ^ 2 := by rw [hsq]
          _ = (M n - μ) ^ 4 := by ring
      linarith
    · simp only [hP, ↓reduceIte, zero_mul]
      have hsq : 0 ≤ (M n - μ) ^ 2 := sq_nonneg (M n - μ)
      have h4 : (M n - μ) ^ 4 = ((M n - μ) ^ 2) ^ 2 := by ring
      rw [h4]
      exact sq_nonneg _
  calc ((I.filter P).card : ℝ) * δ ^ 4
      = (∑ n ∈ I, if P n then (1 : ℝ) else 0) * δ ^ 4 := by
        rw [Finset.sum_boole]
    _ = ∑ n ∈ I, (if P n then (1 : ℝ) else 0) * δ ^ 4 := by
        rw [Finset.sum_mul]
    _ ≤ ∑ n ∈ I, (M n - μ) ^ 4 := Finset.sum_le_sum hpoint

/-- Unified fourth-moment bound for both disagreement directions between `M n < r`
and `μ < r`:
- if `r < μ`, then `|I.filter (M n < r)| ≤ min |I| (M4 / |μ - r|^4)`;
- if `μ < r`, then `|I.filter (r ≤ M n)| ≤ min |I| (M4 / |μ - r|^4)`. -/
theorem disagreement_fourth_moment_bound {ι : Type*} (I : Finset ι)
    (M : ι → ℝ) (μ r : ℝ) (hne : μ ≠ r) :
    ((I.filter (fun n => (M n < r) ≠ (μ < r))).card : ℝ) ≤
      min (I.card : ℝ) ((∑ n ∈ I, (M n - μ) ^ 4) / |μ - r| ^ 4) := by
  apply le_min
  · exact_mod_cast Finset.card_filter_le I _
  · have hδ : 0 < |μ - r| := abs_pos.mpr (sub_ne_zero.mpr hne)
    apply markov_fourth_moment_card I (fun n => (M n < r) ≠ (μ < r)) M μ |μ - r| hδ
    intro n _ hdis
    by_cases hμr : μ < r
    · have hMn : ¬ (M n < r) := by
        intro hlt
        exact hdis (by simp [hlt, hμr])
      have hge : r ≤ M n := not_lt.mp hMn
      rw [abs_of_neg (sub_neg.mpr hμr), abs_of_nonneg (by linarith)]
      linarith
    · have hge : r ≤ μ := not_lt.mp hμr
      have hgt : r < μ := lt_of_le_of_ne hge (Ne.symm hne)
      have hMn : M n < r := by
        by_contra hnot
        exact hdis (by simp [hnot, hμr])
      rw [abs_of_pos (sub_pos.mpr hgt), abs_of_neg (by linarith)]
      linarith

/-- Geometric sum over dyadic shells `j = 0, ..., J - 1` with decay `2^(-3j) = (1/8)^j`:
the total contribution is bounded by `(8 / 7) * w`. -/
theorem dyadic_shell_geometric_sum (J : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    ∑ j ∈ Finset.range J, ((1 / 8 : ℝ) ^ j * w) ≤ (8 / 7 : ℝ) * w := by
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hw
  have hgeom : ∑ j ∈ Finset.range J, (1 / 8 : ℝ) ^ j =
      ((1 / 8 : ℝ) ^ J - 1) / ((1 / 8 : ℝ) - 1) := by
    exact geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1) J
  rw [hgeom]
  have hpow_nonneg : 0 ≤ (1 / 8 : ℝ) ^ J := by positivity
  have heq : ((1 / 8 : ℝ) ^ J - 1) / ((1 / 8 : ℝ) - 1) = (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ J) := by
    ring
  rw [heq]
  linarith

/-- Disjointness bound for giant gaps (Regime 3): if every `n ∈ I` has `T ≤ g n`
with `0 < T` and `∑ n ∈ I, g n ≤ X`, then `|I| ≤ X / T`. -/
theorem disjoint_large_gaps_card {ι : Type*} (I : Finset ι) (g : ι → ℝ) (T X : ℝ)
    (hT : 0 < T) (hg : ∀ n ∈ I, T ≤ g n) (hsum : ∑ n ∈ I, g n ≤ X) :
    (I.card : ℝ) ≤ X / T := by
  rw [le_div_iff₀ hT]
  calc (I.card : ℝ) * T
      = ∑ _n ∈ I, T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ I, g n := Finset.sum_le_sum hg
    _ ≤ X := hsum

/-- Symmetric comparison of two predicates on a finite set:
`|P.filter A| ≤ |P.filter B| + |P.filter (A ≠ B)|`. -/
theorem card_filter_le_add_disagreement {ι : Type*} (P : Finset ι)
    (A B : ι → Prop) [DecidablePred A] [DecidablePred B] :
    (P.filter A).card ≤ (P.filter B).card + (P.filter (fun n => A n ≠ B n)).card := by
  have hpoint : ∀ n ∈ P,
      (if A n then (1 : ℕ) else 0) ≤
      (if B n then 1 else 0) + (if A n ≠ B n then 1 else 0) := by
    intro n _
    by_cases hA : A n <;> by_cases hB : B n <;> simp [hA, hB]
  calc (P.filter A).card
      = ∑ n ∈ P, (if A n then 1 else 0) := by rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ n ∈ P, ((if B n then 1 else 0) + (if A n ≠ B n then 1 else 0)) :=
        Finset.sum_le_sum hpoint
    _ = (∑ n ∈ P, if B n then 1 else 0) + (∑ n ∈ P, if A n ≠ B n then 1 else 0) :=
        Finset.sum_add_distrib
    _ = (P.filter B).card + (P.filter (fun n => A n ≠ B n)).card := by
        rw [Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]

/-- Complete 3-regime + trivial-regime reduction for Theorem 7 (`gap-interiors.typ`, §10).
Given:
- `F_r ≤ C_pnt * X / L` (prime number theorem trivial bound),
- when `R < L`: `F_r ≤ N_small + N_mid + N_giant` with
  `N_small ≤ C1 * R * X / L^2` (Regime 1, `g_n < H_r`),
  `N_mid ≤ C2 * R * X / L^2` (Regime 2, 4th moment Markov on `H_r ≤ g_n ≤ L^4`),
  `N_giant ≤ C3 * X / L^4` (Regime 3, disjoint giant gaps `g_n > L^4`),
with `1 ≤ R` and `1 ≤ L`, then unconditionally for ALL `R ≥ 1`:
  `F_r ≤ max C_pnt (C1 + C2 + C3) * min (X / L) (R * X / L^2)`. -/
theorem uniform_nr_bound_three_regimes
    (X L R F_r N_small N_mid N_giant C_pnt C1 C2 C3 : ℝ)
    (hX : 0 < X) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hC3 : 0 ≤ C3)
    (h_triv : F_r ≤ C_pnt * (X / L))
    (h_split : R < L → F_r ≤ N_small + N_mid + N_giant)
    (h_reg1 : R < L → N_small ≤ C1 * R * X / L ^ 2)
    (h_reg2 : R < L → N_mid ≤ C2 * R * X / L ^ 2)
    (h_reg3 : R < L → N_giant ≤ C3 * X / L ^ 4) :
    F_r ≤ max C_pnt (C1 + C2 + C3) * min (X / L) (R * X / L ^ 2) := by
  set C := max C_pnt (C1 + C2 + C3) with hC_def
  have hC_ge_pnt : C_pnt ≤ C := le_max_left _ _
  have hC_ge_sum : C1 + C2 + C3 ≤ C := le_max_right _ _
  have hL_pos : 0 < L := by linarith
  have hXL_pos : 0 < X / L := div_pos hX hL_pos
  have hRXL2_pos : 0 < R * X / L ^ 2 := by positivity
  by_cases hRL : R < L
  · -- Non-trivial regime: R < L, so min(X/L, R*X/L^2) = R*X/L^2
    have hmin : min (X / L) (R * X / L ^ 2) = R * X / L ^ 2 := by
      apply min_eq_right
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hXL : 0 ≤ X * L := by positivity
      have hRL' : R ≤ L := le_of_lt hRL
      nlinarith
    rw [hmin]
    have hs := h_split hRL
    have h1 := h_reg1 hRL
    have h2 := h_reg2 hRL
    have h3 := h_reg3 hRL
    -- Since L >= 1 and R >= 1, X / L^4 <= R * X / L^2
    have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
    have hgiant_le : X / L ^ 4 ≤ R * X / L ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1_le_RL2 : 1 ≤ R * L ^ 2 := by nlinarith
      have hXL2 : 0 ≤ X * L ^ 2 := by positivity
      nlinarith
    have h3' : N_giant ≤ C3 * (R * X / L ^ 2) := by
      calc N_giant ≤ C3 * X / L ^ 4 := h3
        _ = C3 * (X / L ^ 4) := by ring
        _ ≤ C3 * (R * X / L ^ 2) := mul_le_mul_of_nonneg_left hgiant_le hC3
    have hsum : F_r ≤ (C1 + C2 + C3) * (R * X / L ^ 2) := by
      have h1' : N_small ≤ C1 * (R * X / L ^ 2) := by linarith [show C1 * R * X / L ^ 2 = C1 * (R * X / L ^ 2) by ring]
      have h2' : N_mid ≤ C2 * (R * X / L ^ 2) := by linarith [show C2 * R * X / L ^ 2 = C2 * (R * X / L ^ 2) by ring]
      linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right hC_ge_sum (le_of_lt hRXL2_pos))
  · -- Trivial regime: L <= R, so min(X/L, R*X/L^2) = X/L
    have hge : L ≤ R := not_lt.mp hRL
    have hmin : min (X / L) (R * X / L ^ 2) = X / L := by
      apply min_eq_left
      rw [div_le_div_iff₀ hL_pos (by positivity)]
      have hXL : 0 ≤ X * L := by positivity
      nlinarith
    rw [hmin]
    exact le_trans h_triv (mul_le_mul_of_nonneg_right hC_ge_pnt (le_of_lt hXL_pos))

#print axioms markov_fourth_moment_card
#print axioms disagreement_fourth_moment_bound
#print axioms dyadic_shell_geometric_sum
#print axioms disjoint_large_gaps_card
#print axioms card_filter_le_add_disagreement
#print axioms uniform_nr_bound_three_regimes

end TwinPrimes.GapInteriors.GapInteriorUniform
