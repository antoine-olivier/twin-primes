import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Signed odd correlation

Finite identity from `twin-sign-and-six.md`. The strict lower bound in
the extraction criterion is a hypothesis, with no asymptotic estimate.

@domain ParityBarriers
@role signed-odd-correlation-identity
@status proved
@requires none
@provides bracket, g, oddBlock, signed_identity, exists_pair_of_strict, primeIndicator, exists_twins_of_strict
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.OddCorrelation

noncomputable section

variable {α : Type*}

/-- Sum both orientations of each listed pair, normalized by twice B. -/
def bracket (E : Finset (α × α)) (B : ℝ) (f h : α → ℝ) : ℝ :=
  ∑ e ∈ E, (f e.1 * h e.2 + h e.1 * f e.2) / (2 * B)

def g (P T W : α → ℝ) (x : α) : ℝ := P x - W x - T x

def oddBlock (P T W : α → ℝ) (x : α) : ℝ := P x - W x + T x

/-- The mixed terms involving T cancel on each individual pair. -/
theorem signed_identity (E : Finset (α × α)) (B : ℝ) (P T W : α → ℝ) :
    bracket E B (g P T W) (oddBlock P T W) =
      bracket E B P P - bracket E B T T + bracket E B W W - 2 * bracket E B P W := by
  unfold bracket g oddBlock
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  ring

/-- An excess over the correction forces a pair in the support of P. -/
theorem exists_pair_of_strict {E : Finset (α × α)} {B : ℝ} {P T W : α → ℝ}
    (hB : 0 < B) (hT : ∀ x, 0 ≤ T x)
    (h : bracket E B W W - 2 * bracket E B P W <
      bracket E B (g P T W) (oddBlock P T W)) :
    ∃ e ∈ E, P e.1 ≠ 0 ∧ P e.2 ≠ 0 := by
  have hTT : 0 ≤ bracket E B T T := by
    refine Finset.sum_nonneg ?_
    intro e _
    have ht := mul_nonneg (hT e.1) (hT e.2)
    exact div_nonneg (add_nonneg ht ht) (mul_nonneg zero_le_two hB.le)
  by_contra hn
  have hPP : bracket E B P P = 0 := by
    refine Finset.sum_eq_zero ?_
    intro e he
    by_cases h₁ : P e.1 = 0
    · simp [h₁]
    · have h₂ : P e.2 = 0 := by
        by_contra h₂
        exact hn ⟨e, he, h₁, h₂⟩
      simp [h₂]
  rw [signed_identity, hPP] at h
  have hle : 0 - bracket E B T T + bracket E B W W ≤ bracket E B W W :=
    add_le_of_nonpos_left (sub_nonpos.mpr hTT)
  exact (not_lt_of_ge (sub_le_sub hle le_rfl)) h

open scoped Classical in
def primeIndicator (n : ℕ) : ℝ := if Nat.Prime n then 1 else 0

/-- Specialization to sets of pairs separated by two. -/
theorem exists_twins_of_strict {E : Finset (ℕ × ℕ)} {B : ℝ} {T W : ℕ → ℝ}
    (hgap : ∀ e ∈ E, e.2 = e.1 + 2) (hB : 0 < B) (hT : ∀ x, 0 ≤ T x)
    (h : bracket E B W W - 2 * bracket E B primeIndicator W <
      bracket E B (g primeIndicator T W) (oddBlock primeIndicator T W)) :
    ∃ n, (n, n + 2) ∈ E ∧ Nat.Prime n ∧ Nat.Prime (n + 2) := by
  obtain ⟨⟨n, m⟩, he, hn, hm⟩ := exists_pair_of_strict hB hT h
  have hmn : m = n + 2 := hgap _ he
  subst m
  exact ⟨n, he, by simpa [primeIndicator] using hn, by simpa [primeIndicator] using hm⟩

#print axioms signed_identity
#print axioms exists_pair_of_strict
#print axioms exists_twins_of_strict

end

end TwinPrimes.ParityBarriers.OddCorrelation
