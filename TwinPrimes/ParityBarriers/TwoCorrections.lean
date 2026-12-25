import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Exact finite moments after two corrections

Sections 5 and 6 of the weight lift. A real test on a prime line may be any
function supported there, including a residue class restricted to that line.
The three moment equations are hypotheses. No solvability or size estimate
for their solutions is assumed in the pointwise identities.

@domain ParityBarriers
@role two-correction-moment-identities
@status proved
@requires none
@provides initial, primeStep, corrected, defect, first_line, second_line, pair_zero, initial_pair_zero
@combines-with ParityChenContract, ParityChenTarget
-/

namespace TwinPrimes.ParityBarriers.TwoCorrections

variable {α : Type*}

def initial (H₁ H₂ : α → ℝ) (n : α) : ℝ :=
  1 - H₁ n * H₂ n

def primeStep (w₀ G₁ G₂ R₁ R₂ : α → ℝ) (n : α) : ℝ :=
  w₀ n + (1 - G₁ n) * G₂ n * R₁ n + (1 - G₂ n) * G₁ n * R₂ n

def corrected (w₀ G₁ G₂ R₁ R₂ V : α → ℝ) (n : α) : ℝ :=
  primeStep w₀ G₁ G₂ R₁ R₂ n + G₁ n * G₂ n * V n

def defect (I : Finset α) (w T : α → ℝ) : ℝ :=
  ∑ n ∈ I, (w n - 1) * T n

variable (w₀ G₁ G₂ R₁ R₂ V : α → ℝ)

theorem first_line (n : α) (h : G₁ n = 0) :
    corrected w₀ G₁ G₂ R₁ R₂ V n = w₀ n + G₂ n * R₁ n := by
  simp [corrected, primeStep, h]

theorem second_line (n : α) (h : G₂ n = 0) :
    corrected w₀ G₁ G₂ R₁ R₂ V n = w₀ n + G₁ n * R₂ n := by
  simp [corrected, primeStep, h]

theorem pair_zero (n : α) (h₀ : w₀ n = 0) (h₁ : G₁ n = 0) (h₂ : G₂ n = 0) :
    corrected w₀ G₁ G₂ R₁ R₂ V n = 0 := by
  rw [first_line w₀ G₁ G₂ R₁ R₂ V n h₁, h₀, h₂, zero_mul, add_zero]

theorem initial_pair_zero (H₁ H₂ : α → ℝ) (n : α) (h₁ : H₁ n = 1) (h₂ : H₂ n = 1) :
    initial H₁ H₂ n = 0 := by
  simp [initial, h₁, h₂]

/-- It suffices to know the change in weight on the support of the test. -/
theorem lift_moment (I : Finset α) (u w d T : α → ℝ)
    (step : ∀ n ∈ I, T n ≠ 0 → w n = u n + d n)
    (eqn : (∑ n ∈ I, d n * T n) = -defect I u T) :
    (∑ n ∈ I, w n * T n) = ∑ n ∈ I, T n := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc
    _ = defect I u T + ∑ n ∈ I, d n * T n := by
      unfold defect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro n hn
      by_cases ht : T n = 0
      · simp [ht]
      rw [step n hn ht, add_mul, sub_mul, one_mul, add_sub_right_comm]
    _ = 0 := by rw [eqn, add_neg_cancel]

/-- The two prime equations use the original defect. The starting-point
equation uses the defect left after both prime corrections. -/
theorem exact_moments (I : Finset α) (P₁ P₂ : α → Prop) (T₁ T₂ T₀ : α → ℝ)
    (g₁ : ∀ n ∈ I, P₁ n → G₁ n = 0) (g₂ : ∀ n ∈ I, P₂ n → G₂ n = 0)
    (s₁ : ∀ n ∈ I, T₁ n ≠ 0 → P₁ n) (s₂ : ∀ n ∈ I, T₂ n ≠ 0 → P₂ n)
    (e₁ : (∑ n ∈ I, G₂ n * R₁ n * T₁ n) = -defect I w₀ T₁)
    (e₂ : (∑ n ∈ I, G₁ n * R₂ n * T₂ n) = -defect I w₀ T₂)
    (e₀ : (∑ n ∈ I, G₁ n * G₂ n * V n * T₀ n) =
      -defect I (primeStep w₀ G₁ G₂ R₁ R₂) T₀) :
    let w := corrected w₀ G₁ G₂ R₁ R₂ V
    (∑ n ∈ I, w n * T₁ n) = (∑ n ∈ I, T₁ n) ∧
    (∑ n ∈ I, w n * T₂ n) = (∑ n ∈ I, T₂ n) ∧
    (∑ n ∈ I, w n * T₀ n) = ∑ n ∈ I, T₀ n := by
  let w := corrected w₀ G₁ G₂ R₁ R₂ V
  refine ⟨lift_moment I w₀ w (fun n => G₂ n * R₁ n) T₁ ?_ e₁,
    lift_moment I w₀ w (fun n => G₁ n * R₂ n) T₂ ?_ e₂,
    lift_moment I (primeStep w₀ G₁ G₂ R₁ R₂) w (fun n => G₁ n * G₂ n * V n)
      T₀ (fun _ _ _ => rfl) e₀⟩
  · intro n hn ht
    exact first_line w₀ G₁ G₂ R₁ R₂ V n (g₁ n hn (s₁ n hn ht))
  · intro n hn ht
    exact second_line w₀ G₁ G₂ R₁ R₂ V n (g₂ n hn (s₂ n hn ht))

#print axioms initial_pair_zero
#print axioms pair_zero
#print axioms exact_moments

end TwinPrimes.ParityBarriers.TwoCorrections
