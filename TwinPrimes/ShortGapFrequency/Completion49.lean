import TwinPrimes.ShortGapFrequency.AnalyticBridge47
import Mathlib.Analysis.Complex.Basic

/-!
# Conditional Completion Identity and Trace Bound `(49')`

A conditional form of (49'). The completion identity, the bound for the
Fourier coefficients, and the prime trace estimates are explicit inputs.

@domain ShortGapFrequency
@role conditional-completion
@status conditional
@requires AnalyticBridge47
@provides modulus, loss, traceBound, primeEstimates, exact_loss, complete_trace, completion49
@combines-with AnalyticBridge47, FourierDecay49
-/
noncomputable section
namespace C47
open Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1600000

def modulus (s g t₁ t₂ : ℕ) := s*g*(t₁*t₂)

def loss (s g m₁ m₂ t₁ t₂ : ℕ) : ℕ :=
  Nat.gcd (diff m₁ m₂ (g*t₁) (g*t₂)) s * Nat.gcd (diff m₁ m₂ t₁ t₂) g

def traceBound (L d : ℕ) (C : ℝ) :=
  Real.sqrt (C^L.primeFactors.card * (L:ℝ) * (d:ℝ))

def primeEstimates (L u E : ℕ) (C : ℝ) (w : ℕ → ℂ) : Prop :=
  ∀ p ∈ L.primeFactors, ‖w p‖^2 ≤
    C * p * (if p ∣ E ∧ p ∣ u then (p:ℝ) else 1)

theorem exact_loss (s g m₁ m₂ t₁ t₂ : ℕ) (hs : s.Coprime g) :
    Nat.gcd (diff m₁ m₂ t₁ t₂) (s*g) = loss s g m₁ m₂ t₁ t₂ := by
  have hd : diff m₁ m₂ (g*t₁) (g*t₂) = g^3 * diff m₁ m₂ t₁ t₂ := by
    unfold diff
    rw [← Nat.dist_mul_left]
    congr 1 <;> ring
  unfold loss
  rw [hd, (hs.symm.pow_left 3).gcd_mul_left_cancel, hs.gcd_mul]

theorem complete_trace (s g m₁ m₂ t₁ t₂ : ℕ) (hs : s.Coprime g)
    {L : ℕ} (hL : L = modulus s g t₁ t₂) (hsq : Squarefree L) (hn : 0 < L)
    (C : ℝ) (w : ℕ → ℂ) (hw : primeEstimates L (s*g) (diff m₁ m₂ t₁ t₂) C w) :
    ‖∏ p ∈ L.primeFactors, w p‖ ≤ traceBound L (loss s g m₁ m₂ t₁ t₂) C := by
  let E := diff m₁ m₂ t₁ t₂
  let d := Nat.gcd E (s*g)
  have hd : d ∣ L := by
    rw [hL, modulus]
    exact dvd_trans (Nat.gcd_dvd_right E (s*g)) (dvd_mul_right _ _)
  have he : d = loss s g m₁ m₂ t₁ t₂ := exact_loss _ _ _ _ _ _ hs
  have hf : L.primeFactors.filter (fun p => p ∣ E ∧ p ∣ s*g) = d.primeFactors := by
    ext p
    have nd : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
    simp only [mem_filter, Nat.mem_primeFactors, hn.ne', nd, ne_eq, not_false_eq_true,
      and_true]
    constructor
    · exact fun h => ⟨h.1.1, Nat.dvd_gcd h.2.1 h.2.2⟩
    · exact fun h => ⟨⟨h.1, dvd_trans h.2 hd⟩, Nat.dvd_gcd_iff.mp h.2⟩
  apply Real.le_sqrt_of_sq_le
  rw [norm_prod, ← Finset.prod_pow]
  refine (Finset.prod_le_prod (fun p _ => sq_nonneg ‖w p‖) hw).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_const,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq,
    ← Finset.prod_filter, hf, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd), he]

theorem completion49 (s g m₁ m₂ t₁ t₂ : ℕ) (hs : s.Coprime g)
    {L : ℕ} (hL : L = modulus s g t₁ t₂) (hsq : Squarefree L) (hn : 0 < L)
    (C H K : ℝ) (a : ℤ → ℂ) (w : ℤ → ℕ → ℂ) (U : ℂ)
    (poisson : HasSum (fun j => a j * ∏ p ∈ L.primeFactors, w j p) U)
    (summable : Summable (fun j => ‖a j‖))
    (decay : (∑' j, ‖a j‖) ≤ K * (1 + H / (L:ℝ)))
    (localEstimates : ∀ j, primeEstimates L (s*g) (diff m₁ m₂ t₁ t₂) C (w j)) :
    ‖U‖ ≤ K * (1 + H / (L:ℝ)) * traceBound L (loss s g m₁ m₂ t₁ t₂) C := by
  let T := traceBound L (loss s g m₁ m₂ t₁ t₂) C
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  refine le_trans (poisson.norm_le_of_bounded (summable.hasSum.mul_right T) ?_)
    (mul_le_mul_of_nonneg_right decay ht)
  intro j
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (complete_trace s g m₁ m₂ t₁ t₂ hs hL hsq hn C (w j) (localEstimates j))
    (norm_nonneg _)

end C47

#print axioms C47.exact_loss
#print axioms C47.complete_trace
#print axioms C47.completion49
