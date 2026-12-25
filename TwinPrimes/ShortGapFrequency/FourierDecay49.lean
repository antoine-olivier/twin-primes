import TwinPrimes.ShortGapFrequency.Completion49
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier L1 Cost from Quadratic Pointwise Decay

Extracts the Fourier L1 cost from pointwise quadratic decay, including the
zero mode, and specializes `completion49` to `corrected49`.

@domain ShortGapFrequency
@role fourier-decay-bound
@status conditional
@requires Completion49
@provides QuadraticDecay, fourier_cost, corrected49
@combines-with Completion49
-/
noncomputable section
namespace C47
open Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1300000

def QuadraticDecay (u K : ℝ) (a : ℤ → ℂ) : Prop :=
  ∀ j : ℤ, ‖a j‖ ≤ K * u / (1 + (j.natAbs : ℝ) * u)^2

theorem fourier_cost (u K : ℝ) (hu : 0 ≤ u) (hk : 0 ≤ K) (a : ℤ → ℂ)
    (env : QuadraticDecay u K a) :
    Summable (fun j => ‖a j‖) ∧ (∑' j, ‖a j‖) ≤ 2*K * (1 + u) := by
  let f (n : ℕ) := K / (1 + (n:ℝ) * u)
  have tailbound (x : ℕ → ℤ) (hx : ∀ i, (x i).natAbs = i+1) (N : ℕ) :
      ∑ i ∈ range N, ‖a (x i)‖ ≤ K := by
    calc
      _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
        apply sum_le_sum
        intro i _
        refine (env (x i)).trans ?_
        rw [hx, Nat.cast_add, Nat.cast_one]
        unfold f
        rw [Nat.cast_add, Nat.cast_one]
        have hp : (0:ℝ) < 1 + (i:ℝ)*u := by positivity
        have hq : (0:ℝ) < 1 + ((i:ℝ)+1)*u := by positivity
        calc
          _ ≤ K*u / ((1 + (i:ℝ)*u) * (1 + ((i:ℝ)+1)*u)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            rw [sq]
            exact mul_le_mul_of_nonneg_right (by linarith) hq.le
          _ = _ := by field_simp; ring
      _ = f 0 - f N := sum_range_sub' f N
      _ ≤ K := by
        have h0 : f 0 = K := by simp [f]
        rw [h0]
        exact sub_le_self _ (by unfold f; positivity)
  have neg := tailbound (fun n => -((n:ℤ)+1)) (by intro i; omega)
  have pos := tailbound (fun n => ((n+1:ℕ):ℤ)) (by intro i; omega)
  have h0 : ‖a 0‖ ≤ K*u := by simpa using env 0
  have hp (N : ℕ) : ∑ i ∈ range N, ‖a (i:ℤ)‖ ≤ K + K*u := by
    cases N with
    | zero => simp only [range_zero, sum_empty]; positivity
    | succ n =>
      rw [sum_range_succ']
      simpa only [Nat.cast_zero] using add_le_add (pos n) h0
  have sp := summable_of_sum_range_le (fun n => norm_nonneg _) hp
  have sn := summable_of_sum_range_le (fun n => norm_nonneg _) neg
  have h := HasSum.of_nat_of_neg_add_one (f := fun j => ‖a j‖) sp.hasSum sn.hasSum
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  refine (add_le_add (Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) hp)
    (Real.tsum_le_of_sum_range_le (fun n => norm_nonneg _) neg)).trans ?_
  nlinarith [mul_nonneg hk hu]

theorem corrected49 (s g m₁ m₂ t₁ t₂ : ℕ) (hs : s.Coprime g)
    {L : ℕ} (hL : L = modulus s g t₁ t₂) (hsq : Squarefree L) (hn : 0 < L)
    (C H K : ℝ) (hh : 0 ≤ H) (hk : 0 ≤ K) (a : ℤ → ℂ) (w : ℤ → ℕ → ℂ) (U : ℂ)
    (poisson : HasSum (fun j => a j * ∏ p ∈ L.primeFactors, w j p) U)
    (env : QuadraticDecay (H / (L:ℝ)) K a)
    (localEstimates : ∀ j, primeEstimates L (s*g) (diff m₁ m₂ t₁ t₂) C (w j)) :
    ‖U‖ ≤ 2*K * (1 + H / (L:ℝ)) * traceBound L (loss s g m₁ m₂ t₁ t₂) C := by
  obtain ⟨ha, hb⟩ := fourier_cost _ _ (by positivity) hk a env
  exact completion49 s g m₁ m₂ t₁ t₂ hs hL hsq hn C H (2*K) a w U poisson ha hb localEstimates

end C47

#print axioms C47.fourier_cost
#print axioms C47.corrected49
