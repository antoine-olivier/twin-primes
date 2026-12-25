import TwinPrimes.ShortGapFrequency.SieveSpike
import TwinPrimes.ShortGapFrequency.SieveMass

/-!
# Sieve Penalty and Bernoulli Majorization

Defines the tuple collision penalty (`penalty`, `cost`) and compares `invFac p ^ 49 ≤ 1 + odds p` (`bernoulli49`, `log_to_mass`).

@domain ShortGapFrequency
@role sieve-penalty-bernoulli-bound
@status proved
@requires SieveSpike, SieveMass
@provides usable, small, penalty, cost, power, prod_ge, prod_one_term, small_ge
@combines-with SieveEdge, SieveRange, SieveSpike, SieveMass, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def usable (Y : ℕ) (H : NS) := (primesTo Y).filter fun p => 98 ≤ p ∧ good H p
def small := ∏ p ∈ primesTo 98, invFac p
def penalty (Y : ℕ) (H : NS) := ∏ p ∈ primesTo Y, if good H p then 1 else invFac p
def cost (Y : ℕ) (H : NS) := penalty Y H ^ 49
def power : ℕ := 2401*49

lemma prod_ge {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) hf
lemma prod_one_term {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i)
    {i : α} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  classical
  rw [← mul_prod_erase _ _ hi]
  exact le_mul_of_one_le_right (zero_le_one.trans (hf i hi))
    (prod_ge _ _ (fun j hj => hf j (mem_of_mem_erase hj)))

lemma small_ge : 1 ≤ small := prod_ge _ _ (fun p h => inv_ge (pt_prime 98 p h))
lemma penalty_ge (Y : ℕ) (H : NS) : 1 ≤ penalty Y H :=
  prod_ge _ _ fun p h => by split; exact le_rfl; exact inv_ge (pt_prime Y p h)
lemma cost_ge (Y : ℕ) (H : NS) : 1 ≤ cost Y H := one_le_pow₀ (penalty_ge Y H)

lemma bernoulli49 (p : ℕ) (hh : 98 ≤ p) : invFac p ^ 49 ≤ 1 + odds p := by
  have hp : (98:ℝ) ≤ p := by exact_mod_cast hh
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have h2 : (0:ℝ) < (p:ℝ) - 49 := by linarith
  have h3 : -2 ≤ -(1 / (p:ℝ)) := by
    have := (div_le_iff₀ h0).mpr (show (1:ℝ) ≤ 2*p by linarith)
    linarith
  have be := one_add_mul_le_pow h3 49
  rw [show 1 + -(1 / (p:ℝ)) = ((p:ℝ)-1)/p by field_simp; ring,
    show 1 + ((49:ℕ):ℝ) * -(1 / (p:ℝ)) = ((p:ℝ)-49)/p by push_cast; field_simp; ring] at be
  have hb := one_div_le_one_div_of_le (by positivity) be
  rw [one_div, ← inv_pow, inv_div, one_div, inv_div] at hb
  exact hb.trans_eq (by unfold odds; field_simp; ring)

lemma log_to_mass {Y : ℕ} (hy : 2 ≤ Y) (H : NS) :
    Real.log Y ^ 49 ≤ (small^49 * cost Y H) * (2 * normSum odds (usable Y H) (Y^392)) := by
  let P := primesTo Y
  let F (p : ℕ) := if p < 98 then invFac p else 1
  let B (p : ℕ) := if good H p then 1 else invFac p
  let G (p : ℕ) := if 98 ≤ p ∧ good H p then invFac p else 1
  have ho (p : ℕ) (hp : p ∈ P) : 1 ≤ invFac p := inv_ge (pt_prime Y p hp)
  have f1 (p : ℕ) (hp : p ∈ P) : 1 ≤ F p := by unfold F; split; exact ho _ hp; exact le_rfl
  have b1 (p : ℕ) (hp : p ∈ P) : 1 ≤ B p := by unfold B; split; exact le_rfl; exact ho _ hp
  have g1 (p : ℕ) (hp : p ∈ P) : 1 ≤ G p := by unfold G; split; exact ho _ hp; exact le_rfl
  have fs : ∏ p ∈ P, F p ≤ small := by
    unfold F small
    rw [← prod_filter]
    have sub : P.filter (· < 98) ⊆ primesTo 98 :=
      fun p hp => pt_mem (pt_prime Y p (mem_filter.mp hp).1) (mem_filter.mp hp).2.le
    rw [← prod_sdiff sub (f:=invFac)]
    exact le_mul_of_one_le_left (zero_le_one.trans (prod_ge _ _ fun p h => inv_ge
      (pt_prime 98 p (sub h)))) (prod_ge _ _ fun p h => inv_ge (pt_prime 98 p (mem_sdiff.mp h).1))
  have ge : (∏ p ∈ P, G p)^49 ≤ euler (usable Y H) := by
    unfold G euler usable
    rw [← prod_filter, ← prod_pow]
    exact prod_le_prod (fun p h => pow_nonneg (zero_le_one.trans (ho p (mem_filter.mp h).1)) _)
      (fun p h => bernoulli49 p (mem_filter.mp h).2.1)
  have hm : Real.log Y ≤ (small * penalty Y H) * ∏ p ∈ P, G p := by
    refine (euler_lower Y (by omega)).trans ?_
    calc
      _ ≤ ∏ p ∈ P, (F p * B p * G p) := by
        apply prod_le_prod (fun p h => zero_le_one.trans (ho p h))
        intro p h
        have h1 := ho p h
        by_cases hg : good H p <;> by_cases ht : 98 ≤ p <;>
          simp [F, B, G, hg, ht, show (p<98) ↔ ¬98 ≤ p from not_le.symm]
        exact le_mul_of_one_le_right (zero_le_one.trans h1) h1
      _ ≤ _ := by
        rw [prod_mul_distrib, prod_mul_distrib]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right fs (zero_le_one.trans (penalty_ge Y H)))
          (zero_le_one.trans (prod_ge P G g1))
  have hx := pow_le_pow_left₀ (Real.log_natCast_nonneg Y) hm 49
  rw [mul_pow,mul_pow] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (ge.trans (truncation hy
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2.1)))
      (mul_nonneg (pow_nonneg (zero_le_one.trans small_ge) _) (zero_le_one.trans (cost_ge Y H))))

end C47.Sieve

#print axioms C47.Sieve.cost_ge
#print axioms C47.Sieve.bernoulli49
#print axioms C47.Sieve.log_to_mass
