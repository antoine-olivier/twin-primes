import TwinPrimes.ShortGapFrequency.SieveEuler

/-!
# Sieve Spike Divisor Expansion

Expands the multiplicative spike `spike P d` over divisors (`spike_expand`) and bounds its average `average_spike` across `all49 h`.

@domain ShortGapFrequency
@role sieve-spike-divisor-expansion
@status proved
@requires SieveEuler
@provides spike, charge, envelope, spike_ge, charge_nonneg, charge_le, total_price, spike_expand
@combines-with SievePenalty, SieveEuler, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def spike (P : NS) (d : ℕ) := ∏ p ∈ P, if p ∣ d then invFac p else 1
def charge (k p : ℕ) : ℝ := invFac p ^ k - 1
def envelope (k : ℕ) := (3:ℝ)^k

lemma spike_ge (P : NS) (hp : Primes P) (d : ℕ) : 1 ≤ spike P d :=
  by
    unfold spike
    have hu : (∏ _p ∈ P, (1:ℝ)) ≤ ∏ p ∈ P, if p ∣ d then invFac p else 1 :=
      prod_le_prod (fun _ _ => zero_le_one) (fun p h => by split; exact inv_ge (hp p h); exact le_rfl)
    simpa using hu

lemma charge_nonneg {p : ℕ} (hp : Nat.Prime p) (k : ℕ) : 0 ≤ charge k p :=
  sub_nonneg.mpr (one_le_pow₀ (inv_ge hp))

lemma charge_le {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    charge k p / p ≤ envelope k * (1 / ((p:ℝ)-1) - 1 / (p:ℝ)) := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : invFac p ≤ 2 := (div_le_iff₀ hp1).mpr (by linarith)
  have he : invFac p * ((p:ℝ)-1) = p := div_mul_cancel₀ _ hp1.ne'
  have hb : (invFac p ^ k - 1) * ((p:ℝ)-1) ≤ (3:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hn := mul_le_mul_of_nonneg_right h2
        (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (inv_ge hp) : 1 ≤ invFac p ^ k)) hp1.le)
      rw [pow_succ,pow_succ]
      nlinarith only [ih,he,hn,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=k)]
  unfold charge envelope
  field_simp
  linarith only [hb]

lemma total_price (Y k : ℕ) :
    ∑ p ∈ primesTo Y, charge k p / (p:ℝ) ≤ envelope k := by
  have he : 0 ≤ envelope k := by unfold envelope; positivity
  let f (i : ℕ) := 1 / ((i:ℝ)+1)
  have hf (i : ℕ) : 0 ≤ f i - f (i+1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith
  let S := (primesTo Y).image (fun p => p-2)
  have hs : S ⊆ range Y := by
    refine image_subset_iff.mpr fun p hp => mem_range.mpr ?_
    have h := pt_le hp
    have := (pt_prime Y p hp).two_le
    omega
  have inj : Set.InjOn (fun p : ℕ => p-2) (primesTo Y : Set ℕ) := by
    intro p hp q hq e
    have := (pt_prime Y p hp).two_le
    have := (pt_prime Y q hq).two_le
    dsimp at e; omega
  calc
    _ ≤ envelope k * ∑ i ∈ S, (f i - f (i+1)) := by
      unfold S
      rw [sum_image inj, mul_sum]
      refine sum_le_sum fun p h => ?_
      have hp := pt_prime Y p h
      rw [show f (p-2) = 1 / ((p:ℝ)-1) by
            unfold f; rw [Nat.cast_sub hp.two_le]; push_cast; ring,
          show f (p-2+1) = 1 / (p:ℝ) by
            unfold f; rw [Nat.cast_add,Nat.cast_sub hp.two_le]; push_cast; ring]
      exact charge_le hp k
    _ ≤ envelope k * ∑ i ∈ range Y, (f i - f (i+1)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i)) he
    _ ≤ _ := by
      rw [sum_range_sub']
      exact mul_le_of_le_one_right he (by simp [f]; positivity)

lemma spike_expand (Y k d : ℕ) :
    spike (primesTo Y) d ^ k =
      ∑ S ∈ (primesTo Y).powerset, if size S ∣ d then ∏ p ∈ S, charge k p else 0 := by
  let c (p : ℕ) := if p ∣ d then charge k p else 0
  have he : spike (primesTo Y) d ^ k = ∏ p ∈ primesTo Y, (1 + c p) := by
    rw [spike, ← prod_pow]
    refine prod_congr rfl fun p _ => ?_
    unfold c charge
    split_ifs <;> simp
  rw [he, prod_one_add]
  refine sum_congr rfl fun S hs => ?_
  split_ifs with hd
  · exact prod_congr rfl fun p hp => ite_eq_left (dvd_trans (dvd_prod_of_mem _ hp) hd)
  · have hh : ∃ p ∈ S, ¬p ∣ d := by
      by_contra! h
      by_cases h0 : d = 0
      · exact hd (by rw [h0]; exact dvd_zero _)
      have hsub : S ⊆ d.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
        ⟨pt_prime Y p (mem_powerset.mp hs hp),h p hp,h0⟩
      exact hd (dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd d))
    obtain ⟨p,hp,hn⟩ := hh
    exact prod_eq_zero hp (by simp [c,hn])

theorem average_spike (Y k h : ℕ) :
    ∑ d ∈ Icc 1 h, spike (primesTo Y) d ^ k ≤ (h:ℝ) * Real.exp (envelope k) := by
  simp_rw [spike_expand]
  rw [sum_comm]
  calc
    _ ≤ (h:ℝ) * ∏ p ∈ primesTo Y, (1 + charge k p / (p:ℝ)) := by
      rw [prod_one_add, mul_sum]
      refine sum_le_sum fun S hs => ?_
      have pp : Primes S := fun p hp => pt_prime Y p (mem_powerset.mp hs hp)
      rw [← sum_filter, sum_const, multi_card (size_pos pp), nsmul_eq_mul, prod_div_distrib,
        ← Nat.cast_prod]
      exact (mul_le_mul_of_nonneg_right (div_real (size_pos pp) h)
        (prod_nonneg fun p hp => charge_nonneg (pp p hp) k)).trans_eq (by unfold size; ring)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine le_trans ?_ (Real.exp_le_exp.mpr (total_price Y k))
      rw [Real.exp_sum]
      exact prod_le_prod (fun p hp => add_nonneg zero_le_one
        (div_nonneg (charge_nonneg (pt_prime Y p hp) k) (Nat.cast_nonneg _)))
        (fun p hp => by rw [add_comm]; exact Real.add_one_le_exp _)
end C47.Sieve

#print axioms C47.Sieve.average_spike
