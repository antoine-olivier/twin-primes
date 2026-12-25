import TwinPrimes.ShortGapFrequency.SievePeriod

/-!
# Sieve Euler Product and Harmonic Lower Bound

Bounds divisor logarithms (`log_budget`) and proves the Euler product harmonic lower bound `euler_lower` over primes up to `Y`.

@domain ShortGapFrequency
@role sieve-euler-harmonic-lower-bound
@status proved
@requires SievePeriod
@provides primesTo, pt_prime, pt_le, pt_mem, multiples, multi_card, div_real, div_lower
@combines-with SieveMass, SieveSpike, SievePeriod, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def primesTo (Y : ℕ) := (Icc 1 Y).filter Nat.Prime
lemma pt_prime (Y : ℕ) : Primes (primesTo Y) := fun _ h => (mem_filter.mp h).2
lemma pt_le {Y p : ℕ} (h : p ∈ primesTo Y) : p ≤ Y := (mem_Icc.mp (mem_filter.mp h).1).2
lemma pt_mem {Y p : ℕ} (hp : Nat.Prime p) (h : p ≤ Y) : p ∈ primesTo Y :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, h⟩,hp⟩

lemma multiples {d : ℕ} (hd : 0 < d) (Y : ℕ) :
    ((Icc 1 Y).filter (d ∣ ·)) = (Icc 1 (Y/d)).image (fun i => d*i) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨hn,hY⟩,i,rfl⟩
    exact ⟨i,⟨Nat.pos_of_mul_pos_left hn,(Nat.le_div_iff_mul_le hd).mpr
      (by rwa [Nat.mul_comm])⟩,rfl⟩
  · rintro ⟨i,⟨hi,hY⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos hd hi, by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hY⟩,
      dvd_mul_right _ _⟩

lemma multi_card {d : ℕ} (hd : 0 < d) (Y : ℕ) :
    ((Icc 1 Y).filter (d ∣ ·)).card = Y/d := by
  rw [multiples hd, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),
    Nat.card_Icc]
  exact Nat.add_sub_cancel _ _

lemma div_real {d : ℕ} (hd : 0 < d) (Y : ℕ) :
    ((Y/d:ℕ):ℝ) ≤ (Y:ℝ)/d :=
  (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self Y d)

lemma div_lower {p Y : ℕ} (hp : 0 < p) (hy : p ≤ Y) :
    (Y:ℝ)/p ≤ 2*((Y/p:ℕ):ℝ) := by
  have hp' : p ≤ p*(Y/p) := Nat.le_mul_of_pos_right _ (Nat.div_pos hy hp)
  have he := Nat.div_add_mod Y p
  have hr := Nat.mod_lt Y hp
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_assoc, mul_comm ((Y/p:ℕ):ℝ)]
  exact_mod_cast (show Y ≤ 2*(p*(Y/p)) by omega)

lemma log_divisors (P : NS) (hp : Primes P) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ P, (if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  rw [← sum_filter]
  let S := P.filter (· ∣ n)
  have hs : Primes S := fun p h => hp p (mem_filter.mp h).1
  have hd : size S ∣ n := by
    have e : S ⊆ n.primeFactors := fun p h =>
      Nat.mem_primeFactors.mpr ⟨hs p h,(mem_filter.mp h).2,hn.ne'⟩
    exact dvd_trans (prod_dvd_prod_of_subset _ _ _ e) (Nat.prod_primeFactors_dvd n)
  have pos := size_pos hs
  have key := Real.log_le_log (show (0:ℝ) < size S by positivity)
    (Nat.cast_le.mpr (Nat.le_of_dvd hn hd))
  rw [size, Nat.cast_prod, Real.log_prod (fun p h => by exact_mod_cast (hs p h).ne_zero)] at key
  exact key

theorem log_budget (Y : ℕ) (hy : 0 < Y) {P : NS} (hp : P ⊆ primesTo Y) :
    ∑ p ∈ P, Real.log p / (p:ℝ) ≤ 2 * Real.log Y := by
  have pp : Primes P := fun p h => pt_prime Y p (hp h)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Y by positivity)
  rw [mul_sum]
  calc
    _ ≤ 2 * ∑ p ∈ P, ∑ n ∈ Icc 1 Y, (if p ∣ n then Real.log p else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun p h => ?_
      rw [← sum_filter, sum_const, multi_card (pp p h).pos, nsmul_eq_mul]
      have ht := mul_le_mul_of_nonneg_right (div_lower (pp p h).pos (pt_le (hp h)))
        (Real.log_natCast_nonneg p)
      convert ht using 1 <;> ring
    _ ≤ 2 * ∑ _n ∈ Icc 1 Y, Real.log Y := by
      rw [sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
      exact (log_divisors P pp hn1).trans (Real.log_le_log (by exact_mod_cast (show 0<n from hn1))
        (by exact_mod_cast hn2))
    _ = _ := by rw [sum_const,Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul]; ring

def avoid (P : NS) (Y : ℕ) := (Icc 1 Y).filter (fun n => ∀ p ∈ P, ¬p ∣ n)
def harm (P : NS) (Y : ℕ) := ∑ n ∈ avoid P Y, (n:ℝ)⁻¹
def invFac (p : ℕ) : ℝ := (p:ℝ) / ((p:ℝ) - 1)

lemma inv_ge {p : ℕ} (hp : Nat.Prime p) : 1 ≤ invFac p := by
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold invFac
  exact (one_le_div (by linarith)).mpr (by linarith)

lemma harm_step (P : NS) (Y : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    harm P Y ≤ invFac p * harm (insert p P) Y := by
  let A := (avoid P Y).filter (p ∣ ·)
  have he : (avoid P Y).filter (fun n => ¬p ∣ n) = avoid (insert p P) Y := by
    ext n
    simp [avoid]
    tauto
  have hf : harm P Y = (∑ n ∈ A, (n:ℝ)⁻¹) + harm (insert p P) Y := by
    unfold harm
    rw [← he]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have sub : A ⊆ (avoid P Y).image (fun n => p*n) := by
    intro n hn
    obtain ⟨hb,t,rfl⟩ := mem_filter.mp hn
    obtain ⟨hh,hq⟩ := mem_filter.mp hb
    obtain ⟨ht,hy⟩ := mem_Icc.mp hh
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left ht,(Nat.le_mul_of_pos_left t hp.pos).trans hy⟩,
      fun q hq' hd => hq q hq' (dvd_mul_of_dvd_right hd _)⟩,rfl⟩
  have hb : ∑ n ∈ A, (n:ℝ)⁻¹ ≤ (p:ℝ)⁻¹ * harm P Y := by
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans_eq ?_
    rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h), harm, mul_sum]
    exact sum_congr rfl fun n _ => by rw [Nat.cast_mul,mul_inv]
  have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  rw [invFac, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  rw [← div_eq_inv_mul, le_div_iff₀ hp0] at hb
  nlinarith only [hb,congrArg (fun x : ℝ => x * p) hf]

lemma harm_bound (P : NS) (Y : ℕ) (hp : Primes P) :
    harm ∅ Y ≤ (∏ p ∈ P, invFac p) * harm P Y := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
    have pp : Primes P := fun q hq => hp q (mem_insert_of_mem hq)
    refine (ih pp).trans ?_
    rw [prod_insert h, mul_comm (invFac p), mul_assoc]
    exact mul_le_mul_of_nonneg_left (harm_step P Y (hp p (mem_insert_self _ _)))
      (prod_nonneg fun q hq => zero_le_one.trans (inv_ge (pp q hq)))

theorem euler_lower (Y : ℕ) (hy : 0 < Y) :
    Real.log Y ≤ ∏ p ∈ primesTo Y, invFac p := by
  have he : avoid (primesTo Y) Y = {1} := by
    ext n
    simp only [avoid, mem_filter,mem_Icc,mem_singleton]
    constructor
    · rintro ⟨⟨hn,hY⟩,h⟩
      by_contra e
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd e
      exact h p (pt_mem hp ((Nat.le_of_dvd hn hd).trans hY)) hd
    · rintro rfl
      exact ⟨⟨le_rfl,hy⟩,fun p h => (pt_prime Y p h).not_dvd_one⟩
  have hh := harm_bound _ Y (pt_prime Y)
  rw [show harm (primesTo Y) Y = 1 by simp [harm,he], mul_one] at hh
  refine le_trans ?_ hh
  have h := log_le_harmonic_floor Y (Nat.cast_nonneg _)
  rw [Nat.floor_natCast,harmonic_eq_sum_Icc] at h
  simpa [harm,avoid] using h
end C47.Sieve

#print axioms C47.Sieve.log_budget
#print axioms C47.Sieve.euler_lower
