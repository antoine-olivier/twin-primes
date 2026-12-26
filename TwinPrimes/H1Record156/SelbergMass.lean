import TwinPrimes.H1Record156.SelbergCost

namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

lemma feature_mul (d e : Finset ℕ) (n : ℕ) :
    feature d n * feature e n = block (d ∪ e) (d ∩ e) n := by
  let f := fun p => atom p n
  have he (p : ℕ) : factor (d ∩ e) p n = f p * (if p ∈ d ∩ e then f p else 1) := by
    unfold f factor
    split <;> simp [sq]
  unfold block
  simp_rw [he]
  rw [prod_mul_distrib, ← prod_filter, show (d ∪ e).filter (fun p => p ∈ d ∩ e) = d ∩ e by
    ext p; simp; tauto, prod_union_inter]
  rfl

lemma main_eq (d e : Finset ℕ) :
    main (d ∪ e) (d ∩ e) = if d = e then mass d else 0 := by
  by_cases h : d = e
  · subst e
    simp only [main,union_idempotent,inter_self,↓reduceIte,mass]
    exact prod_congr rfl fun p hp => by simp [mu,hp]
  have hex : ∃ p ∈ d ∪ e, p ∉ d ∩ e := by
    by_contra! h'
    exact h (by ext p; specialize h' p; simp at h'; tauto)
  obtain ⟨p,hp,hn⟩ := hex
  simp only [main,h,↓reduceIte]
  exact prod_eq_zero hp (by simp [mu,hn])

def quad (N : ℕ) (k : Finset ℕ → Finset ℕ → ℝ) :=
  ∑ d ∈ (primesTo N).powerset, ∑ e ∈ (primesTo N).powerset,
    (coeff (cutoff N) d * coeff (cutoff N) e) * k d e

def cross (S : Finset ℕ) (d e : Finset ℕ) :=
  ∑ n ∈ S, block (d ∪ e) (d ∩ e) n

theorem square_sum (N : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, weight N n) = quad N (cross S) := by
  have he (n : ℕ) : weight N n =
      ∑ d ∈ (primesTo N).powerset, ∑ e ∈ (primesTo N).powerset,
        (coeff (cutoff N) d * coeff (cutoff N) e) * block (d ∪ e) (d ∩ e) n := by
    rw [weight,root,sq,sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    rw [← feature_mul]
    ring
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun e _ => (mul_sum _ _ _).symm

theorem mass_diag (N : ℕ) :
    quad N (fun d e => (N:ℝ) * main (d ∪ e) (d ∩ e)) = budget N := by
  unfold quad budget M moment
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_eq_single_of_mem d hd]
  · simp only [main_eq,↓reduceIte,coeff]
    ring
  · intro e _ he
    simp [main_eq,Ne.symm he]

lemma quad_sub (N : ℕ) (k g : Finset ℕ → Finset ℕ → ℝ) :
    quad N k - quad N g = quad N (fun d e => k d e - g d e) := by
  simp only [quad, mul_sub, sum_sub_distrib]

lemma quad_bound (N : ℕ) (k : Finset ℕ → Finset ℕ → ℝ)
    (h : ∀ d ⊆ primesTo N, ∀ e ⊆ primesTo N, |k d e| ≤ (50000:ℝ)^(d ∪ e).card) :
    |quad N k| ≤ totalCost (primesTo N) (cutoff N) ^ 2 := by
  rw [totalCost,sq,sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  have ha : 0 ≤ coeff (cutoff N) d * coeff (cutoff N) e :=
    mul_nonneg (le_max_left _ _) (le_max_left _ _)
  rw [abs_mul,abs_of_nonneg ha]
  have hh := (h d (mem_powerset.mp hd) e (mem_powerset.mp he)).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 50000) (card_union_le d e))
  rw [pow_add] at hh
  exact (mul_le_mul_of_nonneg_left hh ha).trans (le_of_eq (by ring))

theorem ordinary_error (N : ℕ) :
    |(∑ n ∈ Ico N (2*N), weight N n) - budget N| ≤
      totalCost (primesTo N) (cutoff N)^2 := by
  rw [square_sum,← mass_diag,quad_sub]
  refine quad_bound N _ fun d hd e he => ?_
  have hs : ∀ p ∈ d ∪ e, Nat.Prime p :=
    fun p hp => primesTo_prime N p (union_subset hd he hp)
  have hh := residue_bound N _ (d ∩ e) hs 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _)
  simpa only [residueError,residueSum,cross,Nat.modEq_one,↓reduceIte,Nat.cast_one,div_one] using hh

theorem mass_eventually :
    ∀ᶠ N : ℕ in atTop, |(∑ n ∈ Ico N (2*N), weight N n) - budget N| ≤ budget N / 400 :=
  cost_eventually.mono fun N h => (ordinary_error N).trans h

end
#print axioms mass_eventually
end TwinPrimes.H1Record156.Selberg
