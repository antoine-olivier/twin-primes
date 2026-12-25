import TwinPrimes.ShortGapFrequency.SievePeriod

/-!
# Selberg-Style Local Square Sieve Bound

Proves `square_bound` and `sieve_count` for local multiplicative weights satisfying orthogonality hypotheses `Local P a w`.

@domain ShortGapFrequency
@role sieve-selberg-square-bound
@status proved
@requires SievePeriod
@provides feat, mass, normSum, Local, cross, cross_prod, offdiag, cross_le
@combines-with SieveLocal, SievePeriod, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def feat (w : ℕ → ℕ → ℝ) (S : NS) (n : ℕ) := ∏ p ∈ S, w p n
def mass (a : ℕ → ℝ) (S : NS) := ∏ p ∈ S, a p
def normSum (a : ℕ → ℝ) (P : NS) (D : ℕ) := ∑ S ∈ cut P D, mass a S

structure Local (P : NS) (a : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  primes : Primes P
  pos : ∀ p ∈ P, 0 ≤ a p
  per : ∀ p ∈ P, Period p (w p)
  bdd : ∀ p ∈ P, ∀ n, |w p n| ≤ 1
  zero : ∀ p ∈ P, ∑ i ∈ range p, w p i = 0
  sq : ∀ p ∈ P, ∑ i ∈ range p, w p i * w p i = (p:ℝ) * a p

def cross (w : ℕ → ℕ → ℝ) (S T : NS) (p i : ℕ) :=
  (if p ∈ S then w p i else 1) * (if p ∈ T then w p i else 1)

lemma cross_prod (w : ℕ → ℕ → ℝ) (S T : NS) (n : ℕ) :
    ∏ p ∈ S ∪ T, cross w S T p n = feat w S n * feat w T n := by
  have hs : (S ∪ T).filter (· ∈ S) = S := by ext; simp
  have ht : (S ∪ T).filter (· ∈ T) = T := by ext; simp
  unfold cross feat
  rw [prod_mul_distrib, ← prod_filter, ← prod_filter, hs, ht]

variable {P : NS} {a : ℕ → ℝ} {w : ℕ → ℕ → ℝ}

lemma offdiag (hw : Local P a w) {S T : NS} (h : S ∪ T ⊆ P) (hne : S ≠ T) :
    ∏ p ∈ S ∪ T, ∑ i ∈ range p, cross w S T p i = 0 := by
  obtain ⟨p,hp⟩ : ∃ p, ¬ (p ∈ S ↔ p ∈ T) := by
    by_contra! h
    exact hne (Finset.ext h)
  by_cases hs : p ∈ S
  · have ht : p ∉ T := fun ht => hp (iff_of_true hs ht)
    have hu := mem_union.mpr (Or.inl hs : p ∈ S ∨ p ∈ T)
    exact prod_eq_zero hu (by simpa [cross, hs, ht] using hw.zero p (h hu))
  · have ht : p ∈ T := by tauto
    have hu := mem_union.mpr (Or.inr ht : p ∈ S ∨ p ∈ T)
    exact prod_eq_zero hu (by simpa [cross, hs, ht] using hw.zero p (h hu))

lemma cross_le (hw : Local P a w) {S T : NS} (hs : S ⊆ P) (ht : T ⊆ P)
    (N : ℕ) :
    ∑ n ∈ range N, feat w S n * feat w T n ≤
      (N:ℝ) * (if S = T then mass a S else 0) + (size S:ℝ) * size T := by
  have h := union_subset hs ht
  have pr : Primes (S ∪ T) := fun p hp => hw.primes p (h hp)
  have pe : ∀ p ∈ S ∪ T, Period p (cross w S T p) := by
    intro p hp i j hij
    unfold cross
    rw [hw.per p (h hp) i j hij]
  have mu : ∏ p ∈ S ∪ T, ∑ i ∈ range p, cross w S T p i =
      (size (S ∪ T) : ℝ) * (if S = T then mass a S else 0) := by
    split_ifs with he
    · subst T
      rw [union_idempotent, size, Nat.cast_prod, mass, ← prod_mul_distrib]
      exact prod_congr rfl fun p hp => by simpa [cross, hp] using hw.sq p (hs hp)
    · rw [offdiag hw h he, mul_zero]
  have f1 (V : NS) (hv : V ⊆ P) (i : ℕ) : |feat w V i| ≤ 1 := by
    rw [feat, Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => hw.bdd p (hv hp) i)
  have hb (i : ℕ) : (∏ p ∈ S ∪ T, cross w S T p i) ≤ 1 := by
    rw [cross_prod]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (f1 S hs i)).trans (f1 T ht i)
  have hm : 0 ≤ (if S = T then mass a S else 0) := by
    split_ifs
    · exact prod_nonneg (fun p hp => hw.pos p (hs hp))
    · exact le_rfl
  have hd : size (S ∪ T) ≤ size S * size T := by
    have hh : 0 < size (S ∩ T) := size_pos fun p hp => hw.primes p (hs (mem_inter.mp hp).1)
    exact (Nat.le_mul_of_pos_right _ hh).trans_eq (prod_union_inter (f := fun x => x))
  have b := period_upper N (size_pos pr) (periodic_prod _ _ pe) hb hm
    ((product_mean _ _ pr pe).trans mu)
  simp_rw [cross_prod] at b
  exact b.trans (add_le_add le_rfl (by exact_mod_cast hd))

theorem square_bound (hw : Local P a w) (N D : ℕ) :
    (∑ n ∈ range N, (∑ S ∈ cut P D, feat w S n)^2) ≤
      (N:ℝ) * normSum a P D + ((D:ℝ)+1)^4 := by
  let F := cut P D
  let R := (D:ℝ)+1
  have hr : 0 ≤ R := by unfold R; positivity
  have hc : (F.card:ℝ) ≤ R := by unfold R F; exact_mod_cast cut_le hw.primes D
  have h1 (S : NS) (hs : S ∈ F) : S ⊆ P := mem_powerset.mp (mem_filter.mp hs).1
  have h2 (S : NS) (hs : S ∈ F) : (size S:ℝ) ≤ R := by
    exact (Nat.cast_le.mpr (mem_filter.mp hs).2).trans (by unfold R; linarith)
  have h3 (S T : NS) (hs : S ∈ F) (ht : T ∈ F) :
      ∑ n ∈ range N, feat w S n * feat w T n ≤
      (if S = T then (N:ℝ) * mass a S else 0) + R^2 := by
    refine (cross_le hw (h1 S hs) (h1 T ht) N).trans ?_
    rw [mul_ite, mul_zero, sq]
    exact add_le_add le_rfl (mul_le_mul (h2 S hs) (h2 T ht) (by positivity) hr)
  calc
    _ = ∑ S ∈ F, ∑ T ∈ F, ∑ n ∈ range N, feat w S n * feat w T n := by
      simp only [sq, sum_mul, mul_sum, F]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ S ∈ F, ∑ T ∈ F, ((if S = T then (N:ℝ) * mass a S else 0) + R^2) :=
      sum_le_sum fun S hs => sum_le_sum fun T ht => h3 S T hs ht
    _ = (N:ℝ) * normSum a P D + (F.card:ℝ)^2 * R^2 := by
      simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
      rw [← sum_filter, show F.filter (· ∈ F) = F by ext; simp, ← mul_sum]
      unfold normSum
      change _ + _ = _ * (∑ S ∈ F, mass a S) + _
      ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ R^2 * R^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
          (sq_nonneg _)
        _ = R^4 := by ring

theorem sieve_count (hw : Local P a w) (N D : ℕ) (A : NS) (hs : A ⊆ range N)
    (surv : ∀ n ∈ A, ∀ p ∈ P, w p n = a p) :
    (A.card:ℝ) * (normSum a P D)^2 ≤ (N:ℝ) * normSum a P D + ((D:ℝ)+1)^4 := by
  have step (n : ℕ) (hn : n ∈ A) : ∑ S ∈ cut P D, feat w S n = normSum a P D :=
    sum_congr rfl fun S hS => prod_congr rfl fun p hp =>
      surv n hn p (mem_powerset.mp (mem_filter.mp hS).1 hp)
  refine le_trans ?_ (square_bound hw N D)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _))
  rw [← nsmul_eq_mul, ← sum_const]
  exact le_of_eq (sum_congr rfl (fun n hn => by rw [step n hn]))

end C47.Sieve

#print axioms C47.Sieve.square_bound
#print axioms C47.Sieve.sieve_count
