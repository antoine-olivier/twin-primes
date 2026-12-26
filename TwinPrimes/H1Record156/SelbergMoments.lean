import TwinPrimes.H1Record156.SelbergMertens

namespace TwinPrimes.H1Record156.Selberg
open Finset
noncomputable section

def F (P : Finset ℕ) (j : ℕ) (x : ℝ) :=
  ∑ p ∈ P, (a p * Real.log p) * ramp (x - Real.log p)^j

lemma log_nn {p : ℕ} (h : Nat.Prime p) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast h.one_lt.le)

lemma F_small {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {x : ℝ} (hx : 0 ≤ x) {j : ℕ} (hj : j ≠ 0) : F P j x ≤ ((3401/100)*x+C)*x^j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (local_cdf hP hx) (pow_nonneg hx j))
  rw [sum_mul, sum_filter]
  refine sum_le_sum fun p hp => ?_
  split
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _)
      (max_le hx (sub_le_self _ (log_nn (hP p hp)))) _) (a_log_nonneg (hP p hp))
  · rename_i h
    simp [ramp, max_eq_left (sub_nonpos.mpr (not_le.mp h).le), zero_pow hj]

lemma F_step {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {x : ℝ} (hx : 0 ≤ x) :
    F P 1 x ≤ F P 1 (x-1) + ((3401/100)*x+C) ∧ F P 2 x ≤ F P 2 (x-1) + 2 * F P 1 x := by
  constructor
  · refine le_trans ?_ (add_le_add le_rfl (local_cdf hP hx))
    rw [F,F,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have ha := a_log_nonneg (hP p hp)
    rw [pow_one,pow_one]
    by_cases h : Real.log p ≤ x
    · simp only [h, ↓reduceIte]
      have h1 : ramp (x-Real.log p) ≤ ramp (x-1-Real.log p) + 1 := by
        unfold ramp
        exact max_le (by linarith [le_max_left (0:ℝ) (x-1-Real.log p)])
          (by linarith [le_max_right (0:ℝ) (x-1-Real.log p)])
      simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h1 ha
    · simp only [h, ↓reduceIte, add_zero]
      have he : x - Real.log p ≤ 0 := by linarith
      rw [show ramp (x - Real.log p) = 0 from max_eq_left he, mul_zero]
      exact mul_nonneg ha (le_max_left _ _)
  · rw [F,F,F,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have aux (y : ℝ) : ramp y ^ 2 ≤ ramp (y-1)^2 + 2*ramp y := by
      unfold ramp
      rcases le_total y 0 with h|h
      · rw [max_eq_left h]; nlinarith [sq_nonneg (max 0 (y-1))]
      rw [max_eq_right h]
      rcases le_total (y-1) 0 with h'|h'
      · rw [max_eq_left h']; nlinarith
      rw [max_eq_right h']; nlinarith
    rw [pow_one, show x-1-Real.log p = x-Real.log p-1 by ring]
    linarith only [mul_le_mul_of_nonneg_left (aux (x-Real.log p)) (a_log_nonneg (hP p hp))]

def K := 2*C+140

theorem F_bound {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {x : ℝ} (hx : 0 ≤ x) :
    F P 2 x ≤ (3401/100)/3*x^3 + K*x^2 := by
  suffices hh : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ n →
      F P 1 t ≤ (3401/100)/2*t^2 + (C+(3401/100))*t ∧ F P 2 t ≤ (3401/100)/3*t^3 + K*t^2 from
    (hh ⌈x⌉₊ x hx (Nat.le_ceil x)).2
  have hc := C_nonneg
  intro n
  induction n with
  | zero =>
    intro t ht hn
    have he : t = 0 := le_antisymm (by simpa using hn) ht
    subst t
    constructor
    · simpa using F_small hP (x := 0) le_rfl (by decide : 1 ≠ 0)
    · simpa using F_small hP (x := 0) le_rfl (by decide : 2 ≠ 0)
  | succ n ih =>
    intro t ht hn
    by_cases h : t ≤ 1
    · constructor
      · nlinarith [F_small hP ht (by decide : 1 ≠ 0)]
      · unfold K
        nlinarith only [F_small hP ht (by decide : 2 ≠ 0), mul_le_mul_of_nonneg_right h (sq_nonneg t),
          mul_nonneg hc (sq_nonneg t),sq_nonneg t,pow_nonneg ht 3]
    push_cast at hn
    obtain ⟨hl,hu⟩ := ih (t-1) (by linarith) (by linarith)
    obtain ⟨h1,h2⟩ := F_step hP ht
    have hh : F P 1 t ≤ (3401/100)/2*t^2 + (C+(3401/100))*t := by linarith only [hl,h1]
    refine ⟨hh,?_⟩
    unfold K at hu ⊢
    linarith only [hu,h2,hh, mul_nonneg hc (show 0 ≤ t-1 by linarith),h]

def moment (P : Finset ℕ) (T : ℝ) (j : ℕ) :=
  ∑ d ∈ P.powerset, mass d * ramp (T - ell d)^j

theorem mass_pos {P d : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hd : d ⊆ P) :
    0 < mass d := prod_pos fun p hp => a_pos (hP p (hd hp))

lemma ell_nn {P d : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hd : d ⊆ P) :
    0 ≤ ell d := sum_nonneg fun p hp => log_nn (hP p (hd hp))

theorem log_cost {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (T : ℝ) :
    (∑ d ∈ P.powerset, mass d * ramp (T-ell d)^2 * ell d) ≤
      ∑ d ∈ P.powerset, mass d * F P 2 (ramp (T-ell d)) := by
  let f (d : Finset ℕ) (p : ℕ) := mass d * ramp (T-ell d)^2 * Real.log p
  let g (d : Finset ℕ) (p : ℕ) :=
    mass d * (a p * Real.log p * ramp (ramp (T-ell d) - Real.log p)^2)
  have he (d : Finset ℕ) (hd : d ∈ P.powerset) :
      mass d * ramp (T-ell d)^2 * ell d =
        ∑ p ∈ P, if p ∈ d then f d p else 0 := by
    rw [← sum_filter, show P.filter (fun p => p ∈ d) = d from by
      ext p; rw [mem_filter]; exact ⟨And.right, fun h => ⟨mem_powerset.mp hd h,h⟩⟩,ell,mul_sum]
    rfl
  rw [sum_congr rfl he, sum_comm]
  simp only [F, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter]
  let S := P.powerset.filter (fun d => p ∈ d)
  let u := fun d : Finset ℕ => d.erase p
  have hinj : Set.InjOn u ↑S := by
    intro d hd e he h
    exact (insert_erase (mem_filter.mp hd).2).symm.trans
      ((congrArg (insert p) h).trans (insert_erase (mem_filter.mp he).2))
  have hs : S.image u ⊆ P.powerset := image_subset_iff.mpr fun d hd =>
    mem_powerset.mpr ((erase_subset p d).trans (mem_powerset.mp (mem_filter.mp hd).1))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun d => g d p) hs
    (fun d hd _ => mul_nonneg (mass_pos hP (mem_powerset.mp hd)).le
      (mul_nonneg (a_log_nonneg (hP p hp)) (sq_nonneg _))))
  rw [sum_image hinj]
  refine sum_le_sum fun d hd => ?_
  have hd' := (mem_filter.mp hd).2
  have hn : p ∉ u d := notMem_erase _ _
  have hmass : mass d = a p * mass (u d) := by
    unfold mass
    rw [← prod_insert hn, show insert p (u d) = d from insert_erase hd']
  have hell : ell d = Real.log p + ell (u d) := by
    unfold ell
    rw [← sum_insert (f := fun q : ℕ => Real.log q) hn, show insert p (u d) = d from insert_erase hd']
  have hh : ramp (T-ell d) ≤ ramp (ramp (T-ell (u d)) - Real.log p) := by
    rw [hell]
    exact max_le_max le_rfl (by linarith [show T-ell (u d) ≤ ramp (T-ell (u d)) from le_max_right _ _])
  have h0 := mass_pos hP ((erase_subset p d).trans (mem_powerset.mp (mem_filter.mp hd).1))
  unfold f g
  rw [hmass]
  have hsq := pow_le_pow_left₀ (show 0 ≤ ramp (T-ell d) from le_max_left _ _) hh 2
  convert mul_le_mul_of_nonneg_left hsq (mul_nonneg h0.le (a_log_nonneg (hP p hp))) using 1 <;>
    unfold u <;> ring

theorem moment_bound {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (T : ℝ) :
    (T-K) * moment P T 2 ≤ (3701/100)/3 * moment P T 3 := by
  have hh : (∑ d ∈ P.powerset, mass d * F P 2 (ramp (T-ell d))) ≤
      (3401/100)/3 * moment P T 3 + K * moment P T 2 := by
    rw [moment,moment,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    linarith only [mul_le_mul_of_nonneg_left
      (F_bound hP (show 0 ≤ ramp (T-ell d) from le_max_left _ _))
        (mass_pos hP (mem_powerset.mp hd)).le]
  have h : (∑ d ∈ P.powerset, mass d * ramp (T-ell d)^2 * ell d) =
      T * moment P T 2 - moment P T 3 := by
    rw [moment,moment,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold ramp
    rcases le_total (T-ell d) 0 with hl|hl
    · rw [max_eq_left hl]; ring
    rw [max_eq_right hl]; ring
  linarith only [h,(log_cost hP T).trans hh]

end
#print axioms moment_bound
end TwinPrimes.H1Record156.Selberg
