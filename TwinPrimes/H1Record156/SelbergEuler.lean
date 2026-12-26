import TwinPrimes.H1Record156.SelbergCRT

/-! # A finite Euler-product bound, by cutting at twice the mean logarithm -/
namespace TwinPrimes.H1Record156.Selberg
open Finset
noncomputable section

def Z (P : Finset ℕ) := ∏ p ∈ P, (1+(p:ℝ)⁻¹)
def scale (N : ℕ) := 2+4*(Real.log N + (Real.log 4 + 4))

lemma Z_one (P : Finset ℕ) : 1 ≤ Z P :=
  one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))

lemma Z_sum (P : Finset ℕ) : (∑ t ∈ P.powerset, (size t:ℝ)⁻¹) = Z P := by
  unfold Z
  conv_rhs => arg 2; ext p; rw [add_comm]
  rw [prod_add]
  simp [size,Nat.cast_prod,prod_inv_distrib]

lemma Z_moment {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ t ∈ P.powerset, (size t:ℝ)⁻¹ * ell t) ≤ Z P * ∑ p ∈ P, Real.log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [ell]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hq : ∀ q ∈ P, Nat.Prime q := fun q h => hP q (mem_insert_of_mem h)
    have he (t : Finset ℕ) (ht : t ∈ P.powerset) :
        (size (insert p t):ℝ)⁻¹ * ell (insert p t) =
        (p:ℝ)⁻¹ * ((size t:ℝ)⁻¹ * ell t) + Real.log p / p * (size t:ℝ)⁻¹ := by
      have hh : p ∉ t := fun h => hn (mem_powerset.mp ht h)
      rw [size,prod_insert hh,Nat.cast_mul,mul_inv,ell,sum_insert hh,size,ell,div_eq_mul_inv]
      ring
    have hz : Z (insert p P) = (1+(p:ℝ)⁻¹)*Z P := prod_insert hn
    rw [sum_powerset_insert hn,sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,Z_sum,
      hz,sum_insert hn]
    have hnn := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p))
      (mul_nonneg (zero_le_one.trans (Z_one P)) (div_nonneg (log_nn hp) (Nat.cast_nonneg p)))
    have hh := mul_le_mul_of_nonneg_left (ih hq)
      (by positivity : (0:ℝ) ≤ 1 + (p:ℝ)⁻¹)
    linarith only [hnn,hh]

lemma Z_partial {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {x : ℝ} (hx : 0 ≤ x) :
    (∑ t ∈ P.powerset with ell t ≤ x, (size t:ℝ)⁻¹) ≤ 1+x := by
  let S := P.powerset.filter (fun t => ell t ≤ x)
  let m := ⌊Real.exp x⌋₊
  have hp (t : Finset ℕ) (ht : t ∈ S) : ∀ p ∈ t, Nat.Prime p :=
    fun p h => hP p (mem_powerset.mp (mem_filter.mp ht).1 h)
  have hs : S.image size ⊆ Icc 1 m := by
    refine image_subset_iff.mpr fun t ht => mem_Icc.mpr ⟨prod_pos fun p h => (hp t ht p h).pos,?_⟩
    exact Nat.le_floor (by rw [size_exp (hp t ht)]; exact Real.exp_le_exp.mpr (mem_filter.mp ht).2)
  have hi : Set.InjOn size ↑S := by
    intro d hd e he hh
    exact (Nat.primeFactors_prod (hp d hd)).symm.trans
      ((congrArg Nat.primeFactors hh).trans (Nat.primeFactors_prod (hp e he)))
  have hb : (∑ n ∈ S.image size, (n:ℝ)⁻¹) ≤ ∑ n ∈ Icc 1 m, (n:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  rw [sum_image hi] at hb
  have hh := harmonic_le_one_add_log m
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  have hm : 1 ≤ m := Nat.le_floor (by simpa using Real.one_le_exp hx)
  have hu : Real.log m ≤ x := (Real.log_le_iff_le_exp
    (by exact_mod_cast (show 0 < m from hm))).mpr (Nat.floor_le (Real.exp_pos _).le)
  exact (hb.trans hh).trans (by linarith only [hu])

theorem Z_bound {N : ℕ} (hn : 1 ≤ N) : Z (primesTo N) ≤ scale N := by
  let P := primesTo N
  let x := Real.log N + (Real.log 4 + 4)
  have hx : 0 < x := by
    unfold x
    linarith [Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hn),
      Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  have hP := primesTo_prime N
  have hc : (∑ p ∈ P, Real.log p / p) ≤ x :=
    mertens_upper hP (Real.log_nonneg (by exact_mod_cast hn)) (fun p hp =>
      Real.log_le_log (by exact_mod_cast (hP p hp).pos)
        (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2))
  have hm := (Z_moment hP).trans
    (mul_le_mul_of_nonneg_left hc (zero_le_one.trans (Z_one P)))
  have hh : (∑ t ∈ P.powerset, (size t:ℝ)⁻¹ * (2*x - ell t)) ≤
      2*x * (∑ t ∈ P.powerset with ell t ≤ 2*x, (size t:ℝ)⁻¹) := by
    rw [sum_filter,mul_sum]
    refine sum_le_sum fun t ht => ?_
    have he := ell_nn hP (mem_powerset.mp ht)
    split
    · rw [mul_comm (2*x)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ he) (by positivity)
    · rename_i h
      rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (not_le.mp h).le)
  simp_rw [mul_sub] at hh
  rw [sum_sub_distrib,← sum_mul,Z_sum] at hh
  have ht := mul_le_mul_of_nonneg_left (Z_partial hP (show 0 ≤ 2*x by positivity))
    (show 0 ≤ 2*x by positivity)
  change Z P ≤ 2+4*x
  apply le_of_mul_le_mul_left _ hx
  linarith only [hm,hh,ht]

end
#print axioms Z_bound
end TwinPrimes.H1Record156.Selberg
