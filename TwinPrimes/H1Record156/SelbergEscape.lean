import TwinPrimes.H1Record156.SelbergAdverse

/-! # Removing entire families of multiples from the obstruction -/
namespace TwinPrimes.H1Record156.Selberg
open Finset Filter
noncomputable section

lemma density_all {N : ℕ} (hn : 1 ≤ N) :
    density (primesTo N).powerset ≤ scale N ^ 2 := by
  have hp := primesTo_prime N
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans (Z_one _)) (Z_bound hn) 2)
  have hh : (∏ p ∈ primesTo N, ((p.totient:ℝ)⁻¹ + 1)) ≤ Z (primesTo N)^2 := by
    unfold Z
    rw [← prod_pow]
    refine prod_le_prod (fun p _ => by positivity) fun p h => ?_
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have hx : (0:ℝ) < p := by linarith
    have ha : 0 < (p:ℝ)-1 := by linarith
    rw [Nat.totient_prime (hp p h),Nat.cast_sub (hp p h).one_lt.le,Nat.cast_one]
    have he : ((p:ℝ)-1)⁻¹ ≤ 2*(p:ℝ)⁻¹ := by field_simp; linarith
    linarith only [he,sq_nonneg ((p:ℝ)⁻¹)]
  refine le_trans (le_of_eq ?_) hh
  rw [prod_add]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_const_one,mul_one,totient_size (fun p h => hp p (mem_powerset.mp ht h)),
    Nat.cast_prod,prod_inv_distrib]

lemma density_multiples {N : ℕ} (hn : 1 ≤ N) (u : Finset ℕ) :
    density ((primesTo N).powerset.filter (fun t => u ⊆ t)) ≤
      ((size u).totient:ℝ)⁻¹ * scale N^2 := by
  let S := (primesTo N).powerset.filter (fun t => u ⊆ t)
  let f := fun t : Finset ℕ => t \ u
  have hf : Set.InjOn f ↑S := by
    intro t ht v hv h
    have ha := (mem_filter.mp ht).2
    have hb := (mem_filter.mp hv).2
    exact (sdiff_union_of_subset ha).symm.trans
      ((congrArg (fun w : Finset ℕ => w ∪ u) h).trans (sdiff_union_of_subset hb))
  have hs : S.image f ⊆ (primesTo N).powerset := by
    refine image_subset_iff.mpr fun t ht => mem_powerset.mpr ?_
    exact (sdiff_subset).trans (mem_powerset.mp (mem_filter.mp ht).1)
  have he : density S = ((size u).totient:ℝ)⁻¹ * density (S.image f) := by
    rw [density,density,sum_image hf,mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have ha := (mem_filter.mp ht).2
    have hp : ∀ p ∈ t, Nat.Prime p := fun p h =>
      primesTo_prime N p (mem_powerset.mp (mem_filter.mp ht).1 h)
    have hq : (size (f t)).totient * (size u).totient = (size t).totient := by
      rw [totient_size hp,totient_size (fun p h => hp p (ha h)),
        totient_size (fun p h => hp p (mem_sdiff.mp h).1)]
      exact prod_sdiff ha
    rw [← hq,Nat.cast_mul,mul_inv,mul_comm]
  rw [show (primesTo N).powerset.filter (fun t => u ⊆ t) = S from rfl,he]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (density_all hn)) (by positivity)
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

theorem density_cover_aux {N : ℕ} (hn : 1 ≤ N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ (primesTo N).powerset) (D : Finset (Finset ℕ))
    (hc : ∀ t ∈ S, ∃ u ∈ D, u ⊆ t) :
    density (S) ≤ density D * scale N^2 := by
  let P := (primesTo N).powerset
  let g (t : Finset ℕ) := ((size t).totient:ℝ)⁻¹
  calc
    _ ≤ ∑ t ∈ S, ∑ u ∈ D, if u ⊆ t then g t else 0 := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨u,hu,he⟩ := hc t ht
      have hh := single_le_sum (f := fun v => if v ⊆ t then g t else 0)
        (fun v _ => by unfold g; split <;> positivity) hu
      simpa only [he,↓reduceIte] using hh
    _ ≤ ∑ t ∈ P, ∑ u ∈ D, if u ⊆ t then g t else 0 :=
      sum_le_sum_of_subset_of_nonneg hs (fun t _ _ =>
        sum_nonneg fun u _ => by unfold g; split <;> positivity)
    _ ≤ _ := by
      rw [sum_comm,density,sum_mul]
      refine sum_le_sum fun u _ => ?_
      rw [← sum_filter]
      exact density_multiples hn u

theorem density_cover {N : ℕ} (hn : 1 ≤ N) (D : Finset (Finset ℕ))
    (hc : ∀ t ∈ harmful N, ∃ u ∈ D, u ⊆ t) :
    density (harmful N) ≤ density D * scale N^2 :=
  density_cover_aux hn ((filter_subset _ _).trans (exceptional_sub.trans split_subset)) D hc

theorem escape :
    ∀ᶠ N in atTop, signedError N ≤ -(3/400)*budget N →
      ∀ D : Finset (Finset ℕ), scale N^1609 * density D ≤ 1 →
        ∃ t ∈ harmful N, ∀ u ∈ D, ¬ u ⊆ t := by
  filter_upwards [failure_density,eventually_ge_atTop 1] with N hf hn
  intro he D hd
  by_contra! h
  have hs := zero_lt_one.trans_le (scale_one hn)
  have hh := mul_le_mul_of_nonneg_left (density_cover hn D h) (pow_nonneg hs.le 1607)
  exact (hf he).not_ge (hh.trans (le_trans (b := scale N^1609 * density D) (le_of_eq (by ring)) hd))

theorem signed_of_cover
    (hc : ∀ᶠ N in atTop, ∃ D : Finset (Finset ℕ), scale N^1609 * density D ≤ 1 ∧
      ∀ t ∈ harmful N, ∃ u ∈ D, u ⊆ t) :
    ∀ᶠ N in atTop, -(3/400)*budget N < signedError N := by
  filter_upwards [escape,hc] with N hf h
  obtain ⟨D,hd,hc⟩ := h
  by_contra! he
  obtain ⟨t,ht,hu⟩ := hf he D hd
  obtain ⟨u,hv,hs⟩ := hc t ht
  exact hu u hv hs

end
#print axioms signed_of_cover
#print axioms density_multiples
#print axioms density_cover
#print axioms escape
end TwinPrimes.H1Record156.Selberg
