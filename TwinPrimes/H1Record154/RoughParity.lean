import TwinPrimes.H1Record154.RoughWeights
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
For a cube-root cutoff, each surviving integer is prime or a product of
two primes. Count at most one endpoint. A one-sided bound on the resulting
Liouville sum suffices. No such asymptotic estimate is assumed in the
finite inequalities.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset ArithmeticFunction Filter TwinPrimes.H1Record156
noncomputable section

private theorem factor_two {m : ℕ} (hm : 2 ≤ m) (h : ¬ m.Prime) :
    ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a*b = m := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq hm).mp h
  have ha' : 2 ≤ a := by
    by_contra! h'
    interval_cases a <;> simp at he <;> omega
  have hb' : 2 ≤ b := by
    by_contra! h'
    interval_cases b <;> simp at he <;> omega
  exact ⟨a,b,ha',hb',he⟩

private theorem liouville_prime {m : ℕ} (hm : m.Prime) : liouville m = -1 := by
  rw [liouville_apply hm.ne_zero, cardFactors_apply_prime hm, pow_one]

theorem rough_hit {m z : ℕ} (hm : 2 ≤ m) (hu : m < (z+1)^3)
    (hr : ∀ d ∈ Icc 2 z, ¬ d ∣ m) :
    1 - (liouville m : ℝ) = 2 * hit m := by
  have large : ∀ d : ℕ, 2 ≤ d → d ∣ m → z+1 ≤ d := by
    intro d hd hdv
    by_contra! h
    exact hr d (mem_Icc.mpr ⟨hd,by omega⟩) hdv
  have fac : ∀ a b, 2 ≤ a → 2 ≤ b → a*b = m → Nat.Prime a := by
    intro a b ha hb he
    by_contra h
    obtain ⟨c,d,hc,hd,hcd⟩ := factor_two ha h
    have had : a ∣ m := ⟨b,he.symm⟩
    have hcl := large c hc (dvd_trans (show c ∣ a from ⟨d,hcd.symm⟩) had)
    have hdl := large d hd (dvd_trans (show d ∣ a from ⟨c,by rw [mul_comm,hcd]⟩) had)
    have hbl := large b hb ⟨a,by rw [mul_comm,he]⟩
    have hle := Nat.mul_le_mul (Nat.mul_le_mul hcl hdl) hbl
    rw [hcd,he] at hle
    exact hu.not_ge (by simpa only [pow_succ,pow_zero,one_mul] using hle)
  by_cases hp : m.Prime
  · norm_num [hit,hp,liouville_prime hp]
  obtain ⟨a,b,ha,hb,he⟩ := factor_two hm hp
  have hl : liouville m = 1 := by
    have hpa := fac a b ha hb he
    have hpb := fac b a hb ha ((mul_comm b a).trans he)
    rw [← he, liouville_apply_mul, liouville_prime hpa, liouville_prime hpb]
    norm_num
  norm_num [hl,hit,hp]

def channels (z n : ℕ) : Finset ℕ :=
  if 0 ∈ survivors z n then (survivors z n).erase 156 else survivors z n

def bias (z n : ℕ) : ℝ := ∑ h ∈ channels z n, (liouville (n+h) : ℝ)

private theorem channel_gain (z n : ℕ) :
    (∑ h ∈ channels z n, hit (n+h)) ≤ score n + 1 := by
  let T := h34Set.filter (fun h => (n+h).Prime)
  let A := (channels z n).filter (fun h => (n+h).Prime)
  have hc : channels z n ⊆ survivors z n := by
    unfold channels
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have hsub : A ⊆ T := by
    intro h hh
    obtain ⟨h1,h2⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨(mem_filter.mp (hc h1)).1,h2⟩
  have he : (∑ h ∈ channels z n, hit (n+h)) = (A.card : ℝ) := by
    unfold hit A
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [he, score]
  change _ ≤ (T.card : ℝ) - 1 - hit n * hit (n+156) + 1
  have hle : (A.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card hsub
  by_cases hp : n.Prime ∧ (n+156).Prime
  · have hlt : A.card < T.card := by
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro eq
      have h0 : 0 ∈ channels z n := (mem_filter.mp (show 0 ∈ A by
        rw [eq]; exact mem_filter.mpr ⟨by decide,by simpa using hp.1⟩)).1
      have h1 : 156 ∈ channels z n := (mem_filter.mp (show 156 ∈ A by
        rw [eq]; exact mem_filter.mpr ⟨by decide,hp.2⟩)).1
      rw [channels, ite_eq_left (hc h0)] at h1
      exact (mem_erase.mp h1).1 rfl
    have h' : (A.card : ℝ) + 1 ≤ T.card := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [hit, ite_eq_left hp.1, hit, ite_eq_left hp.2]
    linarith
  unfold hit
  split_ifs <;> first | solve_by_elim | linarith

theorem parity_lower {N z n : ℕ} (hN : 156 ≤ N) (hn : n ∈ Ico N (2*N))
    (hcut : 2*N + 156 ≤ (z+1)^3) :
    ((channels z n).card : ℝ) - 2 - bias z n ≤ 2 * score n := by
  have he : ((channels z n).card : ℝ) - bias z n =
      2 * ∑ h ∈ channels z n, hit (n+h) := by
    unfold bias
    rw [← mul_one ((channels z n).card : ℝ), ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    have hs : h ∈ survivors z n := by
      unfold channels at hh
      split at hh
      · exact (mem_erase.mp hh).2
      · exact hh
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    obtain ⟨hh',hr⟩ := mem_filter.mp hs
    have := h34Set_le_156 h hh'
    exact rough_hit (by omega) (by omega) hr
  linarith [channel_gain z n]

/-- Keep only translates with at least three surviving channels. -/
def triples (N z : ℕ) : Finset ℕ :=
  (Ico N (2*N)).filter fun n => 3 ≤ (channels z n).card

def tripleWeight (z n : ℕ) : ℝ := if 3 ≤ (channels z n).card then 1 else 0

private theorem wlo (z n : ℕ) : 0 ≤ tripleWeight z n := by
  unfold tripleWeight
  split <;> norm_num

private theorem whi (z n : ℕ) : tripleWeight z n ≤ 1 := by
  unfold tripleWeight
  split <;> norm_num

/-- Each retained translate has at least three channels. This leaves
one third of the total mass as a budget for positive Liouville bias. -/
theorem triple_bound {N z : ℕ} (hN : 156 ≤ N) (hz : z < N)
    (hcut : 2*N + 156 ≤ (z+1)^3) :
    (∑ n ∈ triples N z, ((channels z n).card : ℝ)) - 3 * (∑ n ∈ triples N z, bias z n) ≤
    6 * (value (tripleWeight z) z N true + value (tripleWeight z) z N false) := by
  rw [combined_value N z hN _ (wlo z) (whi z), mul_sum, ← sum_sub_distrib,
    triples, sum_filter, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h := trim_improves (hz.trans_le (mem_Ico.mp hn).1) _ (wlo z n)
  by_cases hk : 3 ≤ (channels z n).card
  · have hk' : (3 : ℝ) ≤ (channels z n).card := by exact_mod_cast hk
    rw [ite_eq_left hk]
    rw [tripleWeight, ite_eq_left hk, mul_one] at h
    linarith [parity_lower hN hn hcut]
  · rw [ite_eq_right hk]
    rw [tripleWeight, ite_eq_right hk, mul_zero] at h
    linarith

/-- The strict, one-sided estimate here is still open. -/
theorem of_triple_bias (z : ℕ → ℕ)
    (h : ∃ᶠ N in atTop, z N < N ∧ 2*N + 156 ≤ (z N+1)^3 ∧
      3 * (∑ n ∈ triples N (z N), bias (z N) n) <
        ∑ n ∈ triples N (z N), ((channels (z N) n).card : ℝ)) :
    primeGapLiminf ≤ (154 : EReal) := by
  apply primeGapLiminf_le_of_unbounded_pairs 154
  intro M
  obtain ⟨N,hN,hz,hcut,hbias⟩ := frequently_atTop.mp h (max M 156)
  have hlo := (le_max_right _ _).trans hN
  have hp := (sub_pos.mpr hbias).trans_le (triple_bound hlo hz hcut)
  obtain ⟨p,q,hp',hpq⟩ := short_of_combined (z := z N) hlo (tripleWeight (z N))
    (wlo _) (whi _) (by linarith)
  exact ⟨p,q,((le_max_left _ _).trans hN).trans hp',hpq⟩

#print axioms triple_bound
#print axioms of_triple_bias
#print axioms rough_hit
#print axioms parity_lower
end
end TwinPrimes.H1Record154
