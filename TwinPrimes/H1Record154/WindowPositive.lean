import TwinPrimes.H1Record154.RoughWeights

/-!
A finite lower bound on both trials together. It holds for every cutoff
below the left edge. The finite witness does not give unbounded windows.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset TwinPrimes.H1Record156
noncomputable section

private theorem ten_sites (h : ℕ) (hh : h ∈ h34Set) :
    10 ≤ ((Ico 156 312).filter (fun n : ℕ => (n+h).Prime)).card := by
  have hh' := h34Set_le_156 h hh
  suffices ∃ s : Finset ℕ, s.card = 10 ∧
      ∀ p ∈ s, p.Prime ∧ 156 + h ≤ p ∧ p < 312 + h by
    obtain ⟨s,hs,hp⟩ := this
    have inj : Set.InjOn (fun p : ℕ => p-h) s := by
      intro p h₁ q h₂ he
      have := (hp p h₁).2.1
      have := (hp q h₂).2.1
      change p-h = q-h at he
      omega
    rw [← hs, ← card_image_of_injOn inj]
    apply card_le_card
    intro n hn
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hn
    obtain ⟨hprime,hl,hu⟩ := hp p hp'
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩, by
      rw [Nat.sub_add_cancel (by omega)]; exact hprime⟩
  by_cases h90 : h ≤ 90
  · let s : Finset ℕ := {251,257,263,269,271,277,281,283,293,307}
    have hs : ∀ p ∈ s, p.Prime ∧ 246 ≤ p ∧ p < 312 := by norm_num [s]
    refine ⟨s,by decide,fun p hp => ?_⟩
    obtain ⟨ht,hl,hu⟩ := hs p hp
    exact ⟨ht,by omega,by omega⟩
  · let s : Finset ℕ := {313,317,331,337,347,349,353,359,367,373}
    have hs : ∀ p ∈ s, p.Prime ∧ 312 ≤ p ∧ p < 402 := by norm_num [s]
    refine ⟨s,by decide,fun p hp => ?_⟩
    obtain ⟨ht,hl,hu⟩ := hs p hp
    exact ⟨ht,by omega,by omega⟩

private theorem total_hits :
    340 ≤ ∑ n ∈ Ico 156 312, h34PrimeCount n := by
  unfold h34PrimeCount
  simp only [Finset.card_filter]
  rw [sum_comm]
  calc
    340 = ∑ _h ∈ h34Set, (10 : ℕ) := by
      rw [sum_const, show h34Set.card = 34 by decide]; decide
    _ ≤ _ := by
      refine sum_le_sum fun h hh => ?_
      simpa only [Finset.card_filter] using ten_sites h hh

theorem combined_156 (z : ℕ) (hz : z < 156) :
    28 ≤ value (fun _ => 1) z 156 true + value (fun _ => 1) z 156 false := by
  rw [combined_value 156 z le_rfl _ (fun _ => zero_le_one) (fun _ => le_rfl)]
  change 28 ≤ ∑ n ∈ Ico 156 312, _
  calc
    28 ≤ ∑ n ∈ Ico 156 312, ((h34PrimeCount n : ℝ) - 2) := by
      have ht : (340 : ℝ) ≤ ∑ n ∈ Ico 156 312, (h34PrimeCount n : ℝ) := by
        exact_mod_cast total_hits
      rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
      norm_num
      linarith
    _ ≤ _ := by
      refine sum_le_sum fun n hn => le_trans ?_
        (trim_improves (hz.trans_le (mem_Ico.mp hn).1) (fun _ => 1) zero_le_one)
      unfold score hit
      split_ifs <;> linarith

#print axioms combined_156
end
end TwinPrimes.H1Record154
