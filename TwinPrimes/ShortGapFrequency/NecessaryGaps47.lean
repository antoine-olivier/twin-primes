import TwinPrimes.ShortGapFrequency.UpperSieve47

/-!
# Arbitrarily Late Prime Gaps <= 236 from Frequency 47

Shows that even the fixed endpoint `Frequency 47` forces arbitrarily late
consecutive prime gaps of size at most 236.

@domain ShortGapFrequency
@role endpoint-consequence
@status conditional
@requires UpperSieve47
@provides necessary_gaps
@combines-with Freq47Core, UpperSieve47
-/

open Filter Finset
namespace C47
set_option autoImplicit false
open scoped Classical

/-- Even the fixed endpoint forces arbitrarily late gaps at most 236. -/
theorem necessary_gaps (hf : Frequency 47) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ p + 236 ∧
      ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by
  obtain ⟨c,hc,h⟩ := hf
  obtain ⟨X,hX,hN,hL⟩ := (h.and ((eventually_ge_atTop (N:ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (236:ℝ))))).exists
  have hh := hX 236 le_rfl (by exact_mod_cast hL)
  have hl : 0 < Real.log X := by linarith
  have hx : 0 < X := by
    have := (Nat.cast_nonneg (α:=ℝ) N).trans hN
    exact lt_of_le_of_ne this (by intro hz; rw [← hz, Real.log_zero] at hl; exact lt_irrefl _ hl)
  have hp : (0:ℝ) < (starts X 236).card := lt_of_lt_of_le (by positivity) hh
  have hcard : 0 < (starts X 236).card := by exact_mod_cast hp
  obtain ⟨p,hp⟩ := card_pos.mp hcard
  obtain ⟨_,h1,h2,q,h3,_,h4,h5,h6⟩ := mem_filter.mp hp
  exact ⟨p,q,Nat.cast_le.mp (hN.trans h1),h2,h5,h3,h4,h6⟩
end C47
#print axioms C47.necessary_gaps
