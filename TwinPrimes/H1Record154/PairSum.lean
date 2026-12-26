import TwinPrimes.H1Record154.PairSign

/-!
The pair sum is nonnegative on every band. It is linear in the
Liouville values. The remaining analytic question is nonvanishing.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset Filter TwinPrimes.H1Record156
noncomputable section

def band (M : ℕ) := Icc (M*M) (roof M - 154)

def pairSum (M : ℕ) : ℤ :=
  ∑ x ∈ band M, ∑ k ∈ Icc 1 77, pairTerm M x (x + 2*k)

theorem pairSum_count {M : ℕ} (hM : 206 ≤ M) :
    pairSum M = 2 * ∑ x ∈ band M,
      ((((Icc 1 77).filter (fun k : ℕ => x.Prime ∧ (x+2*k).Prime)).card : ℕ) : ℤ) := by
  unfold pairSum
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  have hxM : M ≤ x := by nlinarith
  rw [← mul_one (((_ : Finset ℕ).card : ℕ) : ℤ), ← nsmul_eq_mul, ← sum_const, mul_sum, sum_filter]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk
  rw [pairTerm_exact hM hxM (by omega) (by omega) (by omega)]
  simp

theorem pairSum_nonneg {M : ℕ} (hM : 206 ≤ M) : 0 ≤ pairSum M := by
  rw [pairSum_count hM]
  positivity

theorem pairSum_pos_iff {M : ℕ} (hM : 206 ≤ M) :
    0 < pairSum M ↔ ∃ p ∈ band M, ∃ q, p < q ∧ p.Prime ∧ Nat.Prime q ∧ q-p ≤ 154 := by
  rw [pairSum_count hM, mul_pos_iff_of_pos_left (by decide : (0 : ℤ) < 2)]
  constructor
  · intro hp
    have aux : ∀ (s : Finset ℕ) (f : ℕ → ℤ), 0 < ∑ i ∈ s, f i → ∃ i ∈ s, 0 < f i := by
      intro s f h
      by_contra! h'
      exact h.not_ge (sum_nonpos h')
    obtain ⟨p,hp',h₁⟩ := aux _ _ hp
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (Int.natCast_pos.mp h₁)
    obtain ⟨hk',ha,hb⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk'
    exact ⟨p,hp',p+2*k,by omega,ha,hb,by omega⟩
  · rintro ⟨p,hp,q,hpq,pp,pq,hd⟩
    have hl := (mem_Icc.mp hp).1
    have hm : 2 < p := by nlinarith
    have ho := pp.eq_two_or_odd.resolve_left (by omega)
    have ho' := pq.eq_two_or_odd.resolve_left (by omega)
    change p % 2 = 1 at ho
    change q % 2 = 1 at ho'
    apply sum_pos' (fun _ _ => by positivity)
    refine ⟨p,hp,Int.natCast_pos.mpr (card_pos.mpr ⟨(q-p)/2,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pp,?_⟩⟩)⟩
    rw [show p + 2*((q-p)/2) = q by omega]
    exact pq

theorem band_cover {p : ℕ} (h : 206 ≤ Nat.sqrt p) : p ∈ band (Nat.sqrt p) := by
  let M := Nat.sqrt p
  have h1 : M*M ≤ p := Nat.sqrt_le p
  have h2 : p < (M+1)*(M+1) := Nat.lt_succ_sqrt p
  have hm : 206 ≤ M := h
  have h3 : 3 ≤ Nat.sqrt M := Nat.le_sqrt.mpr (by omega)
  refine mem_Icc.mpr ⟨h1,?_⟩
  change p ≤ M*M + M*Nat.sqrt M - 154
  have h4 := Nat.mul_le_mul_left M h3
  have h5 : p + 154 ≤ M*M + M*Nat.sqrt M := by nlinarith
  omega

theorem freq_nonzero_iff :
    (∃ᶠ M in atTop, pairSum M ≠ 0) ↔ ∀ N, ShortPair N := by
  constructor
  · intro h N
    obtain ⟨M,hl,hn⟩ := frequently_atTop.mp h (max N 206)
    have hM : 206 ≤ M := by omega
    obtain ⟨p,hp,q,hpq⟩ := (pairSum_pos_iff hM).mp
      (lt_of_le_of_ne (pairSum_nonneg hM) (Ne.symm hn))
    have h1 := (mem_Icc.mp hp).1
    exact ⟨p,q,by nlinarith [show N ≤ M by omega],hpq⟩
  · intro h
    apply frequently_atTop.mpr
    intro N
    obtain ⟨p,q,hp,hpq⟩ := h (max N 206 * max N 206)
    have hs := Nat.le_sqrt.mpr hp
    have ht : 206 ≤ Nat.sqrt p := by omega
    exact ⟨Nat.sqrt p,by omega,((pairSum_pos_iff ht).mpr ⟨p,band_cover ht,q,hpq⟩).ne'⟩

theorem of_pairSum_nonzero (h : ∃ᶠ M in atTop, pairSum M ≠ 0) :
    primeGapLiminf ≤ (154 : EReal) :=
  primeGapLiminf_le_of_unbounded_pairs 154 (freq_nonzero_iff.mp h)

#print axioms pairSum_count
#print axioms pairSum_nonneg
#print axioms freq_nonzero_iff
#print axioms of_pairSum_nonzero
end
end TwinPrimes.H1Record154
