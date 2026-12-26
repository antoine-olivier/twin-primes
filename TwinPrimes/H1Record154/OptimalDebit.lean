import TwinPrimes.H1Record154.ExactVaughan
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Nat.Squarefree

/-!
# Exact divisor coefficients for the long edge

On the squarefree part the proper-divisor sum of B_{ω(d)} detects primes.
On its complement use Möbius cancellation. Splitting a weight into these
two pieces allows both corrections to be used with no exceptional term.
No estimate on the total number of two-prime translates is assumed here.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset ArithmeticFunction Filter
open TwinPrimes.H1Record156
noncomputable section

def bernCoeff (d : ℕ) : ℝ := (bernoulli d.primeFactors.card : ℝ)
def mobCoeff (d : ℕ) : ℝ := (moebius d : ℝ)

private theorem subset_sum (s : Finset ℕ) :
    (∑ t ∈ s.powerset.erase s, (bernoulli t.card : ℝ)) =
      if s.card = 1 then 1 else 0 := by
  have maps : ∀ t ∈ s.powerset.erase s, t.card ∈ range s.card := by
    intro t ht
    obtain ⟨hne, hsub⟩ := mem_erase.mp ht
    exact mem_range.mpr (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨mem_powerset.mp hsub, hne⟩))
  rw [← sum_fiberwise_of_maps_to' maps (fun k => (bernoulli k : ℝ))]
  have hb := congrArg (fun q : ℚ => (q : ℝ)) (sum_bernoulli s.card)
  push_cast at hb
  refine Eq.trans ?_ (show (∑ i ∈ range s.card, (s.card.choose i : ℝ) * (bernoulli i : ℝ)) =
    if s.card = 1 then 1 else 0 by by_cases h : s.card = 1 <;> simpa [h] using hb)
  apply sum_congr rfl
  intro i hi
  have h : (s.powerset.erase s).filter (fun t => t.card = i) = powersetCard i s := by
    ext t
    rw [mem_filter, mem_erase, mem_powerset, mem_powersetCard]
    refine ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨?_,h.1⟩,h.2⟩⟩
    rintro rfl
    exact (mem_range.mp hi).ne h.2.symm
  rw [h, sum_const, card_powersetCard, nsmul_eq_mul]

theorem bern_proper {m : ℕ} (hm : Squarefree m) :
    (∑ d ∈ m.properDivisors, bernCoeff d) = hit m := by
  have recov : ∀ d ∈ m.properDivisors, (∏ p ∈ d.primeFactors, p) = d :=
    fun d hd => Nat.prod_primeFactors_of_squarefree
      (hm.squarefree_of_dvd (Nat.mem_properDivisors.mp hd).1)
  have he : m.primeFactors.card = 1 ↔ m.Prime := by
    constructor
    · intro h
      obtain ⟨p,hp⟩ := card_eq_one.mp h
      have hh := Nat.prod_primeFactors_of_squarefree hm
      rw [hp, prod_singleton] at hh
      exact hh ▸ (Nat.mem_primeFactors.mp (show p ∈ m.primeFactors by simp [hp])).1
    · intro hp
      simp [hp.primeFactors]
  unfold hit
  simp only [← he]
  rw [← subset_sum]
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr (Nat.primeFactors_mono hdiv hm.ne_zero)⟩
    intro eq
    have hr := recov d hd
    rw [eq, Nat.prod_primeFactors_of_squarefree hm] at hr
    exact hlt.ne hr.symm
  · intro a ha b hb heq
    have h := recov a ha
    rw [heq, recov b hb] at h
    exact h.symm
  · intro s hs
    obtain ⟨hne, hsub⟩ := mem_erase.mp hs
    have hsm := mem_powerset.mp hsub
    have hf : (∏ p ∈ s, p).primeFactors = s :=
      Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (hsm hp)).1
    have hd : (∏ p ∈ s, p) ∣ m := by
      calc
        _ ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsm
        _ = m := Nat.prod_primeFactors_of_squarefree hm
    refine ⟨∏ p ∈ s, p, Nat.mem_properDivisors.mpr ⟨hd, ?_⟩, hf⟩
    apply lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) hd)
    intro eq
    rw [eq] at hf
    exact hne hf.symm

theorem mob_proper {m : ℕ} (hm : ¬Squarefree m) (hm' : 1 < m) :
    (∑ d ∈ m.properDivisors, mobCoeff d) = hit m := by
  have hsum : (∑ d ∈ m.divisors, mobCoeff d) = 0 := by
    have h : ((moebius : ArithmeticFunction ℝ) * zeta) m = 0 := by
      rw [coe_moebius_mul_coe_zeta]
      simp [hm'.ne']
    rw [coe_mul_zeta_apply] at h
    exact h
  rw [← Nat.cons_self_properDivisors (by omega : m ≠ 0), sum_cons,
    show mobCoeff m = 0 by simp [mobCoeff, moebius_eq_zero_of_not_squarefree hm],
    zero_add] at hsum
  rw [hsum, hit, ite_eq_right (fun h => hm h.prime.squarefree)]

theorem rightPoly_proper (a : ℕ → ℝ) (ha : a 1 = 1) {N n : ℕ} (hN : 156 ≤ N)
    (hn : n ∈ Ico N (2*N)) (hp : n.Prime) :
    rightPoly a N n = ∑ d ∈ (n+156).properDivisors, a d := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  have hset : (Icc 2 N).filter (fun d => d ∣ n+156) =
      (n+156).properDivisors.erase 1 := by
    ext d
    rw [mem_filter, mem_Icc, mem_erase, Nat.mem_properDivisors]
    refine ⟨fun h => ⟨by omega,h.2,by omega⟩, ?_⟩
    rintro ⟨hd,hdiv,hlt⟩
    have hdpos := Nat.pos_of_dvd_of_pos hdiv (by omega)
    refine ⟨⟨by omega,?_⟩,hdiv⟩
    obtain ⟨k,hk,hprod⟩ := (Nat.mem_properDivisors_iff_exists (by omega : n+156 ≠ 0)).mp
      (Nat.mem_properDivisors.mpr ⟨hdiv,hlt⟩)
    have hk3 : 3 ≤ k := by
      by_contra! h
      have hk2 : k = 2 := by omega
      change n % 2 = 1 at hodd
      rw [hk2] at hprod
      omega
    have h3 := Nat.mul_le_mul_left d hk3
    omega
  unfold rightPoly
  rw [← sum_filter, hset, ← ha, add_sum_erase _ _ (Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega))]

def splitWeight (b : Bool) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if decide (Squarefree (n+156)) = b then w n else 0

def pairMass (w : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ico N (2*N), hit n * (w n * hit (n+156))

theorem debit_optimal (N : ℕ) (hN : 156 ≤ N) (w : ℕ → ℝ) :
    debit (splitWeight true w) bernCoeff N + debit (splitWeight false w) mobCoeff N =
      pairMass w N := by
  unfold debit pairMass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  by_cases hp : n.Prime
  · have hs : hit (n+156) ^ 2 = hit (n+156) := by unfold hit; split <;> norm_num
    by_cases h : Squarefree (n+156)
    · rw [rightPoly_proper bernCoeff (by simp [bernCoeff]) hN hn hp, bern_proper h, hs]
      simp [splitWeight,h]
    · rw [rightPoly_proper mobCoeff (by simp [mobCoeff]) hN hn hp, mob_proper h (by omega), hs]
      simp [splitWeight,h]
  · simp [hit,hp]

#print axioms bern_proper
#print axioms mob_proper
#print axioms debit_optimal
end
end TwinPrimes.H1Record154
