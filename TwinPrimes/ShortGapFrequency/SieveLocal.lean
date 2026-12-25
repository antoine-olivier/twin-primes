import TwinPrimes.ShortGapFrequency.SieveSquare

/-!
# Local Sieve Weights and Rough-Square Bound

Constructs local prime weights (`good`, `ban`, `odds`, `weight`) and derives the rough-survivor upper bound `rough_square`.

@domain ShortGapFrequency
@role sieve-local-weight-bounds
@status proved
@requires SieveSquare
@provides good, ban, odds, weight, ban_dvd, ban_card, odds_bounds, ban_sum
@combines-with SieveMass, SieveSquare, ShortGapContract, ShortGapTarget
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def good (H : NS) (p : ℕ) : Prop := Set.InjOn (fun t => t%p) (H : Set ℕ)
def ban (H : NS) (p : ℕ) := H.image (fun t => (p-t%p)%p)
def odds (p : ℕ) : ℝ := 49/((p:ℝ)-49)
def weight (H : NS) (p n : ℕ) := if n%p ∈ ban H p then (-1:ℝ) else odds p

lemma ban_dvd {p : ℕ} (hp : 0 < p) (n t : ℕ) (e : n%p = (p-t%p)%p) :
    p ∣ n+t := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, e, Nat.mod_add_mod,
    Nat.sub_add_cancel (Nat.mod_lt t hp).le, Nat.mod_self]

lemma ban_card {H : NS} {p : ℕ} (hp : 0 < p) (hg : good H p) :
    (ban H p).card = H.card := by
  apply card_image_of_injOn
  intro i hi j hj e
  apply hg hi hj
  have h1 := Nat.mod_lt i hp
  have h2 := Nat.mod_lt j hp
  change (p-i%p)%p = (p-j%p)%p at e
  by_cases a : i%p = 0
  · rw [a, Nat.sub_zero, Nat.mod_self] at e
    by_cases b : j%p = 0
    · exact a.trans b.symm
    rw [Nat.mod_eq_of_lt (by omega : p-j%p < p)] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega : p-i%p < p)] at e
  by_cases b : j%p = 0
  · rw [b, Nat.sub_zero, Nat.mod_self] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega : p-j%p < p)] at e
  exact show i%p = j%p by omega

lemma odds_bounds {p : ℕ} (hp : 98 ≤ p) : 0 < odds p ∧ odds p ≤ 1 ∧ odds p ≤ 98/(p:ℝ) := by
  have h : (98:ℝ) ≤ p := by exact_mod_cast hp
  unfold odds
  exact ⟨by apply div_pos <;> linarith, (div_le_one (by linarith)).mpr (by linarith),
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)⟩

lemma ban_sum {H : NS} {p : ℕ} (hp : 0 < p) (hc : H.card = 49) (hg : good H p)
    (F : ℝ → ℝ) :
    (∑ i ∈ range p, F (weight H p i)) = 49 * F (-1) + ((p:ℝ)-49) * F (odds p) := by
  have e : (range p).filter (· ∈ ban H p) = ban H p := by
    refine filter_mem_eq_inter.trans (inter_eq_right.mpr ?_)
    exact image_subset_iff.mpr fun t _ => mem_range.mpr (Nat.mod_lt _ hp)
  calc
    _ = ∑ i ∈ range p, ((if i ∈ ban H p then F (-1) - F (odds p) else 0) + F (odds p)) := by
      refine sum_congr rfl fun i hi => ?_
      unfold weight
      rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
      split <;> simp
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, e, sum_const, sum_const, ban_card hp hg, hc,
        card_range, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

lemma make_local {P H : NS} (hc : H.card = 49) (hp : Primes P)
    (hg : ∀ p ∈ P, 98 ≤ p ∧ good H p) : Local P odds (weight H) := by
  refine ⟨hp, fun p h => (odds_bounds (hg p h).1).1.le, ?_, ?_, ?_, ?_⟩
  · intro p h i j hij
    unfold weight
    rw [show i%p = j%p from hij]
  · intro p h i
    have hu := odds_bounds (hg p h).1
    unfold weight
    split
    · norm_num
    · rw [abs_of_pos hu.1]; exact hu.2.1
  · intro p h
    have hl : (98:ℝ) ≤ p := by exact_mod_cast (hg p h).1
    have hd : (p:ℝ)-49 ≠ 0 := by linarith
    have ee := ban_sum (hp p h).pos hc (hg p h).2 (fun x => x)
    rw [ee]
    unfold odds
    field_simp
    ring
  · intro p h
    have hl : (98:ℝ) ≤ p := by exact_mod_cast (hg p h).1
    have hd : (p:ℝ)-49 ≠ 0 := by linarith
    have ee := ban_sum (hp p h).pos hc (hg p h).2 (fun x => x*x)
    rw [ee]
    unfold odds
    field_simp
    ring

def survivors (X δ : ℝ) (h : ℕ) (H : NS) :=
  (origins X h).filter (fun n => H ⊆ sites X δ n h)

theorem rough_square (X δ : ℝ) (h D : ℕ) {H P : NS} (hc : H.card = 49)
    (hp : Primes P) (hg : ∀ p ∈ P, 98 ≤ p ∧ good H p)
    (hy : ∀ p ∈ P, (p:ℝ) ≤ X^δ) :
    ((survivors X δ h H).card:ℝ) * (normSum odds P D)^2 ≤
      (⌈2*X⌉₊:ℝ) * normSum odds P D + ((D:ℝ)+1)^4 := by
  refine sieve_count (make_local hc hp hg) _ _ _ (fun n hn =>
    (mem_filter.mp (mem_filter.mp hn).1).1) ?_
  intro n hn p hh
  unfold weight
  split_ifs with hb
  swap
  · rfl
  exfalso
  obtain ⟨t, ht, he⟩ := mem_image.mp hb
  have hsite := (mem_filter.mp hn).2 ht
  exact (not_lt.mpr (hy p hh)) ((mem_filter.mp hsite).2 p (hp p hh)
    (ban_dvd (hp p hh).pos n t he.symm))
end C47.Sieve

#print axioms C47.Sieve.rough_square
