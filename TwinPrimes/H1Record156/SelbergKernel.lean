import TwinPrimes.H1Record156.ProgressionSupply
import Mathlib.Tactic

/-!
# The local probabilities of the 34-shift Selberg square

An ordinary sample charges each bad residue by 1/p. Conditioning on a
prime shift excludes one bad residue. The normalized prime second moment
is a product of Bernoulli laws. This file proves the resulting row bound.
-/

namespace TwinPrimes.H1Record156.Selberg
open Finset
noncomputable section

def bad (p : ℕ) := h34Set.image (fun h => h % p)
def a (p : ℕ) : ℝ := ((bad p).card : ℝ) / ((p:ℝ) - (bad p).card)
def delta (p : ℕ) : ℝ := 1 / ((bad p).card : ℝ) - 1 / (p:ℝ)
def ell (d : Finset ℕ) : ℝ := ∑ p ∈ d, Real.log p
def mass (d : Finset ℕ) : ℝ := ∏ p ∈ d, a p
def ramp (x : ℝ) := max 0 x
def odds (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
def normalizer (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + odds p)
def prob (d : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ d then 1 - delta p else 1 / (p:ℝ)
def portion (P d e : Finset ℕ) : ℝ :=
  ∏ p ∈ P, if p ∈ e then prob d p else 1 - prob d p
def row (P d : Finset ℕ) (x : ℝ) : ℝ :=
  normalizer P * ∑ e ∈ P.powerset, portion P d e * ramp (x - ell e)

theorem sizes {p : ℕ} (hp : p.Prime) :
    1 ≤ (bad p).card ∧ (bad p).card < p ∧ (bad p).card ≤ 34 := by
  have hn : h34Set.Nonempty := card_pos.mp (by rw [h34Set_card]; decide)
  refine ⟨card_pos.mpr (hn.image _), ?_, card_image_le.trans h34Set_card.le⟩
  obtain ⟨r, hr, h⟩ := h34Set_admissible p hp
  have hs : bad p ⊂ range p := by
    refine ⟨?_, fun he => ?_⟩
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · obtain ⟨y,hy,heq⟩ := mem_image.mp (he (mem_range.mpr hr))
      exact h y hy heq
  simpa using card_lt_card hs

theorem a_pos {p : ℕ} (hp : p.Prime) : 0 < a p := by
  have h := sizes hp
  exact div_pos (by exact_mod_cast (show 0 < (bad p).card from h.1))
    (sub_pos.mpr (by exact_mod_cast h.2.1))

private lemma reciprocal_bounds {a b : ℝ} (ha : 1 ≤ a) (hb : a < b) :
    0 ≤ 1 / a - 1 / b ∧ 1 / a - 1 / b ≤ 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 := ha0.trans hb
  exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le ha0 hb.le),
    (sub_le_self _ (one_div_pos.mpr hb0).le).trans ((div_le_iff₀ ha0).mpr (by simpa))⟩

theorem delta_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ delta p ∧ delta p ≤ 1 := by
  obtain ⟨hl,hu,_⟩ := sizes hp
  have h : (1:ℝ) ≤ (bad p).card := by exact_mod_cast hl
  have h' : ((bad p).card : ℝ) < p := by exact_mod_cast hu
  exact reciprocal_bounds h h'

theorem prob_bounds (d : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ prob d p ∧ prob d p ≤ 1 := by
  unfold prob
  split
  · obtain ⟨l,u⟩ := delta_bounds hp
    constructor <;> linarith
  · exact ⟨by positivity, (div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)).mpr
      (by rw [one_mul]; exact_mod_cast hp.one_lt.le)⟩

theorem norm_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 0 < normalizer P := by
  refine prod_pos fun p hp => ?_
  have h : (1:ℝ) < p := by exact_mod_cast (hP p hp).one_lt
  unfold odds
  exact add_pos zero_lt_one (one_div_pos.mpr (sub_pos.mpr h))

theorem row_mono {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (d : Finset ℕ) :
    Monotone (row P d) := by
  intro x y h
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (norm_pos hP).le
  refine mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub h le_rfl)) ?_
  refine prod_nonneg fun p hp => ?_
  split
  · exact (prob_bounds d (hP p hp)).1
  · exact sub_nonneg.mpr (prob_bounds d (hP p hp)).2

theorem row_insert {P d : Finset ℕ} {p : ℕ} (hp : p ∉ P) (x : ℝ) :
    row (insert p P) d x = (1 + odds p) *
      ((1 - prob d p) * row P d x + prob d p * row P d (x - Real.log p)) := by
  have h1 (e : Finset ℕ) (he : e ∈ P.powerset) :
      portion (insert p P) d e = (1 - prob d p) * portion P d e := by
    have hn : p ∉ e := fun h => hp (mem_powerset.mp he h)
    simp [portion,prod_insert,hp,hn]
  have h2 (e : Finset ℕ) :
      portion (insert p P) d (insert p e) = prob d p * portion P d e := by
    unfold portion
    rw [prod_insert hp]
    simp only [mem_insert_self, ↓reduceIte]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    simp [show q ≠ p from fun he => hp (he ▸ hq)]
  unfold row normalizer
  rw [prod_insert hp, sum_powerset_insert hp]
  have h3 : (∑ e ∈ P.powerset, portion (insert p P) d e * ramp (x - ell e)) =
      (1 - prob d p) * ∑ e ∈ P.powerset, portion P d e * ramp (x - ell e) := by
    rw [mul_sum]
    exact sum_congr rfl fun e he => by rw [h1 e he,mul_assoc]
  have h4 : (∑ e ∈ P.powerset, portion (insert p P) d (insert p e) * ramp (x - ell (insert p e))) =
      prob d p * ∑ e ∈ P.powerset, portion P d e * ramp (x - Real.log p - ell e) := by
    rw [mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hn : p ∉ e := fun h => hp (mem_powerset.mp he h)
    rw [h2, mul_assoc, ell, sum_insert hn, ← sub_sub, ell]
  rw [h3,h4]
  ring

theorem row_irrel {P d : Finset ℕ} {p : ℕ} (hp : p ∉ P) (x : ℝ) :
    row P (insert p d) x = row P d x := by
  unfold row
  congr 1
  refine sum_congr rfl fun e _ => ?_
  congr 1
  refine prod_congr rfl fun q hq => ?_
  simp [prob, show q ≠ p from fun he => hp (he ▸ hq)]

theorem row_step {P d : Finset ℕ} {p : ℕ} (hP : ∀ q ∈ P, Nat.Prime q)
    (hp : p ∈ P) (x : ℝ) :
    delta p * row P d x + (1-delta p) * row P d (x-Real.log p) ≤ row P (insert p d) x := by
  let Q := P.erase p
  have hn : p ∉ Q := notMem_erase _ _
  have he : P = insert p Q := (insert_erase hp).symm
  have hq : ∀ q ∈ Q, Nat.Prime q := fun q h => hP q (mem_of_mem_erase h)
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
  have hz : 0 ≤ 1 + odds p := by
    have ht : (1:ℝ) < p := by exact_mod_cast (hP p hp).one_lt
    exact add_nonneg zero_le_one (one_div_pos.mpr (sub_pos.mpr ht)).le
  have hu (t : ℝ) : row P d t ≤ (1+odds p) * row Q d t := by
    rw [he, row_insert hn]
    apply mul_le_mul_of_nonneg_left _ hz
    have hh := mul_le_mul_of_nonneg_left (row_mono hq d (sub_le_self t hl))
      (prob_bounds d (hP p hp)).1
    linarith only [hh]
  obtain ⟨h0,h1⟩ := delta_bounds (hP p hp)
  have hid : row P (insert p d) x =
      (1+odds p) * (delta p * row Q d x + (1-delta p) * row Q d (x-Real.log p)) := by
    rw [he, row_insert hn, row_irrel hn, row_irrel hn]
    simp [prob]
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_left (hu x) h0,
    mul_le_mul_of_nonneg_left (hu (x-Real.log p)) (sub_nonneg.mpr h1)]

def drift (d : Finset ℕ) := ∑ p ∈ d, delta p * Real.log p

theorem row_tangent {P d : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {T z : ℝ}
    (base : ∀ x ≤ T, z*x - z^2/2 ≤ row P ∅ x) (hd : d ⊆ P) {x : ℝ} (hx : x ≤ T) :
    z*(x - ell d + drift d) - z^2/2 ≤ row P d x := by
  induction d using Finset.induction_on generalizing x with
  | empty => simpa [ell,drift] using base x hx
  | @insert p d hp ih =>
    have hm := hd (mem_insert_self p d)
    have hsub := (subset_insert p d).trans hd
    have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hP p hm).one_lt.le)
    obtain ⟨h0,h1⟩ := delta_bounds (hP p hm)
    refine le_trans ?_ (row_step (d := d) hP hm x)
    rw [ell, drift, sum_insert hp, sum_insert hp]
    have ha := mul_le_mul_of_nonneg_left (ih hsub hx) h0
    have hb := mul_le_mul_of_nonneg_left (ih hsub ((sub_le_self x hl).trans hx))
      (sub_nonneg.mpr h1)
    unfold ell drift at ha hb
    linarith only [ha,hb]

end
#print axioms row_tangent
end TwinPrimes.H1Record156.Selberg
