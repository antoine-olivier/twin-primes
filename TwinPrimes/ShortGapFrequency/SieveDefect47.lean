import TwinPrimes.ShortGapFrequency.GramMatrix47

/-!
# Small-Prime Sieve Defect and Union Loss Bound

Bounds the bad-site loss from primes `p ≤ X^δ` using `divCell`, `fee_sum`,
and `uniformDefect` (`small_loss`).

@domain ShortGapFrequency
@role sieve-defect-bound
@status proved
@requires GramMatrix47
@provides divCell, primesUnder, fee, fee_sum, uniformDefect, small_loss
@combines-with BilinearForms47, GramMatrix47
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open C47.Sieve

def divCell (p i : ℕ) := divides (p-1) i
lemma div_iff {p : ℕ} (hp : 0 < p) (i n : ℕ) :
    (divCell p i).hit n ↔ p ∣ n+i := by simp [divCell, divides, Nat.sub_add_cancel hp]

def primesUnder (X δ : ℝ) := primesTo ⌊X ^ δ⌋₊

lemma prime_below {p : ℕ} {X δ : ℝ} (hp : p.Prime) (hle : (p:ℝ) ≤ X^δ) :
    p ∈ primesUnder X δ := pt_mem hp (Nat.le_floor hle)

lemma cover_bad {X δ : ℝ} {h : ℕ} {H : Finset ℕ} (hh : H ⊆ range (h+1))
    (n : ℕ) (hb : ¬ H ⊆ sites X δ n h) :
    ∃ i ∈ H, ∃ p ∈ primesUnder X δ, (divCell p i).hit n := by
  obtain ⟨i,hi,he⟩ := Finset.not_subset.mp hb
  have hn : ¬ Rough X δ (n+i) := fun hr => he (mem_filter.mpr ⟨hh hi,hr⟩)
  unfold Rough at hn
  push Not at hn
  obtain ⟨p,hp,hd,hl⟩ := hn
  exact ⟨i,hi,p,prime_below hp hl,(div_iff hp.pos _ _).mpr hd⟩

lemma union_bound {X δ : ℝ} {h : ℕ} {H : Finset ℕ} (hh : H ⊆ range (h+1))
    (A : Form) :
    ∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h), eval A n ^ 2 ≤
      ∑ i ∈ H, ∑ p ∈ primesUnder X δ, actual (origins X h) (divCell p i) A := by
  have nn (n p i : ℕ) : 0 ≤ ind (divCell p i) n * eval A n ^ 2 := by
    unfold ind; split <;> positivity
  unfold actual
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (s:=H), sum_filter]
  refine sum_le_sum fun n hn => ?_
  split_ifs with hbad
  swap
  · obtain ⟨i,hi,p,hp,he⟩ := cover_bad hh n hbad
    have hu : ind (divCell p i) n = 1 := by simp [ind,he]
    calc
      _ = ind (divCell p i) n * eval A n ^ 2 := by rw [hu,one_mul]
      _ ≤ ∑ q ∈ primesUnder X δ, ind (divCell q i) n * eval A n ^ 2 :=
        single_le_sum (fun q _ => nn n q i) hp
      _ ≤ _ := single_le_sum (fun j _ => sum_nonneg fun q _ => nn n q j) hi
  · exact sum_nonneg (fun i _ => sum_nonneg fun p _ => nn n p i)

def fee (X : ℝ) (p : ℕ) := (Real.log p / Real.log X)^2 / (p:ℝ)

theorem fee_sum {X δ : ℝ} (hx : 1 < X) (hd : 0 < δ) :
    ∑ p ∈ primesUnder X δ, fee X p ≤ 2 * δ^2 := by
  let Y := ⌊X ^ δ⌋₊
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hy : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hx.le hd.le)
  have hy0 : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y from hy)
  have hh : Real.log Y ≤ δ * Real.log X := by
    have e := Real.log_le_log hy0 (Nat.floor_le (show 0 ≤ X^δ by positivity))
    rwa [Real.log_rpow hx0] at e
  have ht := log_budget Y hy (show primesTo Y ⊆ primesTo Y from Subset.rfl)
  calc
    _ ≤ (δ / Real.log X) * ∑ p ∈ primesTo Y, Real.log p / (p:ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have pp := pt_prime Y p hp
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast pp.pos
      have hy1 := (Real.log_le_log hp0 (Nat.cast_le.mpr (pt_le hp))).trans hh
      have h := mul_le_mul_of_nonneg_right hy1 (Real.log_natCast_nonneg p)
      unfold fee
      field_simp
      nlinarith only [h]
    _ ≤ (δ / Real.log X) * (2 * (δ * Real.log X)) :=
      mul_le_mul_of_nonneg_left (ht.trans (by linarith only [hh])) (by positivity)
    _ = _ := by field_simp

lemma primes_card {X δ : ℝ} (hx : 1 < X) : ((primesUnder X δ).card:ℝ) ≤ X^δ := by
  have hh := card_le_card (filter_subset (s:=Icc 1 ⌊X ^ δ⌋₊) Nat.Prime)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hx0 := zero_lt_one.trans hx
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by positivity))

def uniformDefect (X δ M B : ℝ) (h : ℕ) (H : Finset ℕ) (A : Form) :=
  ∀ i ∈ H, ∀ p ∈ primesUnder X δ,
    ((origins X h).card:ℝ) * gram (divCell p i) A ≤ B * M * fee X p

theorem small_loss {X δ M B : ℝ} {h : ℕ} {H : Finset ℕ} (hx : 1 < X)
    (hd : 0 < δ) (hm : 0 ≤ M) (hb : 0 ≤ B) (hh : H ⊆ range (h+1)) (A : Form)
    (hw : uniformDefect X δ M B h H A) :
    ∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h), eval A n ^ 2 ≤
      H.card * (B * M * (2*δ^2) + X^δ * l1 A ^ 2) := by
  refine (union_bound hh A).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  calc
    _ ≤ ∑ p ∈ primesUnder X δ, (B * M * fee X p + l1 A ^ 2) := by
      refine sum_le_sum fun p hp => ?_
      have hu := (abs_le.mp (gram_error X h (divCell p i) A)).2
      linarith only [hu, hw i hi p hp]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (fee_sum hx hd) (by positivity))
        (mul_le_mul_of_nonneg_right (primes_card hx) (sq_nonneg _))
end C47.Progression

#print axioms C47.Progression.fee_sum
#print axioms C47.Progression.small_loss
