import TwinPrimes.ShortGapFrequency.BilinearForms47
import TwinPrimes.ShortGapFrequency.RowCount
import TwinPrimes.ShortGapFrequency.BoundaryTerms47

/-!
# Short-Interval Main Term and Weight Construction

Defines `mainTerm`, `remainder`, `Supported`, and `ShortInput` on short
intervals, deriving `WeightInput` (`weights_of_short`) and
`Frequency 47 ∧ Frequency 48` (`frequency_of_short`).

@domain ShortGapFrequency
@role short-interval-reduction
@status conditional
@requires BilinearForms47, RowCount, BoundaryTerms47
@provides mainTerm, remainder, retained, Supported, ShortInput, finite_lower, weights_of_short, frequency_of_short
@combines-with GapFromRows, BilinearForms47, BoundaryTerms47, RowCount
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open C47.Sieve

/-- Predicted prime contribution, minus the principal square and all small
prime losses. No prime counts on the long interval appear in this expression. -/
def mainTerm (X δ : ℝ) (h : ℕ) (H : NS) (A : Form) (T : ℕ → Form) :=
  forecast X h H A T -
    ((origins X h).card:ℝ) * gram unitCell A -
    47 * (∑ i ∈ H, ∑ p ∈ primesUnder X δ,
      ((origins X h).card:ℝ) * gram (divCell p i) A)

def remainder (X δ : ℝ) (H : NS) (A : Form) :=
  l1 A ^ 2 + 47 * ((H.card:ℝ) * (((primesUnder X δ).card:ℝ) * l1 A ^ 2))

def retained (X δ : ℝ) (h : ℕ) (H : NS) (A : Form) (n : ℕ) :=
  if H ⊆ sites X δ n h then eval A n ^ 2 else 0

def Supported (X J : ℝ) (h : ℕ) (H : NS) (A : Form) : Prop :=
  ∃ (Q D : ℕ) (F : (↥H → ℝ) → ℝ), 0 < Q ∧ (Q:ℝ) ≤ Real.log X ^ 1129 ∧
    1 ≤ D ∧ (D:ℝ) ≤ X^(1/3:ℝ) ∧ Profile H F J ∧
    (∀ n ∈ origins X h, eval A n = amplitude H (coeff X Q H F) n) ∧
    l1 A ≤ (Q:ℝ) * ((D:ℝ) * (harmonic D:ℝ)^48 * J)

def ShortInput (X δ C J : ℝ) (h : ℕ) : Prop :=
  ∀ H ∈ patterns h, ∃ (A : Form) (T : ℕ → Form),
    Supported X J h H A ∧
    4 * (C * X / Real.log X^48) ≤ mainTerm X δ h H A T ∧
    errors X h H A T ≤ C * X / Real.log X^48


lemma site_bound {X δ : ℝ} {h : ℕ} {H : NS} (hc : H.card = 48)
    (A : Form) (T : ℕ → Form) (n : ℕ) :
    cross H A T n - eval A n ^ 2 -
      47 * (if ¬ H ⊆ sites X δ n h then eval A n ^ 2 else 0) ≤
    retained X δ h H A n * (((C47.primeSites n H).card:ℝ) - 1) := by
  have hh : cross H A T n ≤ ((C47.primeSites n H).card:ℝ) * eval A n ^ 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    nlinarith only [sq_nonneg (eval A n - eval (T i) n)]
  by_cases hs : H ⊆ sites X δ n h
  · simp only [retained, hs, not_true_eq_false,↓reduceIte]
    linarith only [hh]
  · have hn : ((C47.primeSites n H).card:ℝ) ≤ 48 := by
      exact_mod_cast (card_le_card (filter_subset _ _) : (C47.primeSites n H).card ≤ H.card).trans_eq hc
    simp only [retained,hs,not_false_eq_true,↓reduceIte]
    linarith only [hh,mul_le_mul_of_nonneg_right hn (sq_nonneg (eval A n))]

lemma expand_losses {X δ : ℝ} {h : ℕ} {H : NS} (hh : H ⊆ range (h+1)) (A : Form) :
    ∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h), eval A n ^ 2 ≤
      (∑ i ∈ H, ∑ p ∈ primesUnder X δ,
        ((origins X h).card:ℝ)*gram (divCell p i) A) +
        (H.card:ℝ) * (((primesUnder X δ).card:ℝ) * l1 A ^ 2) := by
  refine (union_bound hh A).trans ?_
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h1 := (abs_le.mp (gram_error X h (divCell p i) A)).2
  linarith only [h1]

lemma small_remainder {X δ C : ℝ} {H : NS} (hx : 2 ≤ X) (hd : 0 < δ)
    (hc : H.card = 48) (A : Form)
    (hb : X^δ * l1 A ^ 2 ≤ (C * X / Real.log X ^ 48) / 100000000) :
    remainder X δ H A ≤ C * X / Real.log X ^ 48 := by
  have hx1 : 1 < X := by linarith
  have hu := (mul_le_mul_of_nonneg_right (primes_card (δ:=δ) hx1) (sq_nonneg (l1 A))).trans hb
  have hv := (le_mul_of_one_le_left (sq_nonneg (l1 A)) (Real.one_le_rpow hx1.le hd.le)).trans hb
  rw [remainder,hc]
  push_cast
  linarith only [hu,hv,sq_nonneg (l1 A)]

theorem finite_lower {X δ : ℝ} {h : ℕ} {H : NS} (hh : H ∈ patterns h)
    (A : Form) (T : ℕ → Form) :
    mainTerm X δ h H A T - errors X h H A T - remainder X δ H A ≤
      ∑ n ∈ origins X h, retained X δ h H A n * (((C47.primeSites n H).card:ℝ) - 1) := by
  have hp := mem_powersetCard.mp (mem_filter.mp hh).1
  have step := sum_le_sum (s:=origins X h) (fun n _ => site_bound (X:=X) (δ:=δ) (h:=h) hp.2 A T n)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_filter] at step
  unfold mainTerm remainder
  have hw := expand_losses (X:=X) (δ:=δ) hp.1 A
  exact le_trans (by linarith only [cross_lower X h H A T, mass_upper X h A, hw]) step

theorem weights_of_short (δ C J : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hc : 0 < C) (hj : 0 < J) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, ShortInput X δ C J h → WeightInput X δ C (cap δ J) h := by
  filter_upwards [eventual_edge hc hj hd',eventually_ge_atTop (2:ℝ)] with X he hx
  intro h hw H hh
  obtain ⟨A,T,⟨Q,D,F,hq,hql,hD,hdD,hf,ha,hA⟩,hm,he'⟩ := hw H hh
  have h48 := (mem_powersetCard.mp (mem_filter.mp hh).1).2
  have hr := small_remainder hx hd h48 A (he Q D hql hD hdD A hA)
  refine ⟨retained X δ h H A,?_,?_,?_,?_⟩
  · intro n hn
    unfold retained
    split <;> positivity
  · intro n hn hsite
    simp only [retained,hsite,↓reduceIte,ha n hn]
    exact amplitude_cap hx hd hj hf hn h48 hsite
  · exact le_trans (by linarith only [hm,he',hr]) (finite_lower hh A T)
  · have e : ∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h),
        retained X δ h H A n = 0 := by
      exact sum_eq_zero fun n hn => by simp [retained,(mem_filter.mp hn).2]
    have hx0 : 0 < X := by linarith
    rw [e,mul_zero]
    positivity

theorem frequency_of_short (δ C J : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hc : 0 < C) (hj : 0 < J)
    (hf : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
       ShortInput X δ C J h) : Frequency 47 ∧ Frequency 48 := by
  have hbox : 0 < maxBox δ := by unfold maxBox; positivity
  apply frequency_of_weights δ C (cap δ J) hd hc (by unfold cap; positivity)
  filter_upwards [hf,weights_of_short δ C J hd hd' hc hj] with X hu hw
  exact fun h hh hl => hw h (hu h hh hl)

end C47.Progression

#print axioms C47.Progression.finite_lower
#print axioms C47.Progression.weights_of_short
#print axioms C47.Progression.frequency_of_short
