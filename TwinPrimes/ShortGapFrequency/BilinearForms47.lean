import TwinPrimes.ShortGapFrequency.SieveDefect47
import TwinPrimes.ShortGapFrequency.PrimeRows

/-!
# Bilinear Form Conditions and Moment Extraction

Isolates the finite bilinear form conditions (`Shape`, `Family`) on residue
classes, separating them from the prime distribution error, and deduces
`MomentData`, `WeightInput`, and `Frequency 47 ∧ Frequency 48`.

@domain ShortGapFrequency
@role bilinear-forms-reduction
@status conditional
@requires SieveDefect47, PrimeRows
@provides Shape, Family, obtain_moments, obtain_weights, frequency_of_forms
@combines-with ShortInterval47, LowerMoments, SieveDefect47, PrimeRows
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open C47.Sieve

/-- Conditions purely on the chosen finite forms and their residue classes.
The prime distribution error is kept separate. -/
structure Shape (X δ C J B : ℝ) (h : ℕ) (H : Finset ℕ)
    (A : Form) (T : ℕ → Form) (M : ℝ) : Prop where
  scale : C * X / Real.log X ^ 48 ≤ M
  model : ∃ (Q : ℕ) (F : (↥H → ℝ) → ℝ), 0 < Q ∧ Profile H F J ∧
    ∀ n ∈ origins X h, eval A n = amplitude H (coeff X Q H F) n
  diagonal : ((origins X h).card:ℝ) * gram unitCell A ≤ (1+1/64000) * M
  margin : (1+7/32000) * M ≤ forecast X h H A T
  defect : uniformDefect X δ M B h H A
  boundary : X^δ * l1 A ^ 2 ≤ M / 100000000

def Family (X δ C J B : ℝ) (h : ℕ) :=
  ∀ H ∈ patterns h, ∃ (A : Form) (T : ℕ → Form) (M : ℝ),
    Shape X δ C J B h H A T M ∧ errors X h H A T ≤ M/32000

theorem obtain_moments {X δ C J B : ℝ} {h : ℕ} (hx : 2 ≤ X) (hd : 0 < δ)
    (hc : 0 < C) (hb : 0 ≤ B) (hsmall : 2*B*δ^2 ≤ 1/100000000)
    (hf : Family X δ C J B h) : MomentData X δ C J h := by
  intro H hH
  obtain ⟨A,T,M,hs,he⟩ := hf H hH
  obtain ⟨Q,F,hq,hp,ha⟩ := hs.model
  let c := coeff X Q H F
  have hx1 : 1 < X := by linarith
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos hx1
  have hm := lt_of_lt_of_le (by positivity : 0 < C*X / Real.log X ^ 48) hs.scale
  have hbor := hs.boundary
  have h1 : l1 A ^ 2 ≤ M / 100000000 :=
    (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_rpow hx1.le hd.le)).trans hbor
  have hcard := mem_powersetCard.mp (mem_filter.mp hH).1
  have hme (n : ℕ) (hn : n ∈ origins X h) : cross H A T n =
      gain H c (fun n i => eval (T i) n) n := by
    refine sum_congr rfl fun i hi => ?_
    have hsupport : SmallSupport H n (c n) := coeff_support hx hp n (mem_filter.mp hn).2.1
    rw [at_prime c hi hsupport, ha n hn]
  refine ⟨Q,F,(fun n i => eval (T i) n),M,hq,hp,hs.scale,?_,?_,?_⟩
  · have hh := mass_upper X h A
    have hu := hs.diagonal
    have hv := sum_congr (s₁:=origins X h) rfl
      (fun n hn => congrArg (fun x : ℝ => x^2) (ha n hn))
    rw [← hv]
    linarith only [hh,hu,h1,hm]
  · rw [← sum_congr rfl hme]
    exact le_trans (by linarith only [hs.margin,he,hm]) (cross_lower X h H A T)
  · have hloss := small_loss hx1 hd hm.le hb hcard.1 A hs.defect
    rw [hcard.2] at hloss
    push_cast at hloss
    have hdiff := mul_le_mul_of_nonneg_right hsmall hm.le
    have hv : (∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h), eval A n ^ 2) =
        ∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h), amplitude H c n ^ 2 :=
      sum_congr rfl fun n hn => congrArg (fun x : ℝ => x^2) (ha n (mem_filter.mp hn).1)
    rw [hv] at hloss
    linarith only [hloss,hdiff,hbor,hm]

theorem obtain_weights {X δ C J B : ℝ} {h : ℕ} (hx : 2 ≤ X) (hd : 0 < δ)
    (hc : 0 < C) (hj : 0 < J) (hb : 0 ≤ B) (hsmall : 2*B*δ^2 ≤ 1/100000000)
    (hf : Family X δ C J B h) : WeightInput X δ (C/16000) (cap δ J) h := by
  exact from_moments hx hd hc hj (obtain_moments hx hd hc hb hsmall hf)

theorem frequency_of_forms (δ C J B : ℝ) (hd : 0 < δ) (hc : 0 < C) (hj : 0 < J)
    (hb : 0 ≤ B) (hsmall : 2*B*δ^2 ≤ 1/100000000)
    (hf : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
       Family X δ C J B h) : Frequency 47 ∧ Frequency 48 := by
  apply frequency_of_moments δ C J hd hc hj
  filter_upwards [hf,eventually_ge_atTop (2:ℝ)] with X hX hx
  exact fun h hh hl => obtain_moments hx hd hc hb hsmall (hX h hh hl)

end C47.Progression

#print axioms C47.Progression.obtain_moments
#print axioms C47.Progression.obtain_weights
#print axioms C47.Progression.frequency_of_forms
