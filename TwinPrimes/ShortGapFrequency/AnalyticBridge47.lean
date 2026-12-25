import TwinPrimes.ShortGapFrequency.Freq47Core

/-!
# Analytic Weight and Upper-Majorant Bridge (`k = 48 -> 47`)

Reduction of the two uniform estimates (`Lower` and `Upper`) to a weighted
excess (`WeightInput`), a bad-site loss bound, a bound on the retained weights,
and an upper sieve majorant with bounded mean (`UpperInput`). There is no
assertion here that these analytic inputs have been proved.

@domain ShortGapFrequency
@role analytic-weight-bridge
@status conditional
@requires Freq47Core
@provides primeSites, WeightInput, all49, UpperInput, from_weights, from_majorant, from_analytic_inputs
@combines-with Freq47Core, Completion49, UpperSieve47, LowerMoments
-/
noncomputable section
namespace C47
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

def primeSites (n : ℕ) (H : Finset ℕ) := H.filter (fun t => Nat.Prime (n+t))

def WeightInput (X δ A K : ℝ) (h : ℕ) : Prop :=
  ∀ H ∈ patterns h, ∃ w : ℕ → ℝ,
    (∀ n ∈ origins X h, 0 ≤ w n) ∧
    (∀ n ∈ origins X h, H ⊆ sites X δ n h → w n ≤ K) ∧
    2 * (A * X / Real.log X ^ 48) ≤
      ∑ n ∈ origins X h, w n * (((primeSites n H).card:ℝ) - 1) ∧
    47 * (∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h), w n) ≤
      A * X / Real.log X ^ 48

def all49 (h : ℕ) := (range (h+1)).powersetCard 49

def UpperInput (X δ B : ℝ) (h : ℕ) : Prop :=
  ∃ R : Finset ℕ → ℝ,
    (∀ H ∈ all49 h, (((origins X h).filter (fun n => H ⊆ sites X δ n h)).card : ℝ) ≤
      R H * (X / Real.log X ^ 49)) ∧
    (∑ H ∈ all49 h, R H) ≤ B * (h:ℝ)^49


private theorem two_of_card (n : ℕ) (H : Finset ℕ) (hc : 1 < (primeSites n H).card) :
    Two n H := by
  obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨hi',pi⟩ := mem_filter.mp hi
  obtain ⟨hj',pj⟩ := mem_filter.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,hi',j,hj',h,pi,pj⟩
  · exact ⟨j,hj',i,hi',h,pj,pi⟩

theorem from_weights {X δ A K : ℝ} {h : ℕ} (hK : 0 < K) (hw : WeightInput X δ A K h) :
    Lower X δ (A / (47*K)) h := by
  intro H hH
  obtain ⟨w, hw0, hwK, hex, hbad⟩ := hw H hH
  have hc := (mem_powersetCard.mp (mem_filter.mp hH).1).2
  have point : ∀ n ∈ origins X h,
      w n * (((primeSites n H).card:ℝ) - 1) ≤
        47 * (if ¬ H ⊆ sites X δ n h then w n else 0) +
        47*K * (if hits X δ h n H then 1 else 0) := by
    intro n hn
    have hc' : (primeSites n H).card ≤ 48 :=
      (card_filter_le _ _).trans hc.le
    have hp : ((primeSites n H).card:ℝ) ≤ 48 := by exact_mod_cast hc'
    have hmain : w n * (((primeSites n H).card:ℝ) - 1) ≤ 47 * w n := by
      nlinarith only [mul_le_mul_of_nonneg_left hp (hw0 n hn)]
    by_cases hsite : H ⊆ sites X δ n h
    · by_cases ht : Two n H
      · simp only [hits,hsite,ht,and_self,not_true_eq_false,↓reduceIte,mul_zero,
          zero_add,mul_one]
        exact hmain.trans (mul_le_mul_of_nonneg_left (hwK n hn hsite) (by norm_num))
      · have ho : (primeSites n H).card ≤ 1 :=
          le_of_not_gt fun ha => ht (two_of_card n H ha)
        have hor : ((primeSites n H).card:ℝ) ≤ 1 := by exact_mod_cast ho
        simp only [hits,hsite,ht,not_true_eq_false,and_false,↓reduceIte,mul_zero,add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hw0 n hn) (sub_nonpos.mpr hor)
    · simpa [hits,hsite] using hmain
  have hu := hex.trans (Finset.sum_le_sum point)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, sum_boole] at hu
  have hcnt : A * X / Real.log X ^ 48 ≤ 47*K *
      (((origins X h).filter (fun n => hits X δ h n H)).card : ℝ) := by
    linarith only [hu,hbad]
  rw [show A / (47*K) * X / Real.log X ^ 48 =
      A * X / Real.log X ^ 48 / (47*K) by ring]
  exact (div_le_iff₀ (by positivity : 0 < 47*K)).mpr (by simpa only [mul_comm (47*K)] using hcnt)

theorem from_majorant {X δ B : ℝ} {h : ℕ} (hx : 1 ≤ X) (hu : UpperInput X δ B h) :
    Upper X δ B h := by
  obtain ⟨R,hR,havg⟩ := hu
  have he (n : ℕ) : (sites X δ n h).card.choose 49 =
      ((all49 h).filter (fun H => H ⊆ sites X δ n h)).card := by
    rw [← card_powersetCard]
    congr 1
    ext H
    simp only [all49,mem_filter,mem_powersetCard]
    exact ⟨fun ⟨hs,hc⟩ => ⟨⟨hs.trans (filter_subset _ _),hc⟩,hs⟩,
      fun ⟨⟨_,hc⟩,hs⟩ => ⟨hs,hc⟩⟩
  have hd : (∑ n ∈ origins X h, (sites X δ n h).card.choose 49) =
      ∑ H ∈ all49 h, ((origins X h).filter (fun n => H ⊆ sites X δ n h)).card := by
    simp only [he,card_filter]
    exact sum_comm
  unfold Upper
  rw [hd,Nat.cast_sum]
  refine (sum_le_sum hR).trans ?_
  rw [← sum_mul]
  have hl := Real.log_nonneg hx
  have hx0 := zero_le_one.trans hx
  refine (mul_le_mul_of_nonneg_right havg (show 0 ≤ X / Real.log X ^ 49 by positivity)).trans ?_
  rw [div_pow]
  exact le_of_eq (by ring)

theorem from_analytic_inputs (δ A K B : ℝ) (hδ : 0 < δ)
    (hA : 0 < A) (hK : 0 < K) (hB : 0 < B)
    (inputs : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
      WeightInput X δ A K h ∧ UpperInput X δ B h) :
    Frequency 47 ∧ Frequency 48 := by
  have h47 : Frequency 47 := by
    apply frequency47 δ (A/(47*K)) B hδ (by positivity) hB
    filter_upwards [inputs, eventually_ge_atTop (1:ℝ)] with X hin hx
    intro h hh hhL
    obtain ⟨hw,hu⟩ := hin h hh hhL
    exact ⟨from_weights hK hw, from_majorant hx hu⟩
  exact ⟨h47,frequency48 h47⟩

end C47

#print axioms C47.from_weights
#print axioms C47.from_majorant
#print axioms C47.from_analytic_inputs
