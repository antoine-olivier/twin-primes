import TwinPrimes.ShortGapFrequency.LowerBox

/-!
# Lower Sieve Moment Data and Weight Extraction

Defines `Profile`, `cap`, and `MomentData`, deriving `WeightInput`
(`from_moments`) and `Frequency 47 ∧ Frequency 48` (`frequency_of_moments`).

@domain ShortGapFrequency
@role lower-moments-bridge
@status conditional
@requires LowerBox
@provides coords, coeff, Profile, cap, MomentData, from_moments, frequency_of_moments
@combines-with Progressions, BilinearForms47, WHCert48Bridge, AnalyticBridge47
-/

noncomputable section
namespace C47.Sieve
open Finset Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def coords (X : ℝ) (H : NS) (d : Choice H) (i : ↥H) :=
  Real.log (size (d i.val i.property)) / Real.log X

def coeff (X : ℝ) (Q : ℕ) (H : NS) (F : (↥H → ℝ) → ℝ) (n : ℕ) (d : Choice H) :=
  if ∀ i ∈ H, (n+i).Coprime Q then
    (∏ i : ↥H, (-1:ℝ)^(d i.val i.property).card) * F (coords X H d)
  else 0

def Profile (H : NS) (F : (↥H → ℝ) → ℝ) (J : ℝ) : Prop :=
  (∀ x, |F x| ≤ J) ∧ (∀ x : ↥H → ℝ, ∀ i, 1 ≤ x i → F x = 0)

def cap (δ J : ℝ) := ((maxBox δ:ℝ) * J)^2

/- The scale M can vary with H and X. Bounds are for the same weights on
the same trimmed interval. Summing the cross terms only at prime positions
is the part that needs distribution of primes. -/
def MomentData (X δ C J : ℝ) (h : ℕ) : Prop :=
  ∀ H ∈ patterns h, ∃ (Q : ℕ) (F : (↥H → ℝ) → ℝ) (T : ℕ → ℕ → ℝ) (M : ℝ),
    0 < Q ∧ Profile H F J ∧ C * X / Real.log X ^ 48 ≤ M ∧
    let c := coeff X Q H F
    (∑ n ∈ origins X h, amplitude H c n ^ 2) ≤ (1 + 1/32000) * M ∧
    (1 + 3/16000) * M ≤ ∑ n ∈ origins X h, gain H c T n ∧
    47 * (∑ n ∈ (origins X h).filter (fun n => ¬ H ⊆ sites X δ n h),
      amplitude H c n ^ 2) ≤ M / 16000

lemma coeff_bound {X J : ℝ} {Q : ℕ} {H : NS} {F : (↥H → ℝ) → ℝ}
    (hj : 0 < J) (hf : Profile H F J) (n : ℕ) (d : Choice H) :
    |coeff X Q H F n d| ≤ J := by
  unfold coeff
  split
  · rw [abs_mul,Finset.abs_prod]
    simpa [abs_pow] using hf.1 (coords X H d)
  · simpa using hj.le

lemma coeff_support {X J : ℝ} {Q : ℕ} {H : NS} {F : (↥H → ℝ) → ℝ}
    (hx : 2 ≤ X) (hf : Profile H F J) (n : ℕ) (hn : X ≤ (n:ℝ)) :
    SmallSupport H n (coeff X Q H F n) := by
  intro d h he i hi p hp
  have hc : (d i hi) ⊆ (n+i).primeFactors := mem_powerset.mp (mem_pi.mp h i hi)
  have hh : Primes (d i hi) := fun q hq => Nat.prime_of_mem_primeFactors (hc hq)
  by_contra! hle
  have hdiv : p ∣ size (d i hi) := dvd_prod_of_mem _ hp
  have hsize := Nat.le_of_dvd (size_pos hh) hdiv
  have h3 : X ≤ (size (d i hi):ℝ) :=
    hn.trans (Nat.cast_le.mpr ((Nat.le_add_right n i).trans (hle.trans hsize)))
  have ht : 1 ≤ coords X H d ⟨i,hi⟩ :=
    (one_le_div (Real.log_pos (by linarith : 1 < X))).mpr (Real.log_le_log (by linarith) h3)
  exact he (by simp [coeff,hf.2 _ _ ht])

lemma amplitude_cap {X δ J : ℝ} {Q h n : ℕ} {H : NS} {F : (↥H → ℝ) → ℝ}
    (hx : 2 ≤ X) (hd : 0 < δ) (hj : 0 < J) (hf : Profile H F J)
    (hn : n ∈ origins X h) (hc : H.card = 48) (hr : H ⊆ sites X δ n h) :
    amplitude H (coeff X Q H F) n ^ 2 ≤ cap δ J := by
  have hb : |amplitude H (coeff X Q H F) n| ≤ (maxBox δ:ℝ) * J := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun d (_ : d ∈ box H n) =>
      coeff_bound (X:=X) (Q:=Q) hj hf n d)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (box_card hx hd hn hc hr)) hj.le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hb _

lemma normalize {r M : ℝ} (hr : 0 < r) (hm : r ≤ M)
    {X : ℝ} {H : NS} {h : ℕ} {c : ℕ → Choice H → ℝ} {T : ℕ → ℕ → ℝ}
    (hs : ∀ n ∈ origins X h, SmallSupport H n (c n))
    (h1 : (∑ n ∈ origins X h, amplitude H c n ^ 2) ≤ (1 + 1/32000) * M)
    (h2 : (1 + 3/16000)*M ≤ ∑ n ∈ origins X h, gain H c T n) :
    2 * (r/16000) ≤ ∑ n ∈ origins X h, (r/M * amplitude H c n ^ 2) *
      (((primeSites n H).card:ℝ) - 1) := by
  have hp := hr.trans_le hm
  have hex : 2 * (M/16000) ≤ ∑ n ∈ origins X h,
      amplitude H c n ^ 2 * (((primeSites n H).card:ℝ) - 1) := by
    have hv := h2.trans (sum_le_sum (fun n hn => gain_le c T n (hs n hn)))
    simp only [mul_sub,mul_one,sum_sub_distrib]
    linarith only [hv,h1,hp]
  calc
    _ = r/M * (2*(M/16000)) := by field_simp
    _ ≤ _ := by
      simp only [mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hex (div_nonneg hr.le hp.le)

theorem from_moments {X δ C J : ℝ} {h : ℕ} (hx : 2 ≤ X) (hd : 0 < δ)
    (hc : 0 < C) (hj : 0 < J) (hm : MomentData X δ C J h) :
    WeightInput X δ (C/16000) (cap δ J) h := by
  intro H hh
  have hh48 := (mem_powersetCard.mp (mem_filter.mp hh).1).2
  obtain ⟨Q,F,T,M,_,hf,hm0,h1,h2,hb⟩ := hm H hh
  let c := coeff X Q H F
  let r := C * X / Real.log X ^ 48
  have hx0 : 0 < X := by linarith
  have hl := Real.log_pos (by linarith : 1 < X)
  have hr : 0 < r := by unfold r; positivity
  have hp := hr.trans_le hm0
  have ha : 0 ≤ r/M := div_nonneg hr.le hp.le
  have ha1 : r/M ≤ 1 := (div_le_one hp).mpr hm0
  have he : C/16000 * X / Real.log X ^ 48 = r/16000 := by unfold r; ring
  refine ⟨fun n => r/M * amplitude H c n ^ 2,fun n _ => mul_nonneg ha (sq_nonneg _),?_,?_,?_⟩
  · intro n hn hs
    exact (mul_le_of_le_one_left (sq_nonneg _) ha1).trans
      (amplitude_cap hx hd hj hf hn hh48 hs)
  · rw [he]
    exact normalize (H:=H) (c:=c) (T:=T) hr hm0
      (fun n hn => coeff_support hx hf n (mem_filter.mp hn).2.1) h1 h2
  · rw [he, ← mul_sum, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hb ha).trans_eq (by field_simp)

theorem frequency_of_moments (δ C J : ℝ) (hd : 0 < δ) (hc : 0 < C) (hj : 0 < J)
    (hm : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
      MomentData X δ C J h) : Frequency 47 ∧ Frequency 48 := by
  have hc' : 0 < C / 16000 := by positivity
  have hbox : 0 < maxBox δ := by unfold maxBox; positivity
  have hk : 0 < cap δ J := by unfold cap; positivity
  apply frequency_of_weights δ _ _ hd hc' hk
  filter_upwards [hm,eventually_ge_atTop (2:ℝ)] with X hX hx
  exact fun h hh hl => from_moments hx hd hc hj (hX h hh hl)

end C47.Sieve

#print axioms C47.Sieve.from_moments
#print axioms C47.Sieve.frequency_of_moments
