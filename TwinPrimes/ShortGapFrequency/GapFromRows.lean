import TwinPrimes.ShortGapFrequency.ShortInterval47

/-!
# Averaged Short-Gap Frequency from Row-Form Inputs

Defines `net`, `joint`, `overload`, and `AverageInput`, proving that uniform
averaged lower bounds yield `Frequency 47 ∧ Frequency 48` (`average_frequency`).

@domain ShortGapFrequency
@role averaged-row-frequency
@status conditional
@requires ShortInterval47
@provides net, joint, overload, AverageInput, average_frequency
@combines-with WHCert48Bridge, ShortInterval47, UpperSieve47
-/

noncomputable section
namespace C47.Progression
open Filter Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open C47.Sieve

def net (X δ : ℝ) (h : ℕ) (H : NS) (A : Form) (T : ℕ → Form) :=
  mainTerm X δ h H A T - errors X h H A T - remainder X δ H A

def joint (X δ : ℝ) (h : ℕ) (A : NS → Form) (T : NS → ℕ → Form) :=
  ∑ H ∈ patterns h, net X δ h H (A H) (T H)

def overload (X δ : ℝ) (h : ℕ) :=
  ∑ n ∈ origins X h, (sites X δ n h).card.choose 49

def AverageInput (X δ J c : ℝ) (h : ℕ) :=
  ∃ (A : NS → Form) (T : NS → ℕ → Form),
    (∀ H ∈ patterns h, Supported X J h H (A H)) ∧
    c * X * ((h:ℝ) / Real.log X)^48 ≤ joint X δ h A T / (47 * cap δ J)

lemma hit_upper {X δ J : ℝ} (hx : 2 ≤ X) (hd : 0 < δ) (hj : 0 < J)
    {h : ℕ} {H : NS} (hh : H ∈ patterns h) (A : Form)
    (hs : Supported X J h H A) {n : ℕ} (hn : n ∈ origins X h) :
    retained X δ h H A n * (((C47.primeSites n H).card:ℝ) - 1) ≤
      if hits X δ h n H then 47 * cap δ J else 0 := by
  obtain ⟨Q,D,F,hq,hql,hD,hdD,hf,ha,hA⟩ := hs
  have hc := (mem_powersetCard.mp (mem_filter.mp hh).1).2
  by_cases hr : H ⊆ sites X δ n h
  · have hb : eval A n ^ 2 ≤ cap δ J := by
      rw [ha n hn]
      exact amplitude_cap hx hd hj hf hn hc hr
    simp only [retained,hr,↓reduceIte]
    by_cases ht : Two n H
    · have h48 : ((C47.primeSites n H).card:ℝ) ≤ 48 := by
        exact_mod_cast (card_le_card (filter_subset _ _) : (C47.primeSites n H).card ≤ H.card).trans_eq hc
      rw [ite_eq_left (show hits X δ h n H from ⟨hr,ht⟩)]
      exact (mul_le_mul_of_nonneg_left (show ((C47.primeSites n H).card:ℝ)-1 ≤ 47 by linarith)
        (sq_nonneg _)).trans (by linarith only [hb])
    · have ht1 : (C47.primeSites n H).card ≤ 1 := by
        by_contra! h
        obtain ⟨i,hi,j,hj',hne⟩ := one_lt_card.mp h
        obtain ⟨hi,pi⟩ := mem_filter.mp hi
        obtain ⟨hj',pj⟩ := mem_filter.mp hj'
        rcases lt_or_gt_of_ne hne with e|e
        · exact ht ⟨i,hi,j,hj',e,pi,pj⟩
        · exact ht ⟨j,hj',i,hi,e,pj,pi⟩
      simp only [hits,ht,and_false,↓reduceIte]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (by exact_mod_cast ht1))
  · simp [retained,hits,hr]

lemma total_upper {X δ J : ℝ} (hx : 2 ≤ X) (hd : 0 < δ) (hj : 0 < J)
    (h : ℕ) (A : NS → Form) (T : NS → ℕ → Form)
    (hs : ∀ H ∈ patterns h, Supported X J h H (A H)) :
    joint X δ h A T / (47 * cap δ J) ≤
      ((h:ℝ)+1) * ((starts X h).card:ℝ) + 49 * (overload X δ h:ℝ) := by
  have hbox : 0 < maxBox δ := by unfold maxBox; positivity
  have hk : 0 < 47 * cap δ J := by unfold cap; positivity
  have he : joint X δ h A T ≤ 47 * cap δ J * (↑(∑ n ∈ origins X h, incidence X δ h n):ℝ) := by
    refine le_trans (sum_le_sum (s:=patterns h) (fun H hh =>
      finite_lower (X:=X) (δ:=δ) hh (A H) (T H))) ?_
    rw [sum_comm,Nat.cast_sum,mul_sum]
    refine sum_le_sum fun n hn => ?_
    refine le_trans (sum_le_sum (s:=patterns h) (fun H hh =>
      hit_upper hx hd hj hh (A H) (hs H hh) hn)) ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (finite_transfer X δ h)
  refine ((div_le_iff₀ hk).mpr (by rw [mul_comm]; exact he)).trans ?_
  push_cast at hu
  simpa only [overload,Nat.cast_sum] using hu

theorem gap_bound {X δ J : ℝ} (hx : 2 ≤ X) (hd : 0 < δ) (hj : 0 < J)
    (h : ℕ) (A : NS → Form) (T : NS → ℕ → Form)
    (hs : ∀ H ∈ patterns h, Supported X J h H (A H)) :
    (joint X δ h A T / (47 * cap δ J) - 49 * (overload X δ h:ℝ)) / ((h:ℝ)+1) ≤
      ((starts X h).card:ℝ) := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [total_upper hx hd hj h A T hs]
private theorem starts_mono (X : ℝ) {k h : ℕ} (hk : k ≤ h) :
    (starts X k).card ≤ (starts X h).card := by
  apply card_le_card
  intro p hp
  obtain ⟨hm,hx,pr,q,lt,hq,d,rest⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,hx,pr,q,lt,hq,d.trans (Nat.add_le_add_left hk p),rest⟩

private theorem shrink (L c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hL : 0 < L)
    (hl : 237 ≤ c*L) (h : ℕ) (hh : 236 ≤ h) (hhL : (h:ℝ) ≤ L) :
    ∃ k : ℕ, 236 ≤ k ∧ k ≤ h ∧ (k:ℝ)/L ≤ c ∧
      c/2 * ((h:ℝ)/L) ≤ (k:ℝ)/L := by
  have hf : 236 ≤ ⌊c*L⌋₊ :=
    Nat.le_floor (by norm_num; linarith)
  have hp := Nat.floor_le (mul_nonneg hc.le hL.le)
  have hb := Nat.lt_floor_add_one (c*L)
  by_cases he : h ≤ ⌊c*L⌋₊
  · refine ⟨h,hh,le_rfl,(div_le_iff₀ hL).mpr ((Nat.cast_le.mpr he).trans hp),?_⟩
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  · refine ⟨_,hf,(lt_of_not_ge he).le,(div_le_iff₀ hL).mpr hp,?_⟩
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hL.le
    linarith only [hb,hl,mul_le_mul_of_nonneg_left hhL hc.le]

theorem average_frequency (δ J c : ℝ) (hd : 0 < δ) (hj : 0 < J) (hc : 0 < c)
    (hf : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
       AverageInput X δ J c h) : Frequency 47 ∧ Frequency 48 := by
  obtain ⟨b,hb,hu⟩ := upper_sieve δ hd
  let z := min 1 (c/(98*b))
  have hz : 0 < z := lt_min (by norm_num) (div_pos hc (by positivity))
  have hz1 : z ≤ 1 := min_le_left _ _
  suffices hh : Frequency 47 from ⟨hh,frequency48 hh⟩
  refine ⟨c/4 * (z/2)^47, by positivity, ?_⟩
  filter_upwards [hf,hu,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (237/z))] with X hw hb' hx hl
  have hlarge : 237 ≤ z*Real.log X := by
    rw [mul_comm]
    exact (div_le_iff₀ hz).mp hl
  have hlog : 0 < Real.log X := lt_of_lt_of_le (by positivity) hl
  have hx0 : 0 < X := by linarith
  intro h hh hhL
  obtain ⟨k,hk,hkh,hks,hkl⟩ := shrink _ z hz hz1 hlog hlarge h hh hhL
  have hle := (Nat.cast_le.mpr hkh).trans hhL
  obtain ⟨A,T,hs,hm⟩ := hw k hk hle
  have hup := from_majorant (by linarith : 1 ≤ X) (hb' k hk hle)
  have he := hm.trans (total_upper hx hd hj k A T hs)
  let t := (k:ℝ)/Real.log X
  have ht : 0 ≤ t := by unfold t; positivity
  have hw' : 98 * (overload X δ k:ℝ) ≤ c * X * t^48 := by
    have hu' : (overload X δ k:ℝ) ≤ b * X * t^49 := hup
    have hsmall : 98*b*t ≤ c := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 98*b)).mp (hks.trans (min_le_right _ _))
    calc
      _ ≤ 98 * (b * X * t^49) := by linarith only [hu']
      _ = (98*b*t) * (X*t^48) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ X*t^48)).trans_eq (by ring)
  have hh1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hcount : c*X*t^48 ≤ 4 * (k:ℝ) * ((starts X k).card:ℝ) := by
    unfold t at *
    linarith only [he, hw', mul_le_mul_of_nonneg_right hh1 (Nat.cast_nonneg (α:=ℝ) (starts X k).card)]
  refine le_trans ?_ (Nat.cast_le (α:=ℝ) |>.mpr (starts_mono X hkh))
  calc
    _ = c/4 * (X/Real.log X) * (z/2*((h:ℝ)/Real.log X))^47 := by rw [mul_pow]; ring
    _ ≤ c/4 * (X/Real.log X) * t^47 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkl _) (by positivity)
    _ ≤ _ := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*k by linarith)
      exact le_trans (le_of_eq (show 4*(k:ℝ) * (c/4*(X/Real.log X)*t^47) =
        c * X * t^48 by unfold t; rw [div_pow,div_pow]; ring)) hcount

end C47.Progression

#print axioms C47.Progression.gap_bound
#print axioms C47.Progression.average_frequency
