import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Dist
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Core Frequency Reduction for Uniform Short Prime Gaps (`k = 48 -> 47`)

Consecutive prime gaps: counting starts, not pairs with a prescribed difference.
The two sieve estimates (`Lower` and `Upper`) are explicit assumptions; no
distribution or prime trace theorem is postulated as an axiom. See Song and Yue
ePrint 2026/1893, (49)-(52), and Lemma 4.32 for the 48 offsets.

@domain ShortGapFrequency
@role core-frequency-reduction
@status conditional
@requires none
@provides base, Admissible, patterns, origins, Rough, sites, Lower, Upper, Frequency, frequency47, frequency48
@combines-with AnalyticBridge47, UpperSieve47, NecessaryGaps47, WHCert48Bridge
-/
noncomputable section
open Finset Filter
open scoped Classical
namespace C47
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def baseList : List ℕ :=
  [0,6,8,14,18,24,26,48,50,54,56,60,66,68,74,78,80,84,90,96,98,104,110,116,
   120,126,134,138,144,150,158,164,168,176,180,186,188,194,200,204,206,210,
   216,224,228,230,234,236]

def base := baseList.toFinset

def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ a : ℕ, a < p ∧ ∀ t ∈ H, t % p ≠ a

def patterns (h : ℕ) :=
  ((range (h+1)).powersetCard 48).filter Admissible

def origins (X : ℝ) (h : ℕ) : Finset ℕ :=
  (range ⌈2*X⌉₊).filter fun n => X ≤ (n:ℝ) ∧ (n:ℝ) + h < 2*X

def Rough (X δ : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ m → X ^ δ < (p:ℝ)

def sites (X δ : ℝ) (n h : ℕ) :=
  (range (h+1)).filter fun t => Rough X δ (n+t)

def Two (n : ℕ) (H : Finset ℕ) : Prop :=
  ∃ i ∈ H, ∃ j ∈ H, i < j ∧ Nat.Prime (n+i) ∧ Nat.Prime (n+j)

def hits (X δ : ℝ) (h n : ℕ) (H : Finset ℕ) : Prop :=
  H ⊆ sites X δ n h ∧ Two n H

def starts (X : ℝ) (h : ℕ) : Finset ℕ :=
  (range ⌈2*X⌉₊).filter fun p => X ≤ (p:ℝ) ∧ Nat.Prime p ∧
    ∃ q : ℕ, p < q ∧ (q:ℝ) < 2*X ∧ q ≤ p+h ∧ Nat.Prime q ∧
      ∀ r : ℕ, p < r → r < q → ¬ Nat.Prime r

def Lower (X δ a : ℝ) (h : ℕ) : Prop :=
  ∀ H ∈ patterns h, a*X / Real.log X ^ 48 ≤
    (((origins X h).filter (fun n => hits X δ h n H)).card : ℝ)

def Upper (X δ b : ℝ) (h : ℕ) : Prop :=
  (↑(∑ n ∈ origins X h, (sites X δ n h).card.choose 49) : ℝ) ≤
    b * X * ((h:ℝ) / Real.log X) ^ 49

def Frequency (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
    c * (X / Real.log X) * ((h:ℝ) / Real.log X) ^ k ≤ (starts X h).card

def stepSize : ℕ := 237 * Nat.factorial 48

def incidence (X δ : ℝ) (h n : ℕ) : ℕ :=
  ((patterns h).filter (hits X δ h n)).card

def pairWindows (X : ℝ) (h : ℕ) : Finset ℕ :=
  (origins X h).filter fun n => Two n (range (h+1))

def diff (m₁ m₂ t₁ t₂ : ℕ) := Nat.dist (m₁*t₁^3) (m₂*t₂^3)

private theorem dvd_diff_iff (p a b : ℕ) :
    p ∣ Nat.dist a b ↔ (a:ZMod p) = (b:ZMod p) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

theorem local_collision {p : ℕ} [Fact p.Prime] (z v : ZMod p) (m₁ m₂ t₁ t₂ : ℕ)
    (hz : z ≠ 0) (hv : v ≠ 0)
    (h₁ : (m₁:ZMod p) * (t₁:ZMod p)^3 ≠ 0)
    (h₂ : (m₂:ZMod p) * (t₂:ZMod p)^3 ≠ 0) :
    z / ((m₁:ZMod p) * ((t₁:ZMod p)*v)^3) =
      z / ((m₂:ZMod p) * ((t₂:ZMod p)*v)^3) ↔ p ∣ diff m₁ m₂ t₁ t₂ := by
  have e₁ : (m₁:ZMod p) * ((t₁:ZMod p)*v)^3 ≠ 0 := by
    rw [mul_pow, ← mul_assoc]
    exact mul_ne_zero h₁ (pow_ne_zero _ hv)
  have e₂ : (m₂:ZMod p) * ((t₂:ZMod p)*v)^3 ≠ 0 := by
    rw [mul_pow, ← mul_assoc]
    exact mul_ne_zero h₂ (pow_ne_zero _ hv)
  rw [div_eq_div_iff e₁ e₂, mul_right_inj' hz, diff, dvd_diff_iff]
  simp only [Nat.cast_mul, Nat.cast_pow, mul_pow, ← mul_assoc]
  exact ⟨fun h => (mul_right_cancel₀ (pow_ne_zero 3 hv) h).symm,
    fun h => congrArg (fun x => x * v^3) h.symm⟩

theorem gcd_repair (s g m₁ m₂ t₁ t₂ : ℕ) (hs : s.Coprime g) (hg : 0 < g) :
    Nat.gcd (diff m₁ m₂ t₁ t₂) (s*g) ≤
      Nat.gcd (diff m₁ m₂ (g*t₁) (g*t₂)) s * g := by
  have hd : diff m₁ m₂ (g*t₁) (g*t₂) = g^3 * diff m₁ m₂ t₁ t₂ := by
    unfold diff
    rw [← Nat.dist_mul_left]
    congr 1 <;> ring
  rw [hd, (hs.symm.pow_left 3).gcd_mul_left_cancel, hs.gcd_mul]
  exact Nat.mul_le_mul_left _ (Nat.gcd_le_right _ hg)

theorem weighted_repair (s g m₁ m₂ t₁ t₂ : ℕ) (hs : s.Coprime g) (hg : 0 < g)
    (c : ℝ) (hc : 0 ≤ c) (u : ℝ)
    (hu : |u| ≤ c * Real.sqrt (Nat.gcd (diff m₁ m₂ t₁ t₂) (s*g) : ℝ)) :
    |u| ≤ c * Real.sqrt (Nat.gcd (diff m₁ m₂ (g*t₁) (g*t₂)) s : ℝ) *
      Real.sqrt (g : ℝ) := by
  refine hu.trans ?_
  have h := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr
    (gcd_repair s g m₁ m₂ t₁ t₂ hs hg))
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity)] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h hc

private theorem factor_product (n E : ℕ) (hsq : Squarefree n) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, if p ∣ E then (p : ℝ) else 1) = (Nat.gcd E n : ℝ) := by
  have hd : (n.primeFactors.filter (fun p => p ∣ E)) = (Nat.gcd E n).primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors, Nat.dvd_gcd_iff]
    have hn' := hn.ne'
    have he := (Nat.gcd_pos_of_pos_right E hn).ne'
    tauto
  rw [← Finset.prod_filter, hd, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (Nat.gcd_dvd_right E n))]

theorem common_product (s g m₁ m₂ t₁ t₂ : ℕ) (hs : s.Coprime g)
    (hsq : Squarefree (s*g)) (hn : 0 < s*g)
    (C : ℝ) (hc : 0 ≤ C) (w : ℕ → ℝ)
    (localBound : ∀ p ∈ (s*g).primeFactors,
      (w p)^2 ≤ C * p * (if p ∣ diff m₁ m₂ t₁ t₂ then (p:ℝ) else 1)) :
    (∏ p ∈ (s*g).primeFactors, w p)^2 ≤
      C^(s*g).primeFactors.card * ((s*g:ℕ):ℝ) *
      ((Nat.gcd (diff m₁ m₂ (g*t₁) (g*t₂)) s * g : ℕ):ℝ) := by
  rw [← Finset.prod_pow]
  refine (Finset.prod_le_prod (fun p _ => sq_nonneg (w p)) localBound).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_const,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq,
    factor_product _ _ hsq hn]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (gcd_repair s g m₁ m₂ t₁ t₂ hs (Nat.pos_of_mul_pos_left hn))) (by positivity)

private theorem cost_one (x A B : ℝ) (hx : 1 ≤ x) (hb : 0 ≤ B) :
    Real.sqrt x / x ^ 2 * (A * Real.sqrt x + B / Real.sqrt x) ≤
      (A+B) * x⁻¹ := by
  have hp : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hp
  calc
    _ = (A*x+B) / x^2 := by
      field_simp
      nlinarith [congrArg (fun y => A*y) (Real.sq_sqrt hp.le)]
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hx hb]

theorem harmonic_cost (N : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ i ∈ range N, Real.sqrt ((i:ℝ)+1) / ((i:ℝ)+1)^2 *
      (A * Real.sqrt ((i:ℝ)+1) + B / Real.sqrt ((i:ℝ)+1))) ≤
      (A+B) * (1 + Real.log N) := by
  calc
    _ ≤ ∑ i ∈ range N, (A+B) * ((i:ℝ)+1)⁻¹ := by
      exact sum_le_sum fun i _ => cost_one _ _ _ (by simp) hB
    _ = (A+B) * (harmonic N : ℝ) := by
      rw [← Finset.mul_sum, harmonic]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (add_nonneg hA hB)

theorem tail (n : ℕ) (hn : 49 ≤ n) : n.choose 48 ≤ 49 * n.choose 49 := by
  calc
    n.choose 48 ≤ n.choose 48 * (n-48) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := by rw [← Nat.choose_succ_right_eq, mul_comm]


private theorem window_start {X : ℝ} {h n : ℕ} (hn : n ∈ pairWindows X h) :
    ∃ p ∈ starts X h, n ∈ Icc (p-h) p := by
  obtain ⟨ho, ht⟩ := mem_filter.mp hn
  obtain ⟨hx, hx'⟩ := (mem_filter.mp ho).2
  obtain ⟨i, hi, j, hj, hij, hp, hq⟩ := ht
  have hj' := mem_range.mp hj
  let p := n+i
  have hp0 : n ≤ p := Nat.le_add_right _ _
  have hp1 : p < n+j := Nat.add_lt_add_left hij n
  have htop : ((n+h:ℕ):ℝ) < 2*X := by simpa using hx'
  have smaller : ∀ a : ℕ, a ≤ n+h → (a:ℝ) < 2*X :=
    fun a ha => lt_of_le_of_lt (Nat.cast_le.mpr ha) htop
  have he : ∃ q : ℕ, p < q ∧ Nat.Prime q := ⟨n+j,hp1,hq⟩
  have hmin : Nat.find he ≤ n+j := Nat.find_min' he ⟨hp1,hq⟩
  obtain ⟨hlt, hpr⟩ := Nat.find_spec he
  refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (smaller p (by omega))),
    hx.trans (Nat.cast_le.mpr hp0), hp, Nat.find he, hlt,
    smaller _ (by omega), by omega, hpr, ?_⟩, mem_Icc.mpr ⟨by omega, hp0⟩⟩
  exact fun r hr hrr hprime => Nat.find_min he hrr ⟨hr,hprime⟩

private theorem window_card (X : ℝ) (h : ℕ) :
    (pairWindows X h).card ≤ (h+1) * (starts X h).card := by
  calc
    _ ≤ ((starts X h).biUnion fun p => Icc (p-h) p).card :=
      card_le_card fun _ hmem => mem_biUnion.mpr (window_start hmem)
    _ ≤ ∑ p ∈ starts X h, (Icc (p-h) p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ starts X h, (h+1) := by
      refine sum_le_sum fun p _ => ?_
      rw [Nat.card_Icc]
      omega
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem incidence_one (X δ : ℝ) (h n : ℕ) :
    incidence X δ h n ≤ (if Two n (range (h+1)) then 1 else 0) +
      49 * (sites X δ n h).card.choose 49 := by
  let S := sites X δ n h
  have sub : (patterns h).filter (hits X δ h n) ⊆ S.powersetCard 48 := by
    intro H hH
    obtain ⟨ha,hb⟩ := mem_filter.mp hH
    exact mem_powersetCard.mpr ⟨hb.1, (mem_powersetCard.mp (mem_filter.mp ha).1).2⟩
  have hb : incidence X δ h n ≤ S.card.choose 48 := by
    simpa only [incidence, card_powersetCard] using card_le_card sub
  by_cases ht : 49 ≤ S.card
  · exact (hb.trans (tail _ ht)).trans (Nat.le_add_left _ _)
  have hc : S.card ≤ 48 := by omega
  have hl : incidence X δ h n ≤ 1 :=
    (hb.trans (Nat.choose_le_choose 48 hc)).trans (by rw [Nat.choose_self])
  by_cases htwo : Two n (range (h+1))
  · simp only [htwo, ↓reduceIte]
    exact hl.trans (Nat.le_add_right _ _)
  have hem : (patterns h).filter (hits X δ h n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro H hH
    obtain ⟨ha, _hs, i, hi, j, hj, hrest⟩ := mem_filter.mp hH
    have hh := (mem_powersetCard.mp (mem_filter.mp ha).1).1
    exact htwo ⟨i, hh hi, j, hh hj, hrest⟩
  simp [incidence, hem]

theorem finite_transfer (X δ : ℝ) (h : ℕ) :
    (∑ n ∈ origins X h, incidence X δ h n) ≤
      (h+1) * (starts X h).card + 49 * ∑ n ∈ origins X h, (sites X δ n h).card.choose 49 := by
  calc
    _ ≤ ∑ n ∈ origins X h, ((if Two n (range (h+1)) then 1 else 0) +
        49 * (sites X δ n h).card.choose 49) :=
      sum_le_sum fun n _ => incidence_one X δ h n
    _ = (pairWindows X h).card + 49 * ∑ n ∈ origins X h,
          (sites X δ n h).card.choose 49 := by
      rw [sum_add_distrib, ← mul_sum, pairWindows, card_filter]
    _ ≤ _ := Nat.add_le_add_right (window_card X h) _

private theorem double_count (X δ : ℝ) (h : ℕ) :
    (∑ n ∈ origins X h, incidence X δ h n) =
    ∑ H ∈ patterns h, ((origins X h).filter (fun n => hits X δ h n H)).card := by
  simp only [incidence, card_filter]
  exact sum_comm


private theorem base_card : base.card = 48 := by
  rw [base, List.toFinset_card_of_nodup (by decide +kernel)]
  rfl

private theorem base_bound (a : ℕ) (ha : a ∈ base) : a ≤ 236 := by
  have ht : ∀ i ∈ baseList, i ≤ 236 := by decide +kernel
  exact ht _ (List.mem_toFinset.mp ha)

private def misses : List ℕ :=
  [0,0,1,1,1,2,1,2,1,1,1,9,1,10,1,1,1,4,1,13,1,1,1,13,1,2,1,1,1,15,1,1,1,1,1,2,1,7,1,1,1,10,1,2,1,1,1,5,1]

private theorem base_mod (p : ℕ) (hp : Nat.Prime p) (h : p ≤ 48) :
    ∃ a : ℕ, a < p ∧ ∀ t ∈ base, t % p ≠ a := by
  have hh : ∀ q ∈ List.range 49, 2 ≤ q →
      (misses[q]?.getD 0) < q ∧ ∀ t ∈ baseList, t % q ≠ (misses[q]?.getD 0) := by
    decide +kernel
  obtain ⟨hl, hm⟩ := hh p (List.mem_range.mpr (by omega)) hp.two_le
  exact ⟨_, hl, fun t ht => hm t (List.mem_toFinset.mp ht)⟩

private theorem missing_large (H : Finset ℕ) (p : ℕ) (hp : H.card < p) :
    ∃ a : ℕ, a < p ∧ ∀ t ∈ H, t % p ≠ a := by
  by_contra! h
  have sub : range p ⊆ H.image (fun i => i%p) := by
    intro a ha
    obtain ⟨t, ht, he⟩ := h a (mem_range.mp ha)
    exact mem_image.mpr ⟨t,ht,he⟩
  have := (card_le_card sub).trans card_image_le
  rw [card_range] at this
  omega

private theorem step_large : 236 < stepSize :=
  Nat.le_mul_of_pos_right 237 (Nat.factorial_pos 48)

private def pos {m : ℕ} (f : ↥base → Fin m) (i : ↥base) : ℕ :=
  i.val + stepSize * (f i).val

private def spread {m : ℕ} (f : ↥base → Fin m) :=
  Finset.univ.image (pos f)

private theorem read_index {m : ℕ} (f : ↥base → Fin m) (i : ↥base) :
    pos f i % stepSize = i.val := by
  rw [pos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
    (lt_of_le_of_lt (base_bound _ i.property) step_large)]

private theorem read_eq {m : ℕ} (f k : ↥base → Fin m) (i j : ↥base)
    (h : pos f i = pos k j) : i = j := by
  apply Subtype.ext
  exact (read_index f i).symm.trans ((congrArg (· % stepSize) h).trans (read_index k j))

private theorem spread_inj (m : ℕ) : Function.Injective (spread (m := m)) := by
  intro f k e
  funext i
  have hm : pos f i ∈ spread k := e ▸ (mem_image_of_mem (pos f) (mem_univ i) :
    pos f i ∈ spread f)
  obtain ⟨j, _, hj⟩ := mem_image.mp hm
  have hj' := read_eq k f j i hj
  subst j
  unfold pos at hj
  exact Fin.ext ((Nat.eq_of_mul_eq_mul_left (lt_trans (by decide : 0 < 236) step_large)
    (Nat.add_left_cancel hj)).symm)

private theorem spread_pattern {h : ℕ} (hh : 236 ≤ h)
    (f : ↥base → Fin ((h-236)/stepSize+1)) : spread f ∈ patterns h := by
  have hcard : (spread f).card = 48 := by
    unfold spread
    rw [card_image_of_injective _ (fun i j he => read_eq f f i j he),
      card_univ, Fintype.card_coe, base_card]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hcard⟩,?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    have hl := (Nat.mul_le_mul_left stepSize
      (Nat.le_of_lt_succ (f i).isLt)).trans (Nat.mul_div_le (h-236) stepSize)
    have hi := base_bound _ i.property
    rw [mem_range, pos]
    omega
  · intro p hp
    by_cases hsmall : p ≤ 48
    · obtain ⟨a, ha, ham⟩ := base_mod p hp hsmall
      refine ⟨a, ha, ?_⟩
      intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      have hd : p ∣ stepSize := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hsmall) _
      have hz := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd (f i).val)
      rw [pos, Nat.add_mod, hz, add_zero, Nat.mod_mod]
      exact ham _ i.property
    · exact missing_large (spread f) p (by omega)

theorem pattern_count (h : ℕ) (hh : 236 ≤ h) :
    (h:ℝ)^48 ≤ ((stepSize:ℝ)+236)^48 * ((patterns h).card:ℝ) := by
  let m := (h-236)/stepSize+1
  have hcard : m^48 ≤ (patterns h).card := by
    have hi := card_le_card_of_injOn (s := (univ : Finset (↥base → Fin m)))
      (t := patterns h) spread (fun f _ => spread_pattern hh f)
      (spread_inj m).injOn
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, base_card] using hi
  have hstep : 0 < stepSize := lt_trans (by decide : 0 < 236) step_large
  have hh' : h ≤ (stepSize + 236) * m := by
    have hm := Nat.mod_add_div (h-236) stepSize
    have hr := Nat.mod_lt (h-236) hstep
    have haux : h ≤ stepSize * m + 236 := by
      dsimp [m]
      rw [Nat.mul_succ]
      omega
    rw [Nat.add_mul]
    exact haux.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)
  have hhR : (h:ℝ) ≤ ((stepSize:ℝ)+236) * (m:ℝ) := by exact_mod_cast hh'
  have hc : (m:ℝ)^48 ≤ ((patterns h).card:ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ (((stepSize:ℝ)+236)*m)^48 := pow_le_pow_left₀ (by positivity) hhR _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hc (by positivity)


private def scale : ℝ := ((stepSize:ℝ)+236)^48
private theorem scale_pos : 0 < scale := by unfold scale; positivity

private theorem incidence_lower {X δ a : ℝ} {h : ℕ} (hh : 236 ≤ h) (hx : 0 < X)
    (hl : 0 < Real.log X) (ha : 0 < a) (low : Lower X δ a h) :
    a / scale * X * ((h:ℝ)/Real.log X)^48 ≤
      (↑(∑ n ∈ origins X h, incidence X δ h n) : ℝ) := by
  have hc : (h:ℝ)^48 / scale ≤ ((patterns h).card:ℝ) :=
    (div_le_iff₀ scale_pos).mpr (by rw [mul_comm]; exact pattern_count h hh)
  calc
    _ = ((h:ℝ)^48 / scale) * (a*X / Real.log X ^ 48) := by
      rw [div_pow]; ring
    _ ≤ ((patterns h).card:ℝ) * (a*X / Real.log X ^ 48) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ∑ _H ∈ patterns h, a*X / Real.log X ^ 48 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [double_count, Nat.cast_sum]
      exact sum_le_sum low

private theorem short_bound {X δ a b : ℝ} {h : ℕ} (hh : 236 ≤ h) (hx : 0 < X)
    (hl : 0 < Real.log X) (ha : 0 < a) (_hb : 0 < b)
    (low : Lower X δ a h) (up : Upper X δ b h)
    (small : 98*b*((h:ℝ) / Real.log X) ≤ a/scale) :
    (a/scale/4) * (X / Real.log X) * ((h:ℝ)/Real.log X)^47 ≤
      ((starts X h).card:ℝ) := by
  let t := (h:ℝ) / Real.log X
  let P : ℝ := (starts X h).card
  let W : ℝ := ↑(∑ n ∈ origins X h, (sites X δ n h).card.choose 49)
  have he : a/scale * X * t^48 ≤ ((h:ℝ)+1) * P + 49 * W := by
    refine (incidence_lower hh hx hl ha low).trans ?_
    have hf := Nat.cast_le (α := ℝ) |>.mpr (finite_transfer X δ h)
    push_cast at hf
    simpa only [P, W, Nat.cast_sum] using hf
  have hw : 98 * W ≤ a/scale * X * t^48 := by
    have hu : W ≤ b * X * t^49 := up
    calc
      _ ≤ 98 * (b * X * t^49) := by gcongr
      _ = (98*b*t) * (X * t^48) := by ring
      _ ≤ a/scale * (X * t^48) :=
        mul_le_mul_of_nonneg_right small (by dsimp [t]; positivity)
      _ = _ := by ring
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hP : 0 ≤ P := by unfold P; positivity
  have hcount : a/scale * X * t^48 ≤ 4 * (h:ℝ) * P := by
    linarith only [he, hw, mul_le_mul_of_nonneg_right hh1 hP]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 * h by linarith)
  calc
    _ = a/scale * X * t^48 := by dsimp [t]; rw [div_pow, div_pow]; ring
    _ ≤ _ := hcount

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

theorem frequency47 (δ a b : ℝ) (_hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b)
    (sieve : ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 236 ≤ h → (h:ℝ) ≤ Real.log X →
      Lower X δ a h ∧ Upper X δ b h) :
    Frequency 47 := by
  have hA := div_pos ha scale_pos
  let c := min 1 (a/scale/(98*b))
  have hc : 0 < c := lt_min (by norm_num) (div_pos hA (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  refine ⟨a/scale/4 * (c/2)^47, by positivity, ?_⟩
  filter_upwards [sieve, eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (237/c))] with X hs hx hl
  have hlarge : 237 ≤ c*Real.log X := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hl
  have hlog : 0 < Real.log X := lt_of_lt_of_le (by positivity) hl
  have hx0 : 0 < X := lt_of_lt_of_le zero_lt_one hx
  intro h hh hhL
  obtain ⟨k,hk,hkh,hks,hkl⟩ := shrink _ c hc hc1 hlog hlarge h hh hhL
  obtain ⟨low,up⟩ := hs k hk ((Nat.cast_le.mpr hkh).trans hhL)
  have hsmall : 98*b*((k:ℝ)/Real.log X) ≤ a/scale := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 98*b)).mp (hks.trans (min_le_right _ _))
  calc
    _ = a/scale/4 * (X / Real.log X) * (c/2 * ((h:ℝ)/Real.log X))^47 := by
      rw [mul_pow]; ring
    _ ≤ a/scale/4 * (X / Real.log X) * ((k:ℝ)/Real.log X)^47 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkl _) (by positivity)
    _ ≤ _ := (short_bound hk hx0 hlog ha hb low up hsmall).trans
      (Nat.cast_le.mpr (starts_mono X hkh))

theorem frequency48 (h47 : Frequency 47) : Frequency 48 := by
  obtain ⟨c,hc,he⟩ := h47
  refine ⟨c,hc,?_⟩
  filter_upwards [he, eventually_ge_atTop (1:ℝ)] with X hX hx
  intro h hh hL
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hl := hp.trans_le hL
  have hx0 := zero_lt_one.trans_le hx
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (div_nonneg hp.le hl.le) ((div_le_iff₀ hl).mpr (by simpa using hL))
      (show 47 ≤ 48 by decide)) (by positivity)).trans (hX h hh hL)

end C47

#print axioms C47.pattern_count
#print axioms C47.frequency47
#print axioms C47.frequency48
