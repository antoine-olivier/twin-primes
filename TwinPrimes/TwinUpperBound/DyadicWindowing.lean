import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
@domain: TwinUpperBound
@role: theorem
@status: unconditional
@requires: Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics, Mathlib.Data.Nat.Prime.Basic, Mathlib.Order.LiminfLimsup
@provides: twins, window, count, localCount, mainTerm, LocalUpper, dyadic, one_step, global_error, global_eventually, global_limsup, dyadic_to_global
@combines-with: LocalWindowTransfer, SingularSeriesEndpoints, SignedWindowIdentity
-/

open Filter Topology
noncomputable section
namespace TwinPrimes.TwinUpperBound.DyadicWindowing

/- Extra §1. Index an actual pair by its larger prime n. The global count
includes n = x. The open dyadic window requires x/2 < n-2 and n < x. -/
def twins (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter fun n => n.Prime ∧ (n - 2).Prime

def window (x : ℝ) : Finset ℕ :=
  (twins x).filter fun n => x / 2 < (n : ℝ) - 2 ∧ (n : ℝ) < x

def count (x : ℝ) : ℝ := (twins x).card
def localCount (x : ℝ) : ℝ := (window x).card

theorem dyadic (x : ℝ) (hx : 0 ≤ x) :
    count x ≤ count (x / 2) + localCount x + 3 := by
  let edge := insert ⌊x⌋₊ (Finset.Icc (⌊x / 2⌋₊ + 1) (⌊x / 2⌋₊ + 2))
  have small : edge.card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  have cover : twins x ⊆ twins (x / 2) ∪ window x ∪ edge := by
    intro n hn
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hn
    have hnf : n ≤ ⌊x⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simp only [Finset.mem_union, edge, Finset.mem_insert, Finset.mem_Icc]
    by_cases h : n ≤ ⌊x / 2⌋₊
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h), hp⟩))
    by_cases k : n ≤ ⌊x / 2⌋₊ + 2
    · exact Or.inr (Or.inr ⟨by omega, k⟩)
    by_cases t : n = ⌊x⌋₊
    · exact Or.inr (Or.inl t)
    have h2 : (n : ℝ) < ⌊x⌋₊ := by exact_mod_cast lt_of_le_of_ne hnf t
    have h3 : (⌊x / 2⌋₊ : ℝ) + 3 ≤ n := by
      exact_mod_cast (show ⌊x / 2⌋₊ + 3 ≤ n by omega)
    exact Or.inl (Or.inr (Finset.mem_filter.mpr
      ⟨hn, by linarith [Nat.lt_floor_add_one (x / 2)], h2.trans_le (Nat.floor_le hx)⟩))
  have b := Finset.card_le_card cover
  have c := Finset.card_union_le (twins (x / 2) ∪ window x) edge
  have d := Finset.card_union_le (twins (x / 2)) (window x)
  unfold count localCount
  exact_mod_cast (show (twins x).card ≤ (twins (x / 2)).card + (window x).card + 3 by omega)

def mainTerm (S x : ℝ) : ℝ := S * x / Real.log x ^ 2

theorem main_pos {S x : ℝ} (hS : 0 < S) (hx : 1 < x) : 0 < mainTerm S x := by
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos hx
  unfold mainTerm
  positivity

theorem constant_error (S K : ℝ) :
    Tendsto (fun x => K / mainTerm S x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have h' := h.const_mul (K / S)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards with x
  simp only [mainTerm, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem half_ratio (S : ℝ) (hS : 0 < S) :
    Tendsto (fun x => mainTerm S (x / 2) / mainTerm S x) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow 2
  have r := (tendsto_const_nhds (x := (1 / 2 : ℝ))).div hh (by norm_num)
  norm_num at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos (show 1 < x by linarith)
  have hl2 := Real.log_pos (show 1 < x / 2 by linarith)
  rw [Real.log_div hx'.ne' (by norm_num)] at hl2
  change (1 / 2 : ℝ) / (1 - Real.log 2 / Real.log x) ^ 2 = _
  unfold mainTerm
  rw [Real.log_div hx'.ne' (by norm_num), show 1 - Real.log 2 / Real.log x = (Real.log x - Real.log 2) / Real.log x by rw [sub_div, div_self hl.ne']]
  field_simp

/-- Local estimates with arbitrary slack, as in Extra (1). -/
def LocalUpper (S c : ℝ) : Prop :=
  ∀ d > c, ∀ᶠ x in atTop, localCount x ≤ d * (mainTerm S x / 2)

theorem one_step {S c d : ℝ} (hS : 0 < S) (h : LocalUpper S c) (hd : c < d) :
    ∀ᶠ x in atTop, count x ≤ count (x / 2) + d * mainTerm S x - d * mainTerm S (x / 2) := by
  obtain ⟨b, hb, hbd⟩ := exists_between hd
  have t := (((half_ratio S hS).const_mul d).add_const (b / 2)).add (constant_error S 3)
  have lim := t.eventually (gt_mem_nhds (show d * (1 / 2) + b / 2 + 0 < d by linarith))
  filter_upwards [h b hb, lim, eventually_gt_atTop 1] with x hw hr hx
  change d * (mainTerm S (x / 2) / mainTerm S x) + b / 2 + 3 / mainTerm S x < d at hr
  have hm := main_pos hS hx
  have q := (mul_lt_mul_of_pos_right hr hm)
  rw [add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hm.ne', div_mul_cancel₀ _ hm.ne'] at q
  linarith [dyadic x (by linarith)]

theorem global_error {S c d : ℝ} (hS : 0 < S) (hc : 0 ≤ c)
    (h : LocalUpper S c) (hd : c < d) :
    ∃ K : ℝ, ∀ x : ℝ, 0 ≤ x → count x ≤ d * mainTerm S x + K := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (one_step hS h hd)
  refine ⟨max a 2 + 1, ?_⟩
  have aux (n : ℕ) : ∀ x : ℝ, ⌊x⌋₊ = n → 0 ≤ x →
      count x ≤ d * mainTerm S x + (max a 2 + 1) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x ex hx
      by_cases cut : x ≤ max a 2
      · have ctr : count x ≤ (⌊x⌋₊ : ℝ) + 1 := by
          unfold count twins
          exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
        have hd' := hc.trans hd.le
        have hn : 0 ≤ d * mainTerm S x := by unfold mainTerm; positivity
        linarith [Nat.floor_le hx]
      · have big : 2 < x := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge cut)
        have eq : ⌊x / 2⌋₊ < n := by
          rw [← ex, Nat.floor_lt (by linarith : 0 ≤ x / 2)]
          linarith [Nat.lt_floor_add_one x]
        have ind := ih _ eq (x / 2) rfl (by linarith)
        have step := ha x ((le_max_left a 2).trans (lt_of_not_ge cut).le)
        linarith
  exact fun x hx => aux _ x rfl hx

theorem global_eventually {S c : ℝ} (hS : 0 < S) (hc : 0 ≤ c)
    (h : LocalUpper S c) (e : ℝ) (he : c < e) :
    ∀ᶠ x in atTop, count x / mainTerm S x < e := by
  obtain ⟨d, hd, hde⟩ := exists_between he
  obtain ⟨K, hK⟩ := global_error hS hc h hd
  have t := (constant_error S K).eventually (gt_mem_nhds (sub_pos.mpr hde))
  filter_upwards [t, eventually_gt_atTop (1 : ℝ)] with x he' hx
  have hm := main_pos hS hx
  have hk := (div_lt_iff₀ hm).mp he'
  apply (div_lt_iff₀ hm).mpr
  linarith [hK x (by linarith)]

theorem global_limsup {S c : ℝ} (hS : 0 < S) (hc : 0 ≤ c)
    (h : LocalUpper S c) :
    limsup (fun x => count x / mainTerm S x) atTop ≤ c := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro e he
  refine limsup_le_of_le ?_ ((global_eventually hS hc h e he).mono fun _ ht => ht.le)
  refine isCoboundedUnder_le_of_eventually_le (atTop : Filter ℝ) (x := (0 : ℝ)) ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  exact div_nonneg (by unfold count; positivity) (main_pos hS hx).le

/-- Use a real-valued limsup on the left only with its upper boundedness
hypothesis, to exclude the default value of an unbounded supremum. -/
theorem dyadic_to_global {S c : ℝ} (hS : 0 < S) (hc : 0 ≤ c)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun x => localCount x / (mainTerm S x / 2)))
    (hw : limsup (fun x => localCount x / (mainTerm S x / 2)) atTop ≤ c) :
    limsup (fun x => count x / mainTerm S x) atTop ≤ c := by
  apply global_limsup hS hc
  intro d hd
  filter_upwards [eventually_lt_of_limsup_lt (hw.trans_lt hd) hb,
    eventually_gt_atTop (1 : ℝ)] with x hw' hx
  exact (div_lt_iff₀ (half_pos (main_pos hS hx))).mp hw' |>.le

#print axioms dyadic_to_global
end TwinPrimes.TwinUpperBound.DyadicWindowing
