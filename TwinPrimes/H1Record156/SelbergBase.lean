import TwinPrimes.H1Record156.SelbergKernel
import Mathlib.NumberTheory.Harmonic.Bounds

namespace TwinPrimes.H1Record156.Selberg
open Finset
noncomputable section

def smooth (P : Finset ℕ) (N : ℕ) := (Icc 1 N).filter (fun n => n.primeFactors ⊆ P)
def term (x : ℝ) (n : ℕ) := (n:ℝ)⁻¹ * ramp (x - Real.log n)
def sm (P : Finset ℕ) (N : ℕ) (x : ℝ) := ∑ n ∈ smooth P N, term x n

lemma sm_mono (P : Finset ℕ) (N : ℕ) : Monotone (sm P N) := by
  intro x y h
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (sub_le_sub h le_rfl)) (by positivity)

lemma sm_decomp (P : Finset ℕ) (N : ℕ) {p : ℕ} (hp : p.Prime) (x : ℝ) :
    sm (insert p P) N x ≤ sm P N x + (p:ℝ)⁻¹ * sm (insert p P) N (x - Real.log p) := by
  let Q := insert p P
  let S := smooth Q N
  let f (n : ℕ) := n / p
  have hf (n : ℕ) (hn : n ∈ S.filter (fun n => p ∣ n)) : f n ∈ S := by
    obtain ⟨hn,hpn⟩ := mem_filter.mp hn
    obtain ⟨hn,hsub⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have hpos : 0 < f n := Nat.div_pos (Nat.le_of_dvd hl hpn) hp.pos
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, (Nat.div_le_self _ _).trans hu⟩, ?_⟩
    intro q hq
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact hsub (Nat.mem_primeFactors.mpr ⟨hpr, hd.trans (Nat.div_dvd_of_dvd hpn), Nat.ne_of_gt hl⟩)
  have hn : S.filter (fun n => ¬ p ∣ n) ⊆ smooth P N := by
    intro n h
    obtain ⟨hn,hnd⟩ := mem_filter.mp h
    obtain ⟨hi,hs⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hi,fun q hq => ?_⟩
    rcases mem_insert.mp (hs hq) with rfl | hq'
    · exact (hnd (Nat.mem_primeFactors.mp hq).2.1).elim
    · exact hq'
  have hinj : Set.InjOn f ↑(S.filter (fun n => p ∣ n)) := by
    intro n hn m hm he
    exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
      ((congrArg (fun z => p*z) he).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))
  unfold sm
  rw [← sum_filter_add_sum_filter_not S (fun n => p ∣ n), add_comm]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg hn
    (fun n _ _ => mul_nonneg (by positivity) (le_max_left _ _))) ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf)
    (fun n _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_max_left _ _))))
  rw [sum_image hinj]
  refine sum_le_sum fun n hn => le_of_eq ?_
  have hpos := (mem_Icc.mp (mem_filter.mp (hf n hn)).1).1
  have he : n = p * f n := (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm
  conv_lhs => rw [he]
  have hfp : (0:ℝ) < f n := by exact_mod_cast (show 0 < f n from hpos)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [term,term,Nat.cast_mul, Real.log_mul hp0.ne' hfp.ne', ← sub_sub, mul_inv, mul_assoc]

lemma sm_bound {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (N : ℕ) (x : ℝ) :
    sm P N x ≤ row P ∅ x := by
  induction P using Finset.induction_on generalizing x with
  | empty =>
    have hs : smooth ∅ N ⊆ {1} := by
      intro n hn
      obtain ⟨hi,he⟩ := mem_filter.mp hn
      have hl := (mem_Icc.mp hi).1
      rw [mem_singleton]
      by_contra hne
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
      exact notMem_empty p (he (Nat.mem_primeFactors.mpr ⟨hp,hd,Nat.ne_of_gt hl⟩))
    have hu := sum_le_sum_of_subset_of_nonneg (f := term x) hs
      (fun n _ _ => mul_nonneg (by positivity) (le_max_left _ _))
    simpa [sm,row,normalizer,portion,ell,term] using hu
  | @insert p P hp ih =>
    have hpr := hP p (mem_insert_self _ _)
    have hq : ∀ q ∈ P, Nat.Prime q := fun q h => hP q (mem_insert_of_mem h)
    have hp1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp0 : (0:ℝ) < p := by linarith
    have hlog := Real.log_nonneg hp1.le
    let y := x-Real.log p
    have h1 := sm_decomp P N hpr y
    have h2 := sm_mono (insert p P) N (sub_le_self y hlog)
    have h3 : (p:ℝ)⁻¹ * sm (insert p P) N y ≤ odds p * row P ∅ y := by
      rw [odds,one_div, inv_mul_eq_div, inv_mul_eq_div,
        div_le_div_iff₀ hp0 (sub_pos.mpr hp1)]
      have hh := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hp0.le)
      have hh' : sm (insert p P) N y ≤ row P ∅ y + (p:ℝ)⁻¹ * sm (insert p P) N y :=
        h1.trans (add_le_add (ih hq y) hh)
      have hm := mul_le_mul_of_nonneg_left hh' hp0.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hp0.ne', one_mul] at hm
      linarith only [hm]
    refine (sm_decomp P N hpr x).trans ((add_le_add (ih hq x) h3).trans ?_)
    rw [row_insert hp,prob, ite_eq_right (notMem_empty _), odds]
    unfold y
    have hne := (sub_pos.mpr hp1).ne'
    apply le_of_eq
    field_simp
    ring

lemma harmonic_ramp (x : ℝ) (N : ℕ) :
    ramp x ^ 2 ≤ 2 * (∑ n ∈ Icc 1 N, term x n) + ramp (x - harmonic N)^2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),harmonic_succ,Rat.cast_add,Rat.cast_inv,
      Rat.cast_natCast, ← sub_sub, mul_add, add_assoc]
    refine ih.trans (add_le_add le_rfl ?_)
    have hl := log_add_one_le_harmonic n
    have hm : ramp (x - harmonic n) ≤ ramp (x - Real.log ↑(n+1)) :=
      max_le_max le_rfl (sub_le_sub le_rfl hl)
    have aux (a b : ℝ) (hb : 0 ≤ b) : ramp a ^ 2 ≤ 2 * (b * ramp a) + ramp (a-b)^2 := by
      unfold ramp
      rcases le_total a 0 with h|h
      · rw [max_eq_left h]; nlinarith [sq_nonneg (max 0 (a-b))]
      rw [max_eq_right h]
      rcases le_total (a-b) 0 with h'|h'
      · rw [max_eq_left h']; nlinarith
      rw [max_eq_right h']; nlinarith [sq_nonneg b]
    exact (aux _ _ (by positivity)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) (by norm_num)) le_rfl)

def primesTo (N : ℕ) := (Icc 1 N).filter Nat.Prime

theorem row_base {T : ℝ} {N : ℕ} (hN : T ≤ (harmonic N : ℝ)) {x : ℝ} (hx : x ≤ T)
    {z : ℝ} (hz : 0 ≤ z) : z*x - z^2/2 ≤ row (primesTo N) ∅ x := by
  have hs : smooth (primesTo N) N = Icc 1 N := by
    refine filter_eq_self.mpr fun n hn q hq => ?_
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,
      (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2⟩,hp⟩
  have hb := harmonic_ramp x N
  rw [show ramp (x - harmonic N) = 0 from max_eq_left (sub_nonpos.mpr (hx.trans hN))] at hb
  refine le_trans ?_ (sm_bound (P := primesTo N) (fun _ hp => (mem_filter.mp hp).2) N x)
  rw [sm,hs]
  have hle : x ≤ ramp x := le_max_right _ _
  nlinarith only [hb,sq_nonneg (z - ramp x),mul_le_mul_of_nonneg_left hle hz]

end
#print axioms row_base
end TwinPrimes.H1Record156.Selberg
