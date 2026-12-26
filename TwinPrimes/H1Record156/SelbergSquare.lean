import TwinPrimes.H1Record156.SelbergMargin

/-! # A concrete weight and its ordinary progression discrepancy -/
namespace TwinPrimes.H1Record156.Selberg
open Finset
noncomputable section

def atom (p n : ℕ) : ℝ :=
  if ∃ r ∈ bad p, n ≡ p-r [MOD p] then -1 else a p

def feature (d : Finset ℕ) (n : ℕ) := ∏ p ∈ d, atom p n
def coeff (T : ℝ) (d : Finset ℕ) := ramp (T - ell d)
def root (N n : ℕ) := ∑ d ∈ (primesTo N).powerset, coeff (cutoff N) d * feature d n
def weight (N n : ℕ) : ℝ := root N n ^ 2

def good (D : Finset ℕ) (p : ℕ) := if p ∈ D then (a p)^2 else a p
def jump (D : Finset ℕ) (p : ℕ) := (if p ∈ D then (1:ℝ) else -1) - good D p
def mu (D : Finset ℕ) (p : ℕ) := if p ∈ D then a p else 0
def factor (D : Finset ℕ) (p n : ℕ) := if p ∈ D then (atom p n)^2 else atom p n

lemma atom_bad {p n h : ℕ} (hp : p.Prime) (hh : h ∈ h34Set) (hd : p ∣ n+h) :
    atom p n = -1 := by
  have he : n + h % p ≡ p - h % p + h % p [MOD p] := by
    rw [Nat.sub_add_cancel (Nat.mod_lt h hp.pos).le]
    exact ((Nat.ModEq.refl n).add (Nat.mod_modEq h p)).trans
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm)
  exact ite_eq_left ⟨h%p,mem_image.mpr ⟨h,hh,rfl⟩,he.add_right_cancel' _⟩

lemma bad_lt {p r : ℕ} (hp : p.Prime) (hr : r ∈ bad p) : r < p := by
  obtain ⟨h,_,rfl⟩ := mem_image.mp hr
  exact Nat.mod_lt _ hp.pos

lemma factor_split (D : Finset ℕ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    factor D p n = good D p + jump D p *
      (∑ r ∈ bad p, if n ≡ p-r [MOD p] then (1:ℝ) else 0) := by
  by_cases h : ∃ r ∈ bad p, n ≡ p-r [MOD p]
  · have ha : atom p n = -1 := by simp [atom,h]
    obtain ⟨r,hr,he⟩ := h
    rw [sum_eq_single_of_mem r hr]
    · by_cases hm : p ∈ D <;> simp [factor,ha,hm,jump,he]
    · intro s hs hne
      have hn : ¬ n ≡ p-s [MOD p] := by
        intro h'
        have ht := he.symm.trans h'
        have hr' := bad_lt hp hr
        have hs' := bad_lt hp hs
        have hh : r ≡ s [MOD p] := by
          apply Nat.ModEq.add_left_cancel' (p-s)
          rw [Nat.sub_add_cancel hs'.le]
          exact (ht.symm.add_right r).trans (by rw [Nat.sub_add_cancel hr'.le])
        exact hne (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hr',Nat.mod_eq_of_lt hs'] using hh.symm)
      simp [hn]
  · have hz : (∑ r ∈ bad p, if n ≡ p-r [MOD p] then (1:ℝ) else 0) = 0 := by
      exact sum_eq_zero fun r hr => by simp [show ¬ n ≡ p-r [MOD p] from fun e => h ⟨r,hr,e⟩]
    simp [hz,factor,good,atom,h]

private lemma local_id {x y : ℝ} (hx : 0 < x) (hxy : 0 < x-y) :
    y/(x-y) = (y/(x-y))^2 + (1 - (y/(x-y))^2)*(y/x) ∧
    0 = y/(x-y) + (-1 - y/(x-y))*(y/x) := by
  constructor <;> field_simp <;> ring

lemma mu_eq (D : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    mu D p = good D p + jump D p * ((bad p).card / (p:ℝ)) := by
  have ht : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq : (0:ℝ) < (p:ℝ)-(bad p).card := sub_pos.mpr (by exact_mod_cast (sizes hp).2.1)
  by_cases h : p ∈ D
  · simpa only [mu,good,jump,h,↓reduceIte,a] using (local_id ht hq).1
  · simpa only [mu,good,jump,h,↓reduceIte,a] using (local_id ht hq).2

def block (S D : Finset ℕ) (n : ℕ) := ∏ p ∈ S, factor D p n
def main (S D : Finset ℕ) := ∏ p ∈ S, mu D p
def residueSum (N q r : ℕ) (f : ℕ → ℝ) :=
  ∑ n ∈ Ico N (2*N), if n ≡ r [MOD q] then f n else 0

def residueError (N q r : ℕ) (S D : Finset ℕ) :=
  residueSum N q r (block S D) - (N:ℝ)/q * main S D

theorem error_step {S D : Finset ℕ} {p q : ℕ} (N r : ℕ) (hp : p.Prime)
    (hq : q.Coprime p) (hn : p ∉ S) :
    residueError N q r (insert p S) D = good D p * residueError N q r S D +
      jump D p * ∑ b ∈ bad p, residueError N (q*p) (Nat.chineseRemainder hq r (p-b)) S D := by
  let z (b : ℕ) := (Nat.chineseRemainder hq r (p-b)).val
  have hc (n b : ℕ) : n ≡ z b [MOD q*p] ↔ n ≡ r [MOD q] ∧ n ≡ p-b [MOD p] := by
    refine ⟨fun h => ?_, fun h => Nat.chineseRemainder_modEq_unique hq h.1 h.2⟩
    obtain ⟨h1,h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hq).mpr h
    exact ⟨h1.trans (Nat.chineseRemainder hq r (p-b)).property.1,
      h2.trans (Nat.chineseRemainder hq r (p-b)).property.2⟩
  have hv : residueSum N q r (block (insert p S) D) =
      good D p * residueSum N q r (block S D) + jump D p *
        ∑ b ∈ bad p, residueSum N (q*p) (z b) (block S D) := by
    unfold residueSum
    rw [sum_comm (s := bad p), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have he : block (insert p S) D n = factor D p n * block S D n := prod_insert hn
    simp_rw [hc]
    by_cases h : n ≡ r [MOD q]
    · simp only [h, true_and, ↓reduceIte, he, factor_split D hp n]
      rw [← sum_filter, ← sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      ring
    · simp [h]
  unfold residueError
  rw [hv, sum_sub_distrib, sum_const, nsmul_eq_mul, main, prod_insert hn, mu_eq D hp,Nat.cast_mul]
  unfold z main
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma local_cost (D : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    |good D p| + |jump D p| * (bad p).card ≤ 50000 := by
  have ha := a_pos hp
  have hb : ((bad p).card:ℝ) ≤ 34 := by exact_mod_cast (sizes hp).2.2
  have hq : (1:ℝ) ≤ (p:ℝ)-(bad p).card := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1 + (bad p).card ≤ p by have := (sizes hp).2.1; omega)
  have hu : a p ≤ 34 := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hq)).mpr (by linarith)
  have hg : |good D p| ≤ 1156 := by
    unfold good
    split
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · rw [abs_of_pos ha]; linarith
  have hj : |jump D p| ≤ 1157 := by
    refine (abs_sub _ _).trans ?_
    split <;> norm_num <;> linarith
  linarith only [hg,mul_le_mul hj hb (Nat.cast_nonneg _) (by norm_num)]

theorem residue_bound (N : ℕ) (S D : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (q r : ℕ) (hq : 0 < q) (hco : ∀ p ∈ S, q.Coprime p) :
    |residueError N q r S D| ≤ 50000^S.card := by
  induction S using Finset.induction_on generalizing q r with
  | empty =>
    simpa [residueError,residueSum,block,main,← sum_filter] using APWeight.count_error N r q hq
  | @insert p S hp ih =>
    have hpr := hS p (mem_insert_self _ _)
    have hcp := hco p (mem_insert_self _ _)
    have hs : ∀ s ∈ S, Nat.Prime s := fun s h => hS s (mem_insert_of_mem h)
    have hc : ∀ s ∈ S, q.Coprime s := fun s h => hco s (mem_insert_of_mem h)
    have hc' : ∀ s ∈ S, (q*p).Coprime s := by
      intro s h
      exact (hc s h).mul_left ((Nat.coprime_primes hpr (hs s h)).mpr
        (fun e => hp (e.symm ▸ h)))
    rw [error_step N r hpr hcp hp,card_insert_of_notMem hp,pow_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hb (b : ℕ) := ih hs (q*p) (Nat.chineseRemainder hcp r (p-b)) (Nat.mul_pos hq hpr.pos) hc'
    have hsum := (abs_sum_le_sum_abs (fun b =>
      residueError N (q*p) (Nat.chineseRemainder hcp r (p-b)) S D) (bad p)).trans
      (sum_le_sum (fun b _ => hb b))
    rw [sum_const,nsmul_eq_mul] at hsum
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hs q r hq hc) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hsum (abs_nonneg _))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (local_cost D hpr)
      (by positivity : (0:ℝ) ≤ 50000^S.card)]

end
#print axioms residue_bound
end TwinPrimes.H1Record156.Selberg
