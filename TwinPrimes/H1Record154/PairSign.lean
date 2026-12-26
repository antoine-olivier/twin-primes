import TwinPrimes.H1Record154.FactorDescent

/-!
A linear Liouville sum on pairs. Its weights inspect divisors only.
For the twelve exceptional even shifts divisible by twelve, discard
left endpoints that are products of two factors differing by at most 78.
This removes every negative term and no pair of primes.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset Filter ArithmeticFunction TwinPrimes.H1Record156
noncomputable section

/-- All exceptional left endpoints lie in this explicit short list. -/
def nearProducts (M : ℕ) : Finset ℕ :=
  ((Icc M (M + Nat.sqrt M)) ×ˢ (Icc 1 39)).image
    (fun p : ℕ × ℕ => p.1 * (p.1 + 2*p.2))

theorem near_count (M : ℕ) :
    (nearProducts M).card ≤ (Nat.sqrt M + 1)*39 := by
  unfold nearProducts
  refine card_image_le.trans ?_
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  have h : M + Nat.sqrt M + 1 - M = Nat.sqrt M + 1 := by omega
  rw [h]

theorem outside_near {M p : ℕ} (hM : 206 ≤ M) (hp : p.Prime) :
    p ∉ nearProducts M := by
  intro h
  obtain ⟨⟨a,k⟩,hak,he⟩ := mem_image.mp h
  have ha := (mem_Icc.mp (mem_product.mp hak).1).1
  change M ≤ a at ha
  change a * (a + 2*k) = p at he
  exact Nat.not_prime_of_mul_eq he (by omega) (by omega) hp

theorem bad_pair_near {M x y : ℕ} (hM : 206 ≤ M) (hx : M ≤ x)
    (hxy : x < y) (hd : y ≤ x+154) (hy : y ≤ roof M)
    (rx : sifted M x) (ry : sifted M y) (cx : ¬ x.Prime) (cy : ¬ y.Prime) :
    x ∈ nearProducts M := by
  obtain ⟨a,b,c,d,ha,hac,hcd,hdb,hgap,pa,pb,pc,_,he,hf,hs⟩ :=
    rigid_products hM hx hxy hd hy rx ry cx cy
  have oa := pa.eq_two_or_odd.resolve_left (by omega)
  have ob := pb.eq_two_or_odd.resolve_left (by omega)
  have oc := pc.eq_two_or_odd.resolve_left (by omega)
  change a % 2 = 1 at oa
  change b % 2 = 1 at ob
  change c % 2 = 1 at oc
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hac
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hac.trans hcd)
  have hba : b = a+k+l := by omega
  have hk2 : 2 ≤ k := by omega
  have hkl : k*l ≤ 154 := by
    rw [hk,hl] at hf
    rw [hba] at he
    linarith only [hf,he,hd]
  have hkl' : k+l ≤ 79 := by
    have hl2 : 2 ≤ l := by omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk2
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl2
    rw [hi,hj] at hkl ⊢
    linarith only [hkl,Nat.zero_le (i*j)]
  have hau : a ≤ M + Nat.sqrt M := by
    have hl' := (Nat.mul_le_mul_right b ha).trans (he.le.trans (hxy.le.trans hy))
    unfold roof at hl'
    rw [← Nat.mul_add] at hl'
    have := Nat.le_of_mul_le_mul_left hl' (by omega)
    omega
  refine mem_image.mpr ⟨(a,(b-a)/2),mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hau⟩,
    mem_Icc.mpr ⟨?_,?_⟩⟩,?_⟩
  · change 1 ≤ (b-a)/2
    omega
  · change (b-a)/2 ≤ 39
    omega
  · change a * (a + 2*((b-a)/2)) = x
    rw [show a + 2*((b-a)/2) = b by omega, he]

def keepPair (M x y : ℕ) : Prop :=
  sifted M x ∧ sifted M y ∧ (12 ∣ y-x → x ∉ nearProducts M)

open scoped Classical in
def pairTerm (M x y : ℕ) : ℤ :=
  if keepPair M x y then -(liouville x + liouville y) else 0

private theorem prime_kept {M p : ℕ} (hM : M ≤ p) (hp : p.Prime) : sifted M p := by
  intro d hd hdv
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  rcases (Nat.dvd_prime hp).mp hdv with h | h <;> omega

private theorem parity_value {M m : ℕ} (hM : 206 ≤ M) (hm : M ≤ m)
    (hu : m ≤ roof M) (hr : sifted M m) :
    liouville m = if m.Prime then -1 else 1 := by
  have h := rough_hit (m := m) (z := M-1) (by omega)
    (by rw [Nat.sub_add_cancel (by omega)]; exact hu.trans_lt (roof_lt_cube hM))
    (fun d hd => hr d (mem_Ico.mpr (by obtain ⟨a,b⟩ := mem_Icc.mp hd; exact ⟨a,by omega⟩)))
  by_cases hp : m.Prime
  · simp [hit,hp] at h ⊢
    exact_mod_cast (show (liouville m : ℝ) = -1 by linarith)
  · simp [hit,hp] at h ⊢
    exact_mod_cast (show (liouville m : ℝ) = 1 by linarith)

theorem pairTerm_exact {M x y : ℕ} (hM : 206 ≤ M) (hx : M ≤ x)
    (hxy : x < y) (hd : y ≤ x+154) (hy : y ≤ roof M) :
    pairTerm M x y = if x.Prime ∧ y.Prime then 2 else 0 := by
  unfold pairTerm
  split
  next h =>
    obtain ⟨rx,ry,hex⟩ := h
    have hor : x.Prime ∨ y.Prime := by
      by_contra! h
      exact hex (composite_gap_dvd hM hx hxy hd hy rx ry h.1 h.2)
        (bad_pair_near hM hx hxy hd hy rx ry h.1 h.2)
    rw [parity_value hM hx (hxy.le.trans hy) rx, parity_value hM (hx.trans hxy.le) hy ry]
    split_ifs <;> first | omega | tauto
  next h =>
    rw [ite_eq_right]
    intro hp
    exact h ⟨prime_kept hx hp.1, prime_kept (hx.trans hxy.le) hp.2,
      fun _ => outside_near hM hp.1⟩

#print axioms near_count
#print axioms bad_pair_near
#print axioms pairTerm_exact
end
end TwinPrimes.H1Record154
