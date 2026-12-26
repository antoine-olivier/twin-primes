import TwinPrimes.H1Record154.RoughParity

/-!
Two distinct products in a short interval above M², both free of
divisors in [2,M), have rigid factorizations when both are composite.
For M ≥ 206 and interval length M floor(√M), the sums of the two
factors agree. Their larger prime factors then differ by at most 12.
-/

set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset Filter ArithmeticFunction TwinPrimes.H1Record156
noncomputable section

def sifted (M m : ℕ) : Prop := ∀ d ∈ Ico 2 M, ¬ d ∣ m

def roof (M : ℕ) : ℕ := M*M + M*Nat.sqrt M

private theorem factor (m : ℕ) (hm : 2 ≤ m) (hp : ¬ m.Prime) :
    ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a*b = m := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq hm).mp hp
  have ha' : 2 ≤ a := by
    by_contra! h
    interval_cases a <;> simp at he <;> omega
  have hb' : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp at he <;> omega
  exact ⟨a,b,ha',hb',he⟩

theorem roof_lt_cube {M : ℕ} (hM : 206 ≤ M) : roof M < M^3 := by
  have hs := Nat.sqrt_le M
  have ht : Nat.sqrt M ≤ M := by nlinarith
  unfold roof
  have hk := Nat.mul_le_mul_left M ht
  have hm := Nat.mul_le_mul_left (M*M) (show 3 ≤ M by omega)
  nlinarith

theorem sifted_factors {M m : ℕ} (hM : 206 ≤ M) (hm : M ≤ m)
    (hu : m ≤ roof M) (hr : sifted M m) (hp : ¬ m.Prime) :
    ∃ a b, M ≤ a ∧ a ≤ b ∧ a.Prime ∧ b.Prime ∧ a*b = m ∧ b ≤ a + Nat.sqrt M := by
  have large : ∀ d : ℕ, 2 ≤ d → d ∣ m → M ≤ d := by
    intro d hd hdiv
    by_contra! hlt
    exact hr d (mem_Ico.mpr ⟨hd,hlt⟩) hdiv
  have fac : ∀ a b, 2 ≤ a → 2 ≤ b → a*b = m → Nat.Prime a := by
    intro a b ha hb he
    by_contra hn
    obtain ⟨c,d,hc,hd,hcd⟩ := factor a ha hn
    have had : a ∣ m := ⟨b,he.symm⟩
    have hcl := large c hc (dvd_trans (show c ∣ a from ⟨d,hcd.symm⟩) had)
    have hdl := large d hd (dvd_trans (show d ∣ a from ⟨c,by rw [mul_comm,hcd]⟩) had)
    have hbl := large b hb ⟨a,by rw [mul_comm,he]⟩
    have hle := Nat.mul_le_mul (Nat.mul_le_mul hcl hdl) hbl
    rw [hcd,he] at hle
    exact (hu.trans_lt (roof_lt_cube hM)).not_ge (by
      simpa only [pow_succ,pow_zero,one_mul] using hle)
  obtain ⟨a,b,ha,hb,he⟩ : ∃ a b, 2 ≤ a ∧ a ≤ b ∧ a*b = m := by
    obtain ⟨x,y,hx,hy,he⟩ := factor m (by omega) hp
    rcases le_total x y with h | h
    · exact ⟨x,y,hx,h,he⟩
    · exact ⟨y,x,hy,h,(mul_comm y x).trans he⟩
  have hal := large a ha ⟨b,he.symm⟩
  refine ⟨a,b,hal,hb,fac a b ha (ha.trans hb) he,
    fac b a (ha.trans hb) ha ((mul_comm b a).trans he),he,?_⟩
  have hl := (Nat.mul_le_mul_right b hal).trans (he.le.trans hu)
  unfold roof at hl
  rw [← Nat.mul_add] at hl
  exact (Nat.le_of_mul_le_mul_left hl (by omega)).trans (by omega)

private theorem sums_le {M a b c d : ℕ} (hM : 206 ≤ M)
    (ha : M ≤ a) (hb : a ≤ b) (hc : c ≤ d) (hd : d ≤ c + Nat.sqrt M)
    (h : c*d ≤ a*b+154) : c+d ≤ a+b := by
  by_contra! hn
  have hsq := Nat.mul_le_mul (show a+b+1 ≤ c+d by omega) (show a+b+1 ≤ c+d by omega)
  have he : (d-c)*(d-c) ≤ M :=
    (Nat.mul_le_mul (show d-c ≤ Nat.sqrt M by omega)
      (show d-c ≤ Nat.sqrt M by omega)).trans (Nat.sqrt_le M)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hc
  rw [hu,Nat.add_sub_cancel_left] at he
  rw [hu] at hsq h
  nlinarith [sq_nonneg ((a : ℤ) - b)]

theorem rigid_products {M x y : ℕ} (hM : 206 ≤ M) (hx : M ≤ x)
    (hxy : x < y) (hd : y ≤ x+154) (hy : y ≤ roof M)
    (rx : sifted M x) (ry : sifted M y) (cx : ¬ x.Prime) (cy : ¬ y.Prime) :
    ∃ a b c d : ℕ, M ≤ a ∧ a ≤ c ∧ c ≤ d ∧ d < b ∧ b-d ≤ 12 ∧
      a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧ a*b = x ∧ c*d = y ∧ a+b = c+d := by
  obtain ⟨a,b,ha,hb,hpa,hpb,he,ht⟩ := sifted_factors hM hx (hxy.le.trans hy) rx cx
  obtain ⟨c,d,hc,hcd,hpc,hpd,hf,hu⟩ := sifted_factors hM (hx.trans hxy.le) hy ry cy
  have e1 := sums_le hM ha hb hcd hu (by omega)
  have e2 := sums_le hM hc hcd hb ht (by omega)
  have hs : a+b = c+d := by omega
  have hdb : d < b := by
    by_contra! h
    have hz : a = c+(d-b) := by omega
    have hz' : d = b+(d-b) := by omega
    have hp := Nat.mul_le_mul_right (d-b) (show c ≤ b by omega)
    nlinarith [congrArg (fun v => v*b) hz, congrArg (fun v => c*v) hz']
  have hu' : b ≤ d+12 := by
    by_contra! h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hdb.le
    have hca : c = a+k := by omega
    have hk' : 13 ≤ k := by omega
    rw [hk] at he
    rw [hca] at hf hcd
    nlinarith [Nat.mul_le_mul_left k hcd, Nat.mul_le_mul hk' hk']
  exact ⟨a,b,c,d,ha,by omega,hcd,hdb,by omega,hpa,hpb,hpc,hpd,he,hf,hs⟩

theorem pair_descent {M x y : ℕ} (hM : 206 ≤ M) (hx : M ≤ x)
    (hxy : x < y) (hd : y ≤ x+154) (hy : y ≤ roof M)
    (rx : sifted M x) (ry : sifted M y) (cx : ¬ x.Prime) (cy : ¬ y.Prime) :
    ∃ p q : ℕ, M ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q-p ≤ 12 := by
  obtain ⟨a,b,c,d,ha,hac,hcd,hdb,hgap,_,hb,_,hp,_,_,_⟩ :=
    rigid_products hM hx hxy hd hy rx ry cx cy
  exact ⟨d,b,by omega,hdb,hp,hb,hgap⟩

private theorem residue {p : ℕ} (hp : p.Prime) (hl : 206 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 := hp.eq_two_or_odd.resolve_left (by omega)
  change p % 2 = 1 at h2
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  omega

theorem composite_gap_dvd {M x y : ℕ} (hM : 206 ≤ M) (hx : M ≤ x)
    (hxy : x < y) (hd : y ≤ x+154) (hy : y ≤ roof M)
    (rx : sifted M x) (ry : sifted M y) (cx : ¬ x.Prime) (cy : ¬ y.Prime) :
    12 ∣ y-x := by
  obtain ⟨a,b,c,d,ha,hac,hcd,hdb,_,pa,pb,pc,pd,he,hf,hs⟩ :=
    rigid_products hM hx hxy hd hy rx ry cx cy
  have ra := residue pa (by omega)
  have rb := residue pb (by omega)
  have rc := residue pc (by omega)
  have rd := residue pd (by omega)
  have hkl : (6 ∣ c-a ∧ 2 ∣ d-a) ∨ (2 ∣ c-a ∧ 6 ∣ d-a) := by omega
  have heq : y-x = (c-a)*(d-a) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hac
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hac.trans hcd)
    have hba : b = a+k+l := by omega
    rw [hk,hl,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    rw [hk,hl] at hf
    rw [hba] at he
    apply Nat.sub_eq_of_eq_add
    nlinarith
  rw [heq]
  rcases hkl with ⟨h,k⟩ | ⟨h,k⟩
  · exact Nat.mul_dvd_mul h k
  · exact Nat.mul_dvd_mul h k

#print axioms composite_gap_dvd

#print axioms sifted_factors
#print axioms pair_descent
end
end TwinPrimes.H1Record154
