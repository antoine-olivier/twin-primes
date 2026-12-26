import TwinPrimes.H1Record154.PairSum

/-!
A sufficient criterion involving divisibility alone. In the absence
of a short prime gap above M, all rough edges in this band are mixed.
Each surviving composite has at most one prime neighbour on either side.
Its two factors must themselves occupy separated slots.
-/
set_option autoImplicit false
namespace TwinPrimes.H1Record154
open Finset Filter TwinPrimes.H1Record156
noncomputable section

open scoped Classical in
def edges (M : ℕ) : Finset (ℕ × ℕ) :=
  ((band M) ×ˢ (Icc 1 77)).filter (fun e =>
    sifted M e.1 ∧ sifted M (e.1 + 2*e.2))

def capacity (M : ℕ) : ℕ :=
  let K := Nat.sqrt M / 156
  ((K+1)/2+1)*(K/2+1)

private def smallPrimes (M : ℕ) :=
  (Icc M (M+Nat.sqrt M)).filter Nat.Prime

private def pool (M : ℕ) :=
  ((smallPrimes M) ×ˢ (smallPrimes M)).filter fun p =>
    p.1 ≤ p.2 ∧ p.1+p.2 ≤ 2*M + Nat.sqrt M

private def products (M : ℕ) :=
  (pool M).image (fun p => p.1*p.2)

private theorem alone {M p q : ℕ} (h : ¬ShortPair M) (hp : M ≤ p) (hq : M ≤ q)
    (pp : p.Prime) (pq : q.Prime) (h1 : p ≤ q+154) (h2 : q ≤ p+154) : p = q := by
  rcases lt_trichotomy p q with hl | he | hg
  · exact (h ⟨p,q,hp,hl,pp,pq,by omega⟩).elim
  · exact he
  · exact (h ⟨q,p,hq,hg,pq,pp,by omega⟩).elim

private def tile (M : ℕ) (u : ℕ × ℕ) : ℕ × ℕ :=
  let i := (u.1-M)/156
  let j := (u.2-M)/156
  let K := Nat.sqrt M / 156
  if j ≤ K/2 then (i,j) else (K-j+1,i)

private theorem same_slot {M p q : ℕ} (hM : 206 ≤ M) (h : ¬ShortPair M)
    (hp : p ∈ smallPrimes M) (hq : q ∈ smallPrimes M)
    (he : (p-M)/156 = (q-M)/156) : p = q := by
  obtain ⟨hp',pp⟩ := mem_filter.mp hp
  obtain ⟨hq',pq⟩ := mem_filter.mp hq
  have hl := (mem_Icc.mp hp').1
  have hu := (mem_Icc.mp hq').1
  have op := pp.eq_two_or_odd.resolve_left (by omega)
  have oq := pq.eq_two_or_odd.resolve_left (by omega)
  change p % 2 = 1 at op
  change q % 2 = 1 at oq
  exact alone h hl hu pp pq (by omega) (by omega)

private theorem tile_info {M a b : ℕ} (he : (a,b) ∈ pool M) :
    a ∈ smallPrimes M ∧ b ∈ smallPrimes M ∧
    (a-M)/156 ≤ (b-M)/156 ∧ (a-M)/156 + (b-M)/156 ≤ Nat.sqrt M / 156 := by
  obtain ⟨hp,hq⟩ := mem_filter.mp he
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have h1 : M ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
  have h2 : M ≤ b := (mem_Icc.mp (mem_filter.mp hb).1).1
  change a ≤ b ∧ a+b ≤ 2*M + Nat.sqrt M at hq
  exact ⟨ha,hb,by omega,by omega⟩

private theorem pool_bound {M : ℕ} (hM : 206 ≤ M) (h : ¬ShortPair M) :
    (pool M).card ≤ capacity M := by
  have hinj : Set.InjOn (tile M) (pool M) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb,h1,h2⟩ := tile_info hab
    obtain ⟨hc,hd,h3,h4⟩ := tile_info hcd
    simp only [tile] at he
    have hh : (a-M)/156 = (c-M)/156 ∧ (b-M)/156 = (d-M)/156 := by
      split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
    exact Prod.ext (same_slot hM h ha hc hh.1) (same_slot hM h hb hd hh.2)
  rw [← card_image_of_injOn hinj]
  let K := Nat.sqrt M / 156
  have hsub : (pool M).image (tile M) ⊆
      (range ((K+1)/2+1)) ×ˢ (range (K/2+1)) := by
    intro u hu
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
    obtain ⟨_,_,h1,h2⟩ := tile_info hab
    simp only [tile,K]
    split <;> simp only [mem_product,mem_range] <;> constructor <;> omega
  refine (card_le_card hsub).trans ?_
  rw [card_product,card_range,card_range]
  exact le_rfl

private theorem product_mem {M n : ℕ} (hM : 206 ≤ M) (hl : M ≤ n)
    (hu : n ≤ roof M) (hr : sifted M n) (hp : ¬ n.Prime) : n ∈ products M := by
  obtain ⟨a,b,ha,hb,pa,pb,he,_⟩ := sifted_factors hM hl hu hr hp
  have ht := (Nat.mul_le_mul_right b ha).trans (he.le.trans hu)
  unfold roof at ht
  rw [← Nat.mul_add] at ht
  have hbt := Nat.le_of_mul_le_mul_left ht (by omega)
  have hs : a+b ≤ 2*M+Nat.sqrt M := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (ha.trans hb)
    have hprod : a*b ≤ M*M+M*Nat.sqrt M := he.le.trans hu
    rw [hi,hj] at hprod ⊢
    have hij : M*(i+j) ≤ M*Nat.sqrt M := by linarith only [hprod,Nat.zero_le (i*j)]
    have := Nat.le_of_mul_le_mul_left hij (by omega)
    omega
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨ha,hb.trans hbt⟩,pa⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.trans hb,hbt⟩,pb⟩⟩,hb,hs⟩,he⟩

private def chargeEdge (e : ℕ × ℕ) : Bool × ℕ :=
  if e.1.Prime then (true,e.1 + 2*e.2) else (false,e.1)

private theorem mixed {M x k : ℕ} (hM : 206 ≤ M) (h : ¬ShortPair M)
    (he : (x,k) ∈ edges M) :
    M ≤ x ∧ 1 ≤ k ∧ k ≤ 77 ∧ (x.Prime ↔ ¬ (x+2*k).Prime) ∧
      (chargeEdge (x,k)).2 ∈ products M := by
  classical
  obtain ⟨hs,rx,ry⟩ := mem_filter.mp he
  obtain ⟨hx,hk⟩ := mem_product.mp hs
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
  change M*M ≤ x at hl
  change x ≤ roof M - 154 at hu
  change 1 ≤ k at hk1
  change k ≤ 77 at hk2
  have hxM : M ≤ x := by nlinarith
  have hy : x+2*k ≤ roof M := by omega
  refine ⟨hxM,hk1,hk2,?_,?_⟩
  · constructor
    · exact fun px py => h ⟨x,x+2*k,hxM,by omega,px,py,by omega⟩
    · intro cy
      by_contra cx
      obtain ⟨p,q,h1,h2,h3,h4,h5⟩ := pair_descent hM hxM (by omega : x < x+2*k)
        (by omega) hy rx ry cx cy
      exact h ⟨p,q,h1,h2,h3,h4,by omega⟩
  · change (if x.Prime then (true,x+2*k) else (false,x)).2 ∈ products M
    split
    next px =>
      exact product_mem hM (by omega : M ≤ x+2*k) hy ry (fun py => h ⟨x,x+2*k,hxM,by omega,px,py,by omega⟩)
    next cx => exact product_mem hM hxM (by omega) rx cx

theorem edge_capacity {M : ℕ} (hM : 206 ≤ M) (h : ¬ShortPair M) :
    (edges M).card ≤ 2 * capacity M := by
  have hinj : Set.InjOn chargeEdge (edges M) := by
    rintro ⟨x,k⟩ hx ⟨y,l⟩ hy he
    obtain ⟨h1,h2,h3,h4,_⟩ := mixed hM h hx
    obtain ⟨g1,g2,g3,g4,_⟩ := mixed hM h hy
    change (if x.Prime then (true,x+2*k) else (false,x)) =
      (if y.Prime then (true,y+2*l) else (false,y)) at he
    split_ifs at he with px py py <;> simp only [Prod.mk.injEq, Bool.true_eq_false,
      Bool.false_eq_true, false_and, true_and] at he
    · have hxy := alone h h1 g1 px py (by omega) (by omega)
      exact Prod.ext hxy (show k = l by omega)
    · have pp : (x+2*k).Prime := by by_contra hn; exact px (h4.mpr hn)
      have pq : (y+2*l).Prime := by by_contra hn; exact py (g4.mpr hn)
      have heq := alone h (by omega) (by omega) pp pq (by omega) (by omega)
      exact Prod.ext he (show k = l by omega)
  rw [← card_image_of_injOn hinj]
  have sub : (edges M).image chargeEdge ⊆ (univ : Finset Bool) ×ˢ products M := by
    intro e he
    obtain ⟨⟨x,k⟩,hx,rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨mem_univ _,(mixed hM h hx).2.2.2.2⟩
  refine (card_le_card sub).trans ?_
  rw [card_product, show (univ : Finset Bool).card = 2 by decide]
  apply Nat.mul_le_mul_left
  exact card_image_le.trans (pool_bound hM h)

theorem of_many_edges
    (h : ∃ᶠ M in atTop, 2 * capacity M < (edges M).card) :
    primeGapLiminf ≤ (154 : EReal) := by
  apply primeGapLiminf_le_of_unbounded_pairs 154
  intro N
  obtain ⟨M,hl,hc⟩ := frequently_atTop.mp h (max N 206)
  have he : ShortPair M := by
    by_contra hn
    exact hc.not_ge (edge_capacity (by omega) hn)
  obtain ⟨p,q,hp,hpq⟩ := he
  exact ⟨p,q,by omega,hpq⟩

#print axioms edge_capacity
#print axioms of_many_edges
end
end TwinPrimes.H1Record154
