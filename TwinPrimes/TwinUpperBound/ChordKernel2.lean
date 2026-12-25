import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Mathlib.Algebra.Order.Field.Basic
@provides: Box, Valid, bound, tent, bottom, top, twice, update, inheritBox, insertAt, pair_bound, range_tent, reflected, step, inherit_valid, unconditional, initial
@combines-with: ChordQuadrature, ChordKernel1, ChordKernel3
-/

/- The inherited envelope in checks/kernel.py. Work in mesh units.
The entries L,H,T,O,M correspond to low,high,twice,other,mn.
Two points are paired by reflection in the full box. -/
namespace TwinPrimes.TwinUpperBound.ChordKernel2
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Box (K : Type*) where
  L : K
  H : K
  T : K
  O : K
  M : K

/-- Strengthen the last assertion to allow all later losing candidates. -/
def Valid (b : Box K) (u v : K) : Prop :=
  b.L ≤ u ∧ b.L ≤ v ∧ u ≤ b.H ∧ v ≤ b.H ∧
  (b.O ≤ b.M → max u b.M + max v b.M ≤ b.T)

def bound (b : Box K) := if b.M < b.O then 2*b.H else b.T

theorem pair_bound {b : Box K} {u v : K} (h : Valid b u v) :
    u+v ≤ bound b := by
  obtain ⟨_,_,p,q,r⟩ := h
  unfold bound
  split
  · linarith
  · exact (add_le_add (le_max_left _ _) (le_max_left _ _)).trans (r (le_of_not_gt (by assumption)))

def tent (n z : K) := min (n+z) (2*n-3*z)
def bottom (n x l : K) := min (tent n x) (tent n (x+l))
def top (n x l : K) := min (min (n+x+l) (2*n-3*x)) (5*n/4)
def twice (n x l : K) := min (2*(n+x)+l) (4*n-6*x-3*l)

theorem range_tent {n x l z : K} (a : x ≤ z) (b : z ≤ x+l) :
    bottom n x l ≤ tent n z ∧ tent n z ≤ top n x l := by
  have p := (min_le_left (tent n x) (tent n (x+l))).trans (min_le_left _ _)
  have q := (min_le_right (tent n x) (tent n (x+l))).trans (min_le_right _ _)
  have r : tent n z ≤ n+z := min_le_left _ _
  have s : tent n z ≤ 2*n-3*z := min_le_right _ _
  constructor
  · unfold bottom
    exact le_min (by linarith) (by linarith)
  · exact le_min (le_min (by linarith) (by linarith)) (by linarith)

theorem reflected {n x l z w : K} (h : z+w = 2*x+l) :
    tent n z + tent n w ≤ twice n x l := by
  have a : tent n z ≤ n+z := min_le_left _ _
  have b : tent n w ≤ n+w := min_le_left _ _
  have c : tent n z ≤ 2*n-3*z := min_le_right _ _
  have d : tent n w ≤ 2*n-3*w := min_le_right _ _
  exact le_min (by linarith) (by linarith)

def update (b : Box K) (L H T M : K) : Box K :=
  if b.H < H then ⟨L,H,T,b.H,M⟩ else ⟨L,b.H,b.T,max b.O H,b.M⟩

theorem step {b : Box K} {u v U V A B L H T M : K}
    (h : Valid b u v) (lu : L ≤ U) (lv : L ≤ V)
    (hu : U ≤ max u A) (hv : V ≤ max v B)
    (a : M ≤ A ∧ A ≤ H) (c : M ≤ B ∧ B ≤ H) (d : A+B ≤ T) :
    Valid (update b L H T M) U V := by
  obtain ⟨_,_,p,q,r⟩ := h
  unfold update
  split
  · rename_i e
    refine ⟨lu,lv,hu.trans (max_le (p.trans e.le) a.2),
      hv.trans (max_le (q.trans e.le) c.2), ?_⟩
    change b.H ≤ M → max U M + max V M ≤ T
    intro g
    exact (add_le_add (max_le (hu.trans (max_le (p.trans (g.trans a.1)) le_rfl)) a.1)
      (max_le (hv.trans (max_le (q.trans (g.trans c.1)) le_rfl)) c.1)).trans d
  · rename_i e
    have j := le_of_not_gt e
    refine ⟨lu,lv,hu.trans (max_le p (a.2.trans j)),
      hv.trans (max_le q (c.2.trans j)), ?_⟩
    change max b.O H ≤ b.M → max U b.M + max V b.M ≤ b.T
    intro g
    obtain ⟨go,gh⟩ := max_le_iff.mp g
    exact (add_le_add
      (max_le (hu.trans (max_le_max le_rfl (a.2.trans gh))) (le_max_right _ _))
      (max_le (hv.trans (max_le_max le_rfl (c.2.trans gh))) (le_max_right _ _))).trans (r go)

def inheritBox (n x l s t : K) (b : Box K) : Box K :=
  if tent n x < s then b else
    update b (if t ≤ tent n (x+l) then max b.L (bottom n x l) else b.L)
      (top n x l) (twice n x l) (bottom n x l)

def insertAt (n z test u : K) := if test ≤ tent n z then max u (tent n z) else u

/-- Each insertion test grows at least as fast as the selected sum.
This includes the doubled linear tests of the two proper subsets.
The unconditional case can instead take s=t=0 when both endpoints
are nonnegative, by the separate update theorem. -/
theorem one {n x l s t z test u : K} {b : Box K}
    (a : x ≤ z) (c : z ≤ x+l) (p : s+(z-x) ≤ test)
    (q : test+(x+l-z) ≤ t) (h : b.L ≤ u) :
    (tent n x < s → insertAt n z test u = u) ∧
    (if t ≤ tent n (x+l) then max b.L (bottom n x l) else b.L) ≤ insertAt n z test u ∧
    insertAt n z test u ≤ max u (tent n z) := by
  have shift : tent n z ≤ tent n x + (z-x) := by
    have i : tent n z ≤ n+z := min_le_left _ _
    have j : tent n z ≤ 2*n-3*z := min_le_right _ _
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith)
  have back : tent n (x+l) ≤ tent n z + (x+l-z) := by
    have i : tent n (x+l) ≤ n+(x+l) := min_le_left _ _
    have j : tent n (x+l) ≤ 2*n-3*(x+l) := min_le_right _ _
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith)
  unfold insertAt
  split
  · rename_i ok
    refine ⟨fun fail => by exfalso; linarith, ?_, le_rfl⟩
    split
    · exact max_le_max h (range_tent a c).1
    · exact h.trans (le_max_left _ _)
  · rename_i fail
    refine ⟨fun _ => rfl, ?_, le_max_left _ _⟩
    split
    · exfalso; linarith
    · exact h

theorem inherit_valid {n x l s t z w test test' u v : K} {b : Box K}
    (h : Valid b u v) (a : x ≤ z) (c : z ≤ x+l) (d : z+w = 2*x+l)
    (p : s+(z-x) ≤ test) (q : test+(x+l-z) ≤ t)
    (p' : s+(w-x) ≤ test') (q' : test'+(x+l-w) ≤ t) :
    Valid (inheritBox n x l s t b) (insertAt n z test u) (insertAt n w test' v) := by
  have a' : x ≤ w := by linarith
  have c' : w ≤ x+l := by linarith
  obtain ⟨i,j,k⟩ := one (n := n) (b := b) a c p q h.1
  obtain ⟨i',j',k'⟩ := one (n := n) (b := b) a' c' p' q' h.2.1
  unfold inheritBox
  split
  · rename_i fail
    rw [i fail, i' fail]
    exact h
  · exact step h j j' k k' (range_tent a c) (range_tent a' c') (reflected d)


theorem unconditional {n x l z w u v : K} {b : Box K}
    (h : Valid b u v) (a : x ≤ z) (c : z ≤ x+l) (d : z+w = 2*x+l)
    (lo : 0 ≤ tent n x) (hi : 0 ≤ tent n (x+l)) :
    Valid (inheritBox n x l 0 0 b) (max u (tent n z)) (max v (tent n w)) := by
  have a' : x ≤ w := by linarith
  have c' : w ≤ x+l := by linarith
  unfold inheritBox
  simp only [not_lt.mpr lo, hi, ↓reduceIte]
  exact step h (max_le_max h.1 (range_tent a c).1)
    (max_le_max h.2.1 (range_tent a' c').1) le_rfl le_rfl
    (range_tent a c) (range_tent a' c') (reflected d)

/-- In old1 take F = 6*n/5, X = n+i. The knee is on a grid line. -/
def start (F X : K) : Box K :=
  ⟨max F X, max F (X+1), max (2*F) (2*X+1), 0, max F X⟩

theorem initial {F X z w : K} (a : X ≤ z) (c : z ≤ X+1)
    (d : z+w = 2*X+1) (knee : F ≤ X ∨ X+1 ≤ F) :
    Valid (start F X) (max F z) (max F w) := by
  have a' : X ≤ w := by linarith
  have c' : w ≤ X+1 := by linarith
  have i : max F X ≤ max F z := max_le_max le_rfl a
  have j : max F X ≤ max F w := max_le_max le_rfl a'
  refine ⟨i,j,max_le_max le_rfl c,max_le_max le_rfl c',?_⟩
  intro _
  change max (max F z) (max F X) + max (max F w) (max F X) ≤ max (2*F) (2*X+1)
  rw [max_eq_left i,max_eq_left j]
  rcases knee with h|h
  · rw [max_eq_right (h.trans a),max_eq_right (h.trans a'),d]
    exact le_max_right _ _
  · rw [max_eq_left (c.trans h),max_eq_left (c'.trans h),← two_mul]
    exact le_max_left _ _

end TwinPrimes.TwinUpperBound.ChordKernel2

#print axioms TwinPrimes.TwinUpperBound.ChordKernel2.inherit_valid
#print axioms TwinPrimes.TwinUpperBound.ChordKernel2.unconditional
#print axioms TwinPrimes.TwinUpperBound.ChordKernel2.initial
