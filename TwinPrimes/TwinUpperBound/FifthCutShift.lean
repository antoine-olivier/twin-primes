import Std

/-!
@domain: TwinUpperBound
@role: certificate
@status: unconditional
@requires: Std
@provides: level, basic, pairCap, tripleCap, ceiling, Selected, floor5, lower, upper, clip, place, selected_le, geometry, insertions, clipping, old_level, placement, pair_needed, triple_needed, base_cubics, pair_slack, table_range, moment_bound, arithmetic_margin
@combines-with: AffineCellCover, GreedyChainCut, SignedMajorant
-/

/- Affine geometry of the shifted five-mark cells. Work over an arbitrary
linearly ordered commutative ring, in homogeneous units. In the application
n is the mesh denominator, e = 1, 5*f = n, ti = n times the actual mark,
and levels are multiplied by 2*n. Thus d = 2*(t2-t3) represents 4*n*D.
The arguments also allow a common rescaling of every input, including e.
No analytic distribution, kernel estimate or integration is assumed proved. -/

namespace TwinPrimes.TwinUpperBound.FifthCutShift
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

def hi (x y : R) : R := if x ≤ y then y else x
def lo (x y : R) : R := if x ≤ y then x else y
def level (n z : R) : R := lo (n + z) (2*n - 3*z)

theorem hi_spec (x y : R) : x ≤ hi x y ∧ y ≤ hi x y := by
  unfold hi
  split <;> grind
theorem lo_spec (x y : R) : lo x y ≤ x ∧ lo x y ≤ y := by
  unfold lo
  split <;> grind
omit [CommRing R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem le_lo {x y z : R} (a : z ≤ x) (b : z ≤ y) : z ≤ lo x y := by
  unfold lo
  split <;> grind

variable {n f e u v c s t₁ t₂ t₃ t₄ t₅ z : R}

def basic (n f e u c : R) : R := hi (hi (6*f) (n+u+e)) (2*n-3*(u+c))
def pairCap (n e u s : R) : R := lo (2*n-4*u) (n+s+e)
def tripleCap (n e u c s : R) : R :=
  if s+c ≤ n-4*u then lo (2*n-4*u) (lo (n+s+c+2*e) (2*n-3*(s+c))) else 0
def ceiling (n f e u c s : R) : R :=
  if f ≤ u then basic n f e u c
  else hi (basic n f e u c) (hi (pairCap n e u s) (tripleCap n e u c s))

theorem basic_le (n f e u c s : R) : basic n f e u c ≤ ceiling n f e u c s := by
  unfold ceiling
  split
  · grind
  · exact (hi_spec _ _).1

theorem omitted (h : 2*(z+2*t₁) ≤ level n z) :
    z ≤ n-4*t₁ ∧ level n z ≤ 2*n-4*t₁ := by
  have h₁ : level n z ≤ n+z := (lo_spec _ _).1
  grind

theorem fifth_cut (hn : 5*f = n) (hu : f ≤ t₁)
    (h : 2*(z+2*t₁) ≤ level n z) : level n z ≤ 6*f := by
  have bound := (omitted h).2
  grind

theorem first_level (hn : 5*f = n) (ht : 4*t₁ ≤ n) :
    level n t₁ = n+t₁ ∧ (6*f ≤ level n t₁ ↔ f ≤ t₁) ∧
    (3*t₁ < 3*f ↔ t₁ < f) := by
  unfold level lo
  split <;> grind

/-- A group in any prefix of four marks. An omitted first mark must
pass the first insertion at the time the group is selected. -/
def Selected (n t₁ t₂ t₃ t₄ z : R) : Prop :=
  z = t₁ ∨ t₁+t₄ ≤ z ∨
    (2*(z+2*t₁) ≤ level n z ∧
      (z = t₂ ∨ z = t₃ ∨ z = t₄ ∨ z = t₂+t₃ ∨ z = t₂+t₄ ∨
        z = t₃+t₄ ∨ z = t₂+t₃+t₄))

theorem selected_le
    (hn : 5*f = n) (hu : u ≤ t₁) (hu' : t₁ ≤ u+e)
    (hc : c ≤ t₄) (hc' : t₄ ≤ c+e)
    (hs : s ≤ t₂+t₃) (hs' : t₂+t₃ ≤ s+e)
    (h₁₂ : t₂ ≤ t₁) (h₂₃ : t₃ ≤ t₂) (h₃₄ : t₄ ≤ t₃)
    (sel : Selected n t₁ t₂ t₃ t₄ z) :
    level n z ≤ ceiling n f e u c s := by
  have hb := basic_le n f e u c s
  have hbase : 6*f ≤ basic n f e u c ∧ n+u+e ≤ basic n f e u c ∧
      2*n-3*(u+c) ≤ basic n f e u c := by
    have := hi_spec (6*f) (n+u+e)
    have h := hi_spec (hi (6*f) (n+u+e)) (2*n-3*(u+c))
    unfold basic
    grind
  have hlev : level n z ≤ n+z ∧ level n z ≤ 2*n-3*z := lo_spec _ _
  rcases sel with a | b | ⟨test, cases⟩
  · grind
  · grind
  by_cases cut : f ≤ u
  · have h := fifth_cut hn (show f ≤ t₁ by grind) test
    grind
  obtain ⟨hz, hcap⟩ := omitted test
  have extra : pairCap n e u s ≤ ceiling n f e u c s ∧
      tripleCap n e u c s ≤ ceiling n f e u c s := by
    unfold ceiling
    simp only [cut, ↓reduceIte]
    have := hi_spec (pairCap n e u s) (tripleCap n e u c s)
    have h := hi_spec (basic n f e u c) (hi (pairCap n e u s) (tripleCap n e u c s))
    grind
  by_cases ht : z = t₂+t₃+t₄
  · have valid : s+c ≤ n-4*u := by grind
    have h : level n z ≤ tripleCap n e u c s := by
      unfold tripleCap
      simp only [valid, ↓reduceIte]
      exact le_lo (by grind) (le_lo (by grind) (by grind))
    grind
  by_cases hp : z ≤ t₂+t₃
  · have h : level n z ≤ pairCap n e u s := le_lo (by grind) (by grind)
    grind
  grind

def floor5 (n e u v : R) : R := lo (n+u+v) (2*n-3*(u+v+2*e))
def lower (e u v s h q : R) : R :=
  hi (hi 0 (2*u+2*e+4*(s+e)-h)) (4*(u+v+2*e)+6*(s+e)-2*q)
def upper (e u v c s mark q : R) : R :=
  lo (lo (mark-2*(s+e)) (2*s-4*(c+e))) (q-2*(u+v+s+3*e))
def clip (e u v c s p : R) : R := hi p (2*(u+v+c+s+2*v+6*e))

variable {q d h mark : R}

theorem floor_le (hu : u ≤ t₁) (hu' : t₁ ≤ u+e) (hv : v ≤ t₅) (hv' : t₅ ≤ v+e) :
    floor5 n e u v ≤ level n (t₁+t₅) := by
  have aux : floor5 n e u v ≤ n+u+v ∧ floor5 n e u v ≤ 2*n-3*(u+v+2*e) :=
    lo_spec _ _
  exact le_lo (by grind) (by grind)

theorem lower_spec (hl : lower e u v s h q < d) :
    0 < d ∧ 2*u+2*e+4*(s+e)-h < d ∧ 4*(u+v+2*e)+6*(s+e)-2*q < d := by
  have := hi_spec (0 : R) (2*u+2*e+4*(s+e)-h)
  have aux := hi_spec (hi 0 (2*u+2*e+4*(s+e)-h)) (4*(u+v+2*e)+6*(s+e)-2*q)
  unfold lower at hl
  grind

theorem upper_spec (hr : d < upper e u v c s mark q) :
    d < mark-2*(s+e) ∧ d < 2*s-4*(c+e) ∧ d < q-2*(u+v+s+3*e) := by
  have := lo_spec (mark-2*(s+e)) (2*s-4*(c+e))
  have aux := lo_spec (lo (mark-2*(s+e)) (2*s-4*(c+e))) (q-2*(u+v+s+3*e))
  unfold upper at hr
  grind

theorem end_s (hl : lower e u v s h q < d) (hr : d < upper e u v c s mark q) :
    6*(s+e) < h-2*u-2*e+mark := by
  have := (lower_spec hl).2.1
  have aux := (upper_spec hr).1
  grind

/-- Within the open D interval, the lower D3 test uses a guaranteed
lower bound h on the doubled first level. This remains valid below 1/5. -/
theorem geometry
    (hu : u ≤ t₁) (hu' : t₁ < u+e) (hv' : t₅ < v+e) (hvc : v+e ≤ c)
    (hc : c ≤ t₄) (hc' : t₄ < c+e)
    (hs : s ≤ t₂+t₃) (hs' : t₂+t₃ < s+e)
    (hd : d = 2*(t₂-t₃)) (hm : mark ≤ 4*u)
    (hl : lower e u v s (hi (6*f) (n+u)) q < d)
    (hr : d < upper e u v c s mark q) :
    t₅ < t₄ ∧ t₄ < t₃ ∧ t₃ < t₂ ∧ t₂ < t₁ ∧ 4*t₂ < mark ∧
    2*(t₁+t₂+3*t₃) < hi (6*f) (n+t₁) := by
  obtain ⟨pos, cubic, _⟩ := lower_spec hl
  obtain ⟨cap, ord, _⟩ := upper_spec hr
  have hbound : hi (6*f) (n+u) ≤ hi (6*f) (n+t₁) := by
    have := hi_spec (6*f) (n+t₁)
    unfold hi at *
    split <;> grind
  grind

/-- A new pair with sum t₁+t₅ passes all three tests. -/
theorem insertions
    (hu : u ≤ t₁) (hu' : t₁ < u+e) (hv : v ≤ t₅) (hv' : t₅ < v+e)
    (hc' : t₄ < c+e) (hs' : t₂+t₃ < s+e)
    (hd : d = 2*(t₂-t₃)) (hq : q = floor5 n e u v)
    (last : 2*(u+v+s+2*c+5*e) ≤ q)
    (hl : lower e u v s h q < d)
    (hr : d < upper e u v c s mark q) :
    2*(t₁+t₅+2*t₂) < level n (t₁+t₅) ∧
    2*(t₁+t₅+t₂+2*t₃) < level n (t₁+t₅) ∧
    2*(t₁+t₅+t₂+t₃+2*t₄) < level n (t₁+t₅) := by
  have h₁ := (upper_spec hr).2.2
  have h₂ := (lower_spec hl).2.2
  have h₃ := floor_le (n := n) (e := e) hu (by grind) hv (by grind)
  grind

/-- Clipping simultaneously beats the old level and the 2*t₅ threshold.
The lower endpoint expressed with the lower cell sum still has d ≥ 4*v. -/
theorem clipping {H b p : R}
    (hu : u ≤ t₁) (hu' : t₁ < u+e) (hv : v ≤ t₅) (hv' : t₅ < v+e)
    (hc' : t₄ < c+e) (hs' : t₂+t₃ < s+e)
    (hH : H ≤ p) (hb : b = clip e u v c s p)
    (hq : q = floor5 n e u v) (keep : b < q) :
    H ≤ b ∧ 2*(t₁+t₂+t₃+t₄+t₅+2*t₅) < b ∧
    b < level n (t₁+t₅) ∧ 4*v ≤ b-2*(u+v+c+s) ∧
    b-2*(u+v+c+s) < q-2*(u+v+c+s) := by
  have h₁ := floor_le (n := n) (e := e) hu (by grind) hv (by grind)
  have h₂ := hi_spec p (2*(u+v+c+s+2*v+6*e))
  unfold clip at hb
  grind

/-- Four independent membership flags also encode a subset of any earlier
prefix, by keeping the later flags false. The first test is conditional
only on the absence of the first mark. -/
theorem subset_selected (i j k l : Bool)
    (h₂₃ : t₃ ≤ t₂) (h₃₄ : t₄ ≤ t₃) (h₄ : 0 ≤ t₄)
    (nonempty : i = true ∨ j = true ∨ k = true ∨ l = true)
    (sum : z = (if i then t₁ else 0) + (if j then t₂ else 0) +
      (if k then t₃ else 0) + (if l then t₄ else 0))
    (test : i = false → 2*(z+2*t₁) ≤ level n z) :
    Selected n t₁ t₂ t₃ t₄ z := by
  unfold Selected
  cases i <;> cases j <;> cases k <;> cases l <;> simp at * <;> grind

/-- This also covers a retained level from a shorter prefix. -/
theorem old_level {H : R}
    (hn : 5*f = n) (hu : u ≤ t₁) (hu' : t₁ ≤ u+e)
    (hc : c ≤ t₄) (hc' : t₄ ≤ c+e)
    (hs : s ≤ t₂+t₃) (hs' : t₂+t₃ ≤ s+e)
    (h₁₂ : t₂ ≤ t₁) (h₂₃ : t₃ ≤ t₂) (h₃₄ : t₄ ≤ t₃) (h₄ : 0 ≤ t₄)
    (old : H ≤ 6*f ∨ ∃ (i j k l : Bool) (x : R),
      (i = true ∨ j = true ∨ k = true ∨ l = true) ∧
      x = (if i then t₁ else 0) + (if j then t₂ else 0) +
        (if k then t₃ else 0) + (if l then t₄ else 0) ∧
      (i = false → 2*(x+2*t₁) ≤ level n x) ∧ H ≤ level n x) :
    H ≤ ceiling n f e u c s := by
  rcases old with base | ⟨i,j,k,l,x,ne,total,test,lev⟩
  · have hb := basic_le n f e u c s
    have h₁ := (hi_spec (6*f) (n+u+e)).1
    have h₂ := (hi_spec (hi (6*f) (n+u+e)) (2*n-3*(u+c))).1
    unfold basic at hb
    grind
  · have selected := subset_selected i j k l h₂₃ h₃₄ h₄ ne total test
    have bound := selected_le hn hu hu' hc hc' hs hs' h₁₂ h₂₃ h₃₄ selected
    grind

/-- A step consumes an entire doubled mark in one of the capacities. -/
def place (x a b a' b' : R) : Prop :=
  (x ≤ a ∧ a' = a-x ∧ b' = b) ∨ (x ≤ b ∧ a' = a ∧ b' = b-x)

theorem one_step {x a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (test : 2*x < a+b) :
    ∃ a' b', place x a b a' b' ∧ 0 ≤ a' ∧ 0 ≤ b' ∧ a'+b' = a+b-x := by
  by_cases fit : x ≤ a
  · exact ⟨a-x,b,Or.inl ⟨fit,rfl,rfl⟩,by grind, hb, by grind⟩
  · exact ⟨a,b-x,Or.inr ⟨by grind,rfl,rfl⟩,ha, by grind, by grind⟩

theorem placement {a b x H : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = H-2*x)
    (tests : 2*(x+2*t₂) < H ∧ 2*(x+t₂+2*t₃) < H ∧ 2*(x+t₂+t₃+2*t₄) < H) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃,
      place (2*t₂) a b a₁ b₁ ∧ place (2*t₃) a₁ b₁ a₂ b₂ ∧ place (2*t₄) a₂ b₂ a₃ b₃ ∧
      0 ≤ a₃ ∧ 0 ≤ b₃ ∧ a₃+b₃ = H-2*(x+t₂+t₃+t₄) := by
  obtain ⟨a₁,b₁,p₁,ha₁,hb₁,s₁⟩ := one_step (x := 2*t₂) ha hb (by grind)
  obtain ⟨a₂,b₂,p₂,ha₂,hb₂,s₂⟩ := one_step (x := 2*t₃) ha₁ hb₁ (by grind)
  obtain ⟨a₃,b₃,p₃,ha₃,hb₃,s₃⟩ := one_step (x := 2*t₄) ha₂ hb₂ (by grind)
  exact ⟨a₁,b₁,a₂,b₂,a₃,b₃,p₁,p₂,p₃,ha₃,hb₃,by grind⟩

/-- n = 2200. Marks (418,242,214,176,90). The omitted pair 242+214
beats the basic and triple caps and passes both remaining placements. -/
theorem pair_needed :
    let n : Int := 2200
    let p := ceiling n 440 1 418 176 456
    let q := floor5 n 1 418 90
    let z := (456 : Int)
    2*(z+2*418) < level n z ∧ 2*(z+418+2*176) < level n z ∧
    basic n 440 1 418 176 < level n z ∧ tripleCap n 1 418 176 456 < level n z ∧
    level n z ≤ p ∧ clip 1 418 90 176 456 p < q ∧
    lower 1 418 90 456 2640 q < 56 ∧ 56 < upper 1 418 90 176 456 1408 q ∧
    2*(418+90+456+2*176+5) ≤ q := by decide

/-- Marks (418,187,165,154,110). The omitted triple 187+165+154
beats the basic and pair caps and passes the remaining placement. -/
theorem triple_needed :
    let n : Int := 2200
    let p := ceiling n 440 1 418 154 352
    let q := floor5 n 1 418 110
    let z := (506 : Int)
    2*(z+2*418) < level n z ∧ basic n 440 1 418 154 < level n z ∧
    pairCap n 1 418 352 < level n z ∧ level n z ≤ p ∧ clip 1 418 110 154 352 p < q ∧
    lower 1 418 110 352 2640 q < 44 ∧ 44 < upper 1 418 110 154 352 1408 q ∧
    2*(418+110+352+2*154+5) ≤ q := by decide


/-- In a base branch strictly below 1/5 the first and third cubic tests
hold. A residual lower term exceeding the threshold gives the fifth. -/
theorem base_cubics
    (hn : 5*f = n) (small : t₁ < f)
    (third : 2*(t₁+t₂+3*t₃) < hi (6*f) (n+t₁)) :
    3*t₁ < 3*f ∧ t₁+t₂+3*t₃ < 3*f ∧
    (6*f - 2*(t₁+t₂+t₃+t₄+t₅) > 4*t₅ → t₁+t₂+t₃+t₄+3*t₅ < 3*f) := by
  unfold hi at third
  split at third <;> grind

omit [DecidableLE R] in
/-- On the shifted strip the pair consumes less than half of the base
level. Levels are doubled relative to the marks. -/
theorem pair_slack (hn : 5*f = n) (positive : 0 < n)
    (ht : 100*t₁ ≤ 22*n) (hv : 1000*t₅ ≤ 67*n) :
    4*(t₁+t₅) < 6*f := by grind

/-- The asserted upper table index follows already from the cell cutoffs.
The lower bound and strict separation follow from clipping. -/
theorem table_range {p b : R}
    (hn : n = 2200*e) (he : 0 < e) (hu : 418*e ≤ u) (hv : 44*e ≤ v)
    (hc : 88*e ≤ c) (hs : 2*c+2*e ≤ s)
    (hb : b = clip e u v c s p) (hq : q = floor5 n e u v) (keep : b < q) :
    4*v ≤ b-2*(u+v+c+s) ∧ b-2*(u+v+c+s) < q-2*(u+v+c+s) ∧
    q-2*(u+v+c+s) ≤ 32*v := by
  have h₁ := (hi_spec p (2*(u+v+c+s+2*v+6*e))).2
  have h₂ := (lo_spec (n+u+v) (2*n-3*(u+v+2*e))).1
  unfold clip at hb
  unfold floor5 at hq
  grind

omit [DecidableLE R] in
/-- A direct polynomial comparison for the moment correction.
No integration or interchange of sums is encoded here. -/
theorem moment_bound {l r : R} (he : 0 ≤ e) (hl : 0 ≤ l) (hr : l ≤ r)
    (hs : r ≤ 2*s) : l*l+l*r+r*r ≤ 12*(s+e)*(s+e) := by
  have m₁ : 0 ≤ (2*(s+e)-l)*(2*(s+e)+l) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have m₂ : 0 ≤ (2*(s+e)-r)*(2*(s+e)+r) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have m₃ : 0 ≤ (r-l)*r := OrderedRing.mul_nonneg (by grind) (by grind)
  grind

/-- Constant comparisons conditional on the independent delta and
cardinality checks. No assertion about a live machine integer type. -/
theorem arithmetic_margin :
    let num : Nat := 10000*600000000000*1408
    let den : Nat := 2*419*45*89*179^2
    num = 8448000000000000000 ∧ num < 2^63 ∧ num < 100000000*den ∧
    100000000*3*1408^2 < 2^63 ∧ 2*100000000*103*154*704 < 2^63 := by decide

#print axioms hi_spec
#print axioms lo_spec
#print axioms le_lo
#print axioms basic_le
#print axioms omitted
#print axioms fifth_cut
#print axioms first_level
#print axioms selected_le
#print axioms floor_le
#print axioms lower_spec
#print axioms upper_spec
#print axioms end_s
#print axioms geometry
#print axioms insertions
#print axioms clipping
#print axioms subset_selected
#print axioms old_level
#print axioms one_step
#print axioms placement
#print axioms pair_needed
#print axioms triple_needed
#print axioms base_cubics
#print axioms pair_slack
#print axioms table_range
#print axioms moment_bound
#print axioms arithmetic_margin
end TwinPrimes.TwinUpperBound.FifthCutShift
