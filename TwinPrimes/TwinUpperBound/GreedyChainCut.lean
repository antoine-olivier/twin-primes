import Std

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Std
@provides: mass, lead, Early, Cut, Chain, choose, Split, Support, Marked, Placement, cutOfFit, single, choose_spec, chainCut, twoSubsets, greedy, finish, chainPack
@combines-with: PascadiPlacement, FifthCutShift

Terminal insertion. All quantities are in the same units. The statements
work over an arbitrary linearly ordered commutative ring. Candidate sums
may carry any predicate, in particular existence of an actual split of
the marked list with the complementary support bound. -/
namespace TwinPrimes.TwinUpperBound.GreedyChainCut
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def mass : List R → R
  | [] => 0
  | a :: xs => a + mass xs

def lead : List R → R
  | [] => 0
  | a :: _ => a

/-- At each insertion the sum so far is strictly below B. -/
def Early (B : R) : R → List R → Prop
  | _, [] => True
  | x, a :: xs => x < B ∧ Early B (x+a) xs

/-- The selected prefix stops at the first crossing or at exhaustion. -/
def Cut (B U x : R) (xs p q : List R) : Prop :=
  xs = p ++ q ∧ Early B x p ∧ x + mass p ≤ U ∧ (B ≤ x + mass p ∨ q = [])

variable {B U x y r a : R} {xs p q : List R}

omit [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem prepend (hx : x < B) (h : Cut B U (x+a) xs p q) :
    Cut B U x (a :: xs) (a :: p) q := by
  obtain ⟨eq, early, upper, stop⟩ := h
  refine ⟨by rw [eq, List.cons_append], ⟨hx, early⟩, ?_⟩
  rw [mass, show x + (a + mass p) = (x+a) + mass p by grind]
  exact ⟨upper, stop⟩

theorem doneCut (lo : B ≤ x) (hi : x ≤ U) (xs : List R) :
    Cut B U x xs [] xs := by
  refine ⟨rfl, trivial, ?_, Or.inl ?_⟩ <;> rw [mass] <;> grind

/-- Once every remaining size is at most the width, recursion is safe. -/
theorem smallTail (hx : x ≤ U)
    (hs : ∀ t ∈ xs, t ≤ U-B) : ∃ p q, Cut B U x xs p q := by
  induction xs generalizing x with
  | nil => exact ⟨[], [], rfl, trivial, by rw [mass]; grind, Or.inr rfl⟩
  | cons a xs ih =>
    by_cases stop : B ≤ x
    · exact ⟨[], _, doneCut stop hx _⟩
    have ha := hs a (by simp)
    obtain ⟨p, q, h⟩ := ih (x := x+a) (by grind) (fun t ht => hs t (by simp [ht]))
    exact ⟨_, _, prepend (by grind) h⟩

/-- Either the first entry crosses or all later entries are small.
Only domination by the first size is needed, even for repeated entries. -/
theorem cutOfFit (hx : x ≤ B) (hU : B ≤ U)
    (hmax : ∀ t ∈ xs, t ≤ lead xs) (fit : x + lead xs ≤ U)
    (start : B-x ≤ U-B ∨ lead xs ≤ U-B ∨ B ≤ x + lead xs) :
    ∃ p q, Cut B U x xs p q := by
  cases xs with
  | nil => exact ⟨[], [], rfl, trivial, by rw [mass]; grind, Or.inr rfl⟩
  | cons a xs =>
    simp only [lead] at hmax fit start
    by_cases stop : B ≤ x
    · exact ⟨[], _, doneCut stop (by grind) _⟩
    by_cases cross : B ≤ x+a
    · exact ⟨_, _, prepend (by grind) (doneCut cross fit xs)⟩
    have ha : a ≤ U-B := by grind
    have hs : ∀ t ∈ xs, t ≤ U-B := by
      intro t ht
      have := hmax t (by simp [ht])
      grind
    obtain ⟨p, q, h⟩ := smallTail fit hs
    exact ⟨_, _, prepend (by grind) h⟩

theorem single (hx : x ≤ B) (hU : B ≤ U) (hr : lead xs ≤ r)
    (hmax : ∀ t ∈ xs, t ≤ lead xs) (fit : x+r ≤ U)
    (width : B-x ≤ U-B ∨ r ≤ U-B) : ∃ p q, Cut B U x xs p q :=
  cutOfFit hx hU hmax (by grind) (by grind)

/-- The last candidate fits even at r. Every transition spans at most U-B. -/
def Chain (ok : R → Prop) (B U r : R) : R → List R → Prop
  | x, [] => ok x ∧ x ≤ B ∧ x+r ≤ U
  | x, y :: ys => ok x ∧ x ≤ B ∧ x-y ≤ U-B ∧ Chain ok B U r y ys

variable [DecidableLE R] {ok : R → Prop} {ys : List R}

/-- The first candidate that fits the leading size. -/
def choose (U a : R) : R → List R → R
  | x, [] => x
  | x, y :: ys => if x+a ≤ U then x else choose U a y ys

theorem choose_spec (hc : Chain ok B U r x ys) (ha : a ≤ r)
    (start : B-x ≤ U-B ∨ B < x+a) :
    let z := choose U a x ys
    z ∈ x :: ys ∧ ok z ∧ z ≤ B ∧ z+a ≤ U ∧ (B-z ≤ U-B ∨ B < z+a) := by
  induction ys generalizing x with
  | nil =>
    rw [Chain] at hc
    exact ⟨by simp [choose], hc.1, hc.2.1, by simp only [choose]; grind, start⟩
  | cons y ys ih =>
    rw [Chain] at hc
    obtain ⟨good, hx, gap, tail⟩ := hc
    by_cases fit : x+a ≤ U
    · simp only [choose, ite_eq_left fit]
      exact ⟨by simp, good, hx, fit, start⟩
    · simp only [choose, ite_eq_right fit]
      obtain ⟨mem, rest⟩ := ih tail (Or.inr (by grind))
      exact ⟨List.mem_cons_of_mem _ mem, rest⟩

theorem chainCut (hc : Chain ok B U r x ys) (first : B-x ≤ U-B)
    (hU : B ≤ U) (hr : lead xs ≤ r) (hmax : ∀ t ∈ xs, t ≤ lead xs) :
    let z := choose U (lead xs) x ys
    z ∈ x :: ys ∧ ok z ∧ z ≤ B ∧ ∃ p q, Cut B U z xs p q := by
  obtain ⟨mem, good, bound, fit, start⟩ := choose_spec hc hr (Or.inl first)
  exact ⟨mem, good, bound, cutOfFit bound hU hmax fit (by grind)⟩

theorem twoSubsets (ox : ok x) (oy : ok y) (hx : x ≤ B) (hy : y ≤ B)
    (first : B-x ≤ U-B) (gap : x-y ≤ U-B) (last : y+r ≤ U)
    (hU : B ≤ U) (hr : lead xs ≤ r) (hmax : ∀ t ∈ xs, t ≤ lead xs) :
    let z := if x + lead xs ≤ U then x else y
    ok z ∧ z ≤ B ∧ ∃ p q, Cut B U z xs p q := by
  have hc : Chain ok B U r x [y] := ⟨ox, hx, gap, oy, hy, last⟩
  simpa only [choose] using (chainCut hc first hU hr hmax).2

omit [DecidableLE R] in
/-- A rejected first candidate forces a strict crossing for the second
when that candidate still needs a residual. At y = B stop before adding. -/
theorem secondCross (reject : ¬ x+a ≤ U) (gap : x-y ≤ U-B)
    (hy : y < B) (last : y+r ≤ U) (ha : a ≤ r) (xs : List R) :
    B < y+a ∧ Cut B U y (a :: xs) [a] xs := by
  exact ⟨by grind, prepend hy (doneCut (by grind) (by grind) xs)⟩

/-- Every entry goes into exactly one of two lists. -/
inductive Split : List R → List R → List R → Prop
  | nil : Split [] [] []
  | left {a : R} {xs l m : List R} : Split xs l m → Split (a :: xs) (a :: l) m
  | right {a : R} {xs l m : List R} : Split xs l m → Split (a :: xs) l (a :: m)

/-- The prefix plus twice the next size never exceeds the initial budget. -/
def Support : R → List R → Prop
  | _, [] => True
  | D, a :: xs => 2*a ≤ D ∧ Support (D-a) xs

variable {C v Y d c : R} {marks : List R}

omit [DecidableLE R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] in
theorem splitMass (h : Split xs p q) : mass xs = mass p + mass q := by
  induction h with
  | nil => rw [mass]; grind
  | left _ ih => rw [mass, mass, ih]; grind
  | right _ ih => rw [mass, mass, ih]; grind

omit [DecidableLE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] in
theorem supportTail (h : Support C (p ++ q)) : Support (C - mass p) q := by
  induction p generalizing C with
  | nil => rw [mass, show C - 0 = C by grind]; exact h
  | cons a p ih =>
    rw [List.cons_append, Support] at h
    rw [mass, show C - (a + mass p) = C - a - mass p by grind]
    exact ih h.2

omit [DecidableLE R] in
theorem greedy (hv : 0 ≤ v) (hc : 0 ≤ c) (hs : Support (v+c) xs) :
    ∃ l m, Split xs l m ∧ mass l ≤ v ∧ mass m ≤ c := by
  induction xs generalizing v c with
  | nil => exact ⟨[], [], .nil, by rw [mass]; exact hv, by rw [mass]; exact hc⟩
  | cons a xs ih =>
    rw [Support] at hs
    by_cases h : a ≤ v
    · obtain ⟨l, m, sp, hl, hm⟩ := ih (v := v-a) (by grind) hc
        (by rw [show v-a+c = v+c-a by grind]; exact hs.2)
      exact ⟨_, _, .left sp, by rw [mass]; grind, hm⟩
    · obtain ⟨l, m, sp, hl, hm⟩ := ih hv (c := c-a) (by grind)
        (by rw [show v+(c-a) = v+c-a by grind]; exact hs.2)
      exact ⟨_, _, .right sp, hl, by rw [mass]; grind⟩

/-- A concrete marked subset and its complement passing the L test. -/
def Marked (C B : R) (marks : List R) (x : R) : Prop :=
  ∃ sub comp, Split marks sub comp ∧ mass sub = x ∧ Support (C-B) comp

/-- With d,x,c already assigned, p goes to the middle, l to the first.
If the third is frozen, m goes to the middle. Otherwise m goes to the third. -/
def Placement (B U C v d x c : R) (xs : List R) : Prop :=
  ∃ Y p q l m, B ≤ Y ∧ Y ≤ U ∧ xs = p ++ q ∧ Split q l m ∧ d + mass l ≤ v ∧
    ((p = [] ∧ c = C-v-Y ∧ x + mass m ≤ Y) ∨
     (Cut B U x xs p q ∧ x + mass p ≤ Y ∧ c + mass m ≤ C-v-Y))

omit [DecidableLE R] in
theorem finish (hU : B ≤ U) (hx : x ≤ B) (hd : d ≤ v) (hc : c ≤ C-B-v)
    (hs : Support (C-(x+(d+c))) xs) (cut : ∃ p q, Cut B U x xs p q) :
    Placement B U C v d x c xs := by
  by_cases freeze : C-U-v ≤ c
  · let Y := C-v-c
    have eq : v-d+(Y-x) = C-(x+(d+c)) := by unfold Y; grind
    obtain ⟨l, m, sp, hl, hm⟩ := greedy (v := v-d) (c := Y-x)
      (by grind) (by unfold Y; grind) (xs := xs) (by rw [eq]; exact hs)
    refine ⟨Y, [], xs, l, m, ?_, ?_, rfl, sp, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩ <;>
      unfold Y at * <;> grind
  obtain ⟨p, q, cp⟩ := cut
  have eq := cp.1
  have upper := cp.2.2.1
  by_cases crossed : B ≤ x + mass p
  · rw [eq] at hs
    have tail := supportTail hs
    let Y := x + mass p
    have room : v-d+(C-v-Y-c) = C-(x+(d+c))-mass p := by unfold Y; grind
    obtain ⟨l, m, sp, hl, hm⟩ := greedy (v := v-d) (c := C-v-Y-c)
      (by grind) (by unfold Y; grind) (xs := q) (by rw [room]; exact tail)
    exact ⟨Y, p, q, l, m, crossed, upper, eq, sp, by grind,
      Or.inr ⟨cp, by unfold Y; grind, by grind⟩⟩
  · have exhausted := cp.2.2.2.resolve_left crossed
    subst q
    exact ⟨B, p, [], [], [], by grind, hU, eq, .nil, by rw [mass]; grind,
      Or.inr ⟨cp, by grind, by rw [mass]; grind⟩⟩

/-- The selected candidate is realized by an actual subset. Its complement
splits into f and g, then all residuals fit under the same total C. -/
theorem chainPack (hc : Chain (Marked C B marks) B U r x ys)
    (first : B-x ≤ U-B) (hU : B ≤ U) (hr : lead xs ≤ r)
    (hmax : ∀ t ∈ xs, t ≤ lead xs) (hv : 0 ≤ v) (hw : 0 ≤ C-B-v)
    (hs : Support (C-mass marks) xs) :
    let z := choose U (lead xs) x ys
    z ∈ x :: ys ∧ ∃ sub comp f g, Split marks sub comp ∧ mass sub = z ∧
      Split comp f g ∧ mass f ≤ v ∧ mass g ≤ C-B-v ∧
      Placement B U C v (mass f) z (mass g) xs := by
  obtain ⟨mem, ⟨sub, comp, sm, val, sup⟩, bound, cut⟩ := chainCut hc first hU hr hmax
  obtain ⟨f, g, sp, hf, hg⟩ := greedy hv hw (xs := comp)
    (by rw [show v+(C-B-v) = C-B by grind]; exact sup)
  rw [splitMass sm, val, splitMass sp] at hs
  exact ⟨mem, sub, comp, f, g, sm, val, sp, hf, hg, finish hU bound hf hg hs cut⟩

#print axioms greedy
#print axioms finish
#print axioms chainPack

#print axioms single
#print axioms choose_spec
#print axioms chainCut
#print axioms twoSubsets
#print axioms secondCross

end TwinPrimes.TwinUpperBound.GreedyChainCut
