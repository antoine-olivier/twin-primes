import Std

/-!
@domain: TwinUpperBound
@role: certificate
@status: unconditional
@requires: Std
@provides: Kept, Inside, Old, oldBound, diagonal, tableRange, orderAndDomain, insertions, clipping, witness, shiftedWitness, positiveDenominator, momentBound
@combines-with: SignedMajorant, FifthCutShift, Volume

Affine coverage of the zshift cells, with n = 2200.
All coordinates are in units 1/n, except E = 4 n D and levels in units 1/(2n).
The index inequalities use u+1 ≤ 484 etc. They allow every integer cell and
also nonintegral corners with the same unit-width constraints.
-/
namespace TwinPrimes.TwinUpperBound.AffineCellCover
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLE R]

def hi (a b : R) := if a ≤ b then b else a
def lo (a b : R) := if a ≤ b then a else b

theorem upper (a b : R) : a ≤ hi a b ∧ b ≤ hi a b := by
  unfold hi
  split <;> grind

theorem lower (a b : R) : lo a b ≤ a ∧ lo a b ≤ b := by
  unfold lo
  split <;> grind

omit [CommRing R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem leLo {a b d : R} (ha : d ≤ a) (hb : d ≤ b) : d ≤ lo a b := by
  unfold lo
  split <;> assumption

omit [CommRing R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem hiLe {a b d : R} (ha : a ≤ d) (hb : b ≤ d) : hi a b ≤ d := by
  unfold hi
  split <;> assumption

def h (x : R) := lo (2200+x) (4400-3*x)
def first (u : R) := hi 2640 (2200+u)
def q (u v : R) := lo (2200+u+v) (4400-3*(u+v+2))
def pBase (u c : R) := hi (first (u+1)) (4400-3*(u+c))
def pPair (u s : R) := lo (4400-4*u) (2200+s+1)
def pTriple (u c s : R) :=
  if s+c ≤ 2200-4*u then lo (4400-4*u) (lo (2200+s+c+2) (4400-3*(s+c))) else 0
def p (u c s : R) :=
  if 440 ≤ u then pBase u c else hi (pBase u c) (hi (pPair u s) (pTriple u c s))
def w (u v c s : R) := u+v+c+s
def b (u v c s : R) := hi (p u c s) (2*(w u v c s+2*v+6))
def left (u v s : R) :=
  hi (hi 0 (2*u+2+4*(s+1)-first u)) (4*(u+v+2)+6*(s+1)-2*q u v)
def right (u v c s : R) :=
  lo (lo (1408-2*(s+1)) (2*s-4*(c+1))) (q u v-2*(u+v+s+3))

structure Kept (u v c s : R) : Prop where
  ur : 418 ≤ u ∧ u+1 ≤ 484
  vr : 44 ≤ v ∧ v+1 ≤ 147
  cr : 88 ≤ c ∧ c+1 ≤ 242
  vc : v+1 ≤ c
  sr : 2*c+2 ≤ s
  last : 2*(u+v+s+2*c+5) ≤ q u v
  gain : b u v c s < q u v
  width : left u v s < right u v c s

structure Inside (u v c s T V C S E : R) : Prop where
  t1 : u ≤ T ∧ T < u+1
  t5 : v ≤ V ∧ V < v+1
  t4 : c ≤ C ∧ C < c+1
  sum : s ≤ S ∧ S < s+1
  diag : left u v s < E ∧ E < right u v c s

variable {u v c s T V C S E Y Z H : R}

theorem leftFacts (u v s : R) : 0 ≤ left u v s ∧
    2*u+2+4*(s+1)-first u ≤ left u v s ∧
    4*(u+v+2)+6*(s+1)-2*q u v ≤ left u v s := by
  unfold left
  have ha := upper (0 : R) (2*u+2+4*(s+1)-first u)
  have hb := upper (hi 0 (2*u+2+4*(s+1)-first u)) (4*(u+v+2)+6*(s+1)-2*q u v)
  grind

theorem rightFacts (u v c s : R) : right u v c s ≤ 1408-2*(s+1) ∧
    right u v c s ≤ 2*s-4*(c+1) ∧
    right u v c s ≤ q u v-2*(u+v+s+3) := by
  unfold right
  have ha := lower (1408-2*(s+1)) (2*s-4*(c+1))
  have hb := lower (lo (1408-2*(s+1)) (2*s-4*(c+1))) (q u v-2*(u+v+s+3))
  grind

theorem qLower (ht : u ≤ T ∧ T < u+1) (hv : v ≤ V ∧ V < v+1) :
    q u v ≤ h (T+V) := by
  unfold q h
  have hq := lower (2200+u+v) (4400-3*(u+v+2))
  apply leLo <;> grind

/- The old level may be inherited. We allow all seven groups containing
   the first mark, and all four other groups satisfying the first placement.
   Ignoring subsequent constraints only enlarges the class being bounded. -/
def Old (T Y Z C H : R) : Prop :=
  H = first T ∨
  (∃ x, H = h x ∧ (x = T+Y ∨ x = T+Z ∨ x = T+C ∨ x = T+Y+Z ∨
    x = T+Y+C ∨ x = T+Z+C ∨ x = T+Y+Z+C)) ∨
  (∃ x, H = h x ∧ 2*(x+2*T) ≤ H ∧
    (x = Y+Z ∨ x = Y+C ∨ x = Z+C ∨ x = Y+Z+C))

theorem baseBound (ht : u ≤ T ∧ T < u+1) (hc : c ≤ C)
    (old : H = first T ∨ ∃ x, H = h x ∧ T+C ≤ x) : H ≤ pBase u c := by
  unfold pBase first
  have ha := upper (2640 : R) (2200+(u+1))
  have hb := upper (hi 2640 (2200+(u+1))) (4400-3*(u+c))
  rcases old with rfl | ⟨x, rfl, hx⟩
  · unfold first
    apply hiLe <;> grind
  · unfold h
    have hh := lower (2200+x) (4400-3*x)
    grind

theorem omittedBound {x : R} (ht : u ≤ T) (hc : c ≤ C ∧ C < c+1)
    (hs : s ≤ S ∧ S < s+1) (loc : x ≤ S ∨ x = S+C)
    (place : 2*(x+2*T) ≤ h x) : h x ≤ p u c s := by
  have hx : h x ≤ 2200+x ∧ h x ≤ 4400-3*x := lower _ _
  have cap : h x ≤ 4400-4*u := by grind
  unfold p
  split
  · have hb := upper (first (u+1)) (4400-3*(u+c))
    have ha := upper (2640 : R) (2200+(u+1))
    unfold pBase first
    unfold first at hb
    grind
  · have hb := upper (pBase u c) (hi (pPair u s) (pTriple u c s))
    have ha := upper (pPair u s) (pTriple u c s)
    rcases loc with pair | triple
    · have hp : h x ≤ pPair u s := leLo cap (by grind)
      grind
    · have valid : s+c ≤ 2200-4*u := by grind
      have hp : h x ≤ pTriple u c s := by
        unfold pTriple
        rw [ite_eq_left valid]
        exact leLo cap (leLo (by grind) (by grind))
      grind

theorem oldBound (k : Kept u v c s) (i : Inside u v c s T V C S E)
    (sum : S = Y+Z) (yz : Z < Y) (cz : C < Z) (old : Old T Y Z C H) :
    H ≤ p u c s := by
  have hC := i.t4
  have cpos := k.cr
  have base : pBase u c ≤ p u c s := by
    unfold p
    split
    · grind
    · exact (upper _ _).1
  rcases old with h0 | ⟨x, eq, pos⟩ | ⟨x, eq, place, pos⟩
  · have hb := baseBound i.t1 hC.1 (Or.inl h0)
    grind
  · have large : T+C ≤ x := by grind
    have hb := baseBound i.t1 hC.1 (Or.inr ⟨x, eq, large⟩)
    grind
  · rw [eq] at place ⊢
    exact omittedBound i.t1.1 hC i.sum (by grind) place

theorem diagonal (k : Kept u v c s) :
    0 ≤ left u v s ∧ left u v s < right u v c s ∧ right u v c s ≤ 2*s ∧
    right u v c s - left u v s ≤ 1408 ∧
    6*(s+1) < first u-2*u-2+1408 := by
  have hh := k.width
  have hl := leftFacts u v s
  have hr := rightFacts u v c s
  have hc := k.cr
  have hs := k.sr
  grind

theorem tableRange (k : Kept u v c s) :
    4*v ≤ b u v c s-2*w u v c s ∧
    b u v c s-2*w u v c s < q u v-2*w u v c s ∧
    q u v-2*w u v c s ≤ 32*v := by
  have hb : 2*(w u v c s+2*v+6) ≤ b u v c s := (upper _ _).2
  have hq : q u v ≤ 2200+u+v := (lower _ _).1
  have ht := k.ur
  have hv := k.vr
  have hc := k.cr
  have hs := k.sr
  have hg := k.gain
  unfold w at hb ⊢
  grind

theorem orderAndDomain (k : Kept u v c s) (i : Inside u v c s T V C S E)
    (sum : S = Y+Z) (difference : E = 2*(Y-Z)) :
    418 ≤ T ∧ T < 484 ∧ Y < 352 ∧ Z < Y ∧ C < Z ∧ 88 ≤ C ∧ V < C ∧
    44 ≤ V ∧ 2*(T+Y+3*Z) < first T ∧ 0 < E ∧ E < 2*S := by
  have ht := i.t1
  have hv := i.t5
  have hc := i.t4
  have hs := i.sum
  have hd := i.diag
  have hu := k.ur
  have hvr := k.vr
  have hcr := k.cr
  have hvc := k.vc
  have hl := leftFacts u v s
  have hr := rightFacts u v c s
  have hfirst : first u ≤ first T := by
    unfold first
    have hupp := upper (2640 : R) (2200+T)
    apply hiLe <;> grind
  grind

theorem insertions (k : Kept u v c s) (i : Inside u v c s T V C S E)
    (sum : S = Y+Z) (difference : E = 2*(Y-Z)) :
    2*(T+V+2*Y) < h (T+V) ∧
    2*(T+V+Y+2*Z) < h (T+V) ∧
    2*(T+V+Y+Z+2*C) < h (T+V) := by
  have ht := i.t1
  have hv := i.t5
  have hc := i.t4
  have hs := i.sum
  have hd := i.diag
  have hl := leftFacts u v s
  have hr := rightFacts u v c s
  have hlast := k.last
  have hq := qLower ht hv
  grind

theorem clipping (k : Kept u v c s) (i : Inside u v c s T V C S E)
    (sum : S = Y+Z) (difference : E = 2*(Y-Z)) (old : Old T Y Z C H) :
    H ≤ b u v c s ∧ b u v c s < q u v ∧ q u v ≤ h (T+V) ∧
    H < h (T+V) ∧ 2640 < h (T+V) ∧
    (∀ L : R, b u v c s ≤ L → L ≤ q u v →
      H ≤ L ∧ L ≤ h (T+V) ∧ 4*V < L-2*(T+Y+Z+C+V) ∧
      4*v ≤ L-2*w u v c s) := by
  have ho := orderAndDomain k i sum difference
  have hp := oldBound k i sum ho.2.2.2.1 ho.2.2.2.2.1 old
  have ht := i.t1
  have hv := i.t5
  have hc := i.t4
  have hs := i.sum
  have hb : p u c s ≤ b u v c s ∧ 2*(w u v c s+2*v+6) ≤ b u v c s := upper _ _
  have hq := qLower ht hv
  have hg := k.gain
  have hbase : 2640 ≤ p u c s := by
    have hu := upper (2640 : R) (2200+(u+1))
    have hx := upper (first (u+1)) (4400-3*(u+c))
    have hy := upper (pBase u c) (hi (pPair u s) (pTriple u c s))
    unfold p pBase first
    unfold pBase first at hy
    unfold first at hx
    split <;> grind
  unfold w at hb ⊢
  grind

/- The nonintegral statement is not empty. This retained cell even has
   integer coordinates in scaled units, so all arithmetic is decidable. -/
theorem witness :
    Kept (450 : Rat) 50 150 450 ∧
    Inside (450 : Rat) 50 150 450 450 50 150 450 120 ∧
    (450 : Rat) = 255+195 ∧ (120 : Rat) = 2*(255-195) ∧
    Old (450 : Rat) 255 195 150 2650 := by
  refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem shiftedWitness :
    Kept (430 : Rat) 50 160 450 ∧
    Inside (430 : Rat) 50 160 450 430 50 160 450 120 ∧
    (450 : Rat) = 255+195 ∧ (120 : Rat) = 2*(255-195) ∧
    Old (430 : Rat) 255 195 160 2640 := by
  refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  all_goals decide +kernel

#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.shiftedWitness

theorem positiveDenominator (k : Kept u v c s) (i : Inside u v c s T V C S E)
    (sum : S = Y+Z) (difference : E = 2*(Y-Z)) :
    0 < 4*S*S-E*E ∧ 4*S*S-E*E = 16*Y*Z := by
  have ho := orderAndDomain k i sum difference
  have he : 0 < E ∧ E < 2*S := ho.2.2.2.2.2.2.2.2.2
  have pos : 0 < (2*S-E)*(2*S+E) := OrderedRing.mul_pos (by grind) (by grind)
  grind

theorem momentBound (k : Kept u v c s) :
    left u v s*left u v s + left u v s*right u v c s + right u v c s*right u v c s
      ≤ 12*(s+1)*(s+1) := by
  obtain ⟨hl, hw, hr, _, _⟩ := diagonal k
  have h1 : 0 < (2*(s+1)-left u v s)*(2*(s+1)+left u v s) :=
    OrderedRing.mul_pos (by grind) (by grind)
  have h2 : 0 < (2*(s+1)-right u v c s)*(2*(s+1)+right u v c s) :=
    OrderedRing.mul_pos (by grind) (by grind)
  have h3 : 0 < (right u v c s-left u v s)*right u v c s :=
    OrderedRing.mul_pos (by grind) (by grind)
  grind

#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.witness
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.positiveDenominator
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.momentBound
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.oldBound
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.diagonal
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.tableRange
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.orderAndDomain
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.insertions
#print axioms TwinPrimes.TwinUpperBound.AffineCellCover.clipping

end TwinPrimes.TwinUpperBound.AffineCellCover
