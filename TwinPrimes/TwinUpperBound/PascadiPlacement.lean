import Std

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Std
@provides: Room, Pack, Good, OddSupport, any_split, selected, ordinary_short, ordinary_long, odd_room, even_room, append_room, signs, first_part
@combines-with: SignedMajorant, FiveMarkSign, GreedyChainCut

# Upper Sieve Modulus Placement

Exponents in a common integer scale `N`, representing one.
Finite linear statements used in Part I, Lemma 3, Part II,
Sections 6 and 11, and Part IV. The two capacities at each
step are precisely the available exponents before inserting
the next factor. No statement about asymptotic distribution
of primes or separability of weights is made in this file.
-/

namespace TwinPrimes.TwinUpperBound.PascadiPlacement

-- The list gives the successive upper exponents of the marks.
-- A reserve d is left for a factor that can itself be split.
def Room (d S : Int) : List Int → Prop
  | [] => d ≤ S
  | y :: ys => 0 ≤ y ∧ 2 * y ≤ S ∧ Room d (S - y) ys

-- Existence of a placement, consuming each mark exactly once.
inductive Pack (d : Int) : Int → Int → List Int → Prop where
  | done {a b : Int} : 0 ≤ a → 0 ≤ b → d ≤ a + b → Pack d a b []
  | first {a b y : Int} {ys : List Int} :
      0 ≤ y → y ≤ a → Pack d (a - y) b ys → Pack d a b (y :: ys)
  | second {a b y : Int} {ys : List Int} :
      0 ≤ y → y ≤ b → Pack d a (b - y) ys → Pack d a b (y :: ys)

theorem any_split (d S a b : Int) (ys : List Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : S = a + b)
    (room : Room d S ys) : Pack d a b ys := by
  induction ys generalizing S a b with
  | nil =>
    simp only [Room] at room
    exact .done ha hb (by omega)
  | cons y ys ih =>
    simp only [Room] at room
    obtain ⟨hy, hsize, next⟩ := room
    by_cases h : y ≤ a
    · exact .first hy h (ih (S - y) (a - y) b (by omega) hb (by omega) next)
    · exact .second hy (by omega) (ih (S - y) a (b - y) ha (by omega) (by omega) next)

-- The numerical hypotheses on the three modulus factors
-- in Pascadi, Proposition 4.4. The small divisor is included in c.
def Good (N t e a b c : Int) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ t - e ∧
  2 * t + b + 2 * c ≤ N - 15 * e ∧ 2 * t + 5 * b + 2 * c ≤ 2 * N - 40 * e

-- x is the total exponent of the selected group. On the first
-- branch it occupies group two. On the second it is placed with
-- the list in groups one and two. The small divisor has budget z.
-- Here l is the loss in the first capacity (epsilon in Section 11,
-- kappa/10 in Section 6). We allow up to delta for either l or z.
theorem selected (N t H x δ e l z d : Int) (ys : List Int)
    (eps : 0 < e)
    (loss : e ≤ l) (budget : l ≤ δ)
    (size : 0 ≤ z) (size' : z ≤ δ)
    (start : l ≤ t) (stop : 100 * t ≤ 37 * N)
    (high : N ≤ 2 * H)
    (rising : 2 * H ≤ N + x - 200 * δ) (falling : 2 * H ≤ 2 * N - 3 * x - 200 * δ)
    (group : 0 ≤ x) (canSplit : 2 * x ≤ H)
    (room : Room d (H - x) ys) :
    H + z < N ∧ 8 * (H + z) < 5 * N ∧
    ((t - l ≤ H - x ∧ Good N t e (t - l) x (H - x - (t - l) + z) ∧
      Pack d (t - l) (H - x - (t - l)) ys) ∨
     (H - x < t - l ∧ Good N t e (t - l) (H - (t - l)) z ∧
      Pack d (t - l) (H - (t - l)) (x :: ys))) := by
  have top : 8 * H ≤ 5 * N - 800 * δ := by omega
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : t - l ≤ H - x
  · left
    refine ⟨h, ?_, ?_⟩
    · unfold Good
      omega
    · exact any_split d (H - x) _ _ ys (by omega) (by omega) (by omega) room
  · right
    refine ⟨by omega, ?_, ?_⟩
    · unfold Good
      omega
    · have full : Room d H (x :: ys) := ⟨group, canSplit, room⟩
      exact any_split d H _ _ (x :: ys) (by omega) (by omega) (by omega) full

-- Short variable in the ordinary upper support. The auxiliary
-- scale is X' = X^(1-10 delta), with delta' log_X X' = epsilon.
-- The premise on a,b,c is the output of Proposition 5.2 before
-- attaching the small divisor. The conclusion checks the scale
-- range, the support level and both stricter convolution bounds.
theorem ordinary_short (N t δ e z a b c : Int)
    (small : 100000 * δ < N) (eps : 0 < e) (margin : 1000 * e ≤ δ)
    (size : 0 ≤ z) (size' : 8 * z ≤ δ)
    (start : 2 * e ≤ t) (stop : 4 * t ≤ N)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (first : a ≤ t - e)
    (second : 2 * t + b + 2 * c ≤ N - 10 * δ - e)
    (third : 2 * t + 5 * b + 2 * c ≤ 2 * (N - 10 * δ) - e) :
    100000 * e < N - 10 * δ ∧ 3 * t ≤ N - 10 * δ + 3 * e ∧
    3 * N - 250 * δ ≤ 3 * (N - 10 * δ) - 250 * e ∧
    Good N t e a b (c + z) := by
  unfold Good
  omega

-- In the other ordinary range the original scale works directly.
theorem ordinary_long (N t δ e z a b c : Int)
    (small : 100000 * δ < N) (eps : 0 < e) (margin : 1000 * e ≤ δ)
    (size : 0 ≤ z) (size' : 8 * z ≤ δ)
    (start : N ≤ 4 * t) (stop : 3 * t ≤ N + 3 * e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (first : a ≤ t - δ)
    (second : 2 * t + b + 2 * c ≤ N - δ)
    (third : 2 * t + 5 * b + 2 * c ≤ 2 * N - δ) :
    2 * δ ≤ t ∧ 3 * t ≤ N + 3 * δ ∧ Good N t e a b (c + z) := by
  unfold Good
  omega

-- Odd cubic tests on a descending list, grouped in consecutive
-- pairs. Only the ordering within each pair is needed here.
inductive OddSupport : Int → List Int → Prop where
  | none {S : Int} : 0 ≤ S → OddSupport S []
  | last {S a : Int} : 0 ≤ a → 3 * a ≤ S → OddSupport S [a]
  | pair {S a b : Int} {ys : List Int} :
      0 ≤ b → b ≤ a → 3 * a ≤ S → OddSupport (S - a - b) ys →
      OddSupport S (a :: b :: ys)

theorem odd_room (S : Int) (ys : List Int) (support : OddSupport S ys) :
    Room 0 S ys := by
  induction support with
  | none h => exact h
  | last ha ht =>
    simp only [Room]
    omega
  | pair hb hba ht _ ih =>
    simp only [Room]
    exact ⟨by omega, by omega, hb, by omega, ih⟩

-- For even cubic tests first use the initial square test.
theorem even_room (S a : Int) (ys : List Int)
    (ha : 0 ≤ a) (sq : 2 * a ≤ S) (support : OddSupport (S - a) ys) :
    Room 0 S (a :: ys) := by
  exact ⟨ha, sq, odd_room _ _ support⟩

-- The two room tests can be concatenated when the residual list
-- is placed after the marks. Extra unused room is harmless.
theorem append_room (S d : Int) (ys zs : List Int)
    (marks : Room d S ys) (rest : Room 0 d zs) :
    Room 0 S (ys ++ zs) := by
  have enlarge : ∀ (ws : List Int) (a b : Int), a ≤ b →
      Room 0 a ws → Room 0 b ws := by
    intro ws
    induction ws with
    | nil =>
      intro a b hab r
      simp only [Room] at r ⊢
      omega
    | cons w ws ih =>
      intro a b hab r
      simp only [Room] at r ⊢
      exact ⟨r.1, by omega, ih (a - w) (b - w) (by omega) r.2.2⟩
  induction ys generalizing S with
  | nil =>
    simp only [Room] at marks
    exact enlarge zs d S marks rest
  | cons y ys ih =>
    simp only [Room] at marks
    simp only [List.cons_append, Room]
    exact ⟨marks.1, marks.2.1, ih _ marks.2.2⟩

-- Every subset of the primes dividing a fixed integer is counted
-- once: skip the first prime, or include it with a sign change.
-- The first coordinate tests at odd positions, the second at even
-- positions. A failed test in the include branch drops that branch.
def weights (S : Int) : List Int → Int × Int
  | [] => (1, 1)
  | y :: ys =>
    let skip := weights S ys
    let take := weights (S - y) ys
    (skip.1 - (if 3 * y ≤ S then take.2 else 0), skip.2 - take.1)

def avoids (ys : List Int) : Int := if ys = [] then 1 else 0

theorem signs (S : Int) (ys : List Int) :
    (weights S ys).2 ≤ avoids ys ∧ avoids ys ≤ (weights S ys).1 := by
  induction ys generalizing S with
  | nil => simp [weights, avoids]
  | cons y ys ih =>
    have skip := ih S
    have take := ih (S - y)
    have nonneg : 0 ≤ avoids ys := by unfold avoids; split <;> decide
    have zero : avoids (y :: ys) = 0 := by simp [avoids]
    simp only [zero, weights]
    split <;> omega

-- Part I, Lemma 3 uses a different threshold from Part II.
-- With eta removed from h(x), the short test uses t itself,
-- even though the capacity in group one is t - 2*e.
theorem first_part (N t H x eta e d : Int) (ys : List Int)
    (margin : 100 * e < eta) (eps : 0 < e)
    (start : 2 * e ≤ t) (stop : 3 * t ≤ N + 3 * e)
    (high : N ≤ 2 * H)
    (rising : 2 * H ≤ N + x - 2 * eta) (falling : 2 * H ≤ 2 * N - 3 * x - 2 * eta)
    (group : 0 ≤ x) (canSplit : 2 * x ≤ H)
    (room : Room d (H - x) ys) :
    ((t ≤ H - x ∧ Good N t e (t - 2 * e) x (H - x - (t - 2 * e)) ∧
      Pack d (t - 2 * e) (H - x - (t - 2 * e)) ys) ∨
     (H - x < t ∧ Good N t e (t - 2 * e) (H - (t - 2 * e)) 0 ∧
      Pack d (t - 2 * e) (H - (t - 2 * e)) (x :: ys))) := by
  have top : 8 * H ≤ 5 * N - 8 * eta := by omega
  by_cases h : t ≤ H - x
  · left
    refine ⟨h, ?_, ?_⟩
    · unfold Good
      omega
    · exact any_split d (H - x) _ _ ys (by omega) (by omega) (by omega) room
  · right
    refine ⟨by omega, ?_, ?_⟩
    · unfold Good
      omega
    · have full : Room d H (x :: ys) := ⟨group, canSplit, room⟩
      exact any_split d H _ _ (x :: ys) (by omega) (by omega) (by omega) full

#print axioms first_part
#print axioms odd_room
#print axioms even_room
#print axioms append_room
#print axioms signs
#print axioms any_split
#print axioms selected
#print axioms ordinary_short
#print axioms ordinary_long

end TwinPrimes.TwinUpperBound.PascadiPlacement
