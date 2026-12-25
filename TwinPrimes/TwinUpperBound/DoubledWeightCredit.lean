import Std

/-!
@domain: TwinUpperBound
@role: helper
@status: unconditional
@requires: Std
@provides: base, exceptional, rhs, primeWeight, four, marked, outside, sector, debit, margin, extra_three, four_exact, five_exact, six_exact, no_seven, five_outside, six_marked, zone_exact, corrected_margin, mass_formula, simplex_radii, direct_strip
@combines-with: FiveMarkSign, TwoBandCore, TwoBandExtended

Extra (3) and zone §3. Every sieve weight below is DOUBLED.
The list models the exponents of all factors of a rough squarefree integer,
in units of 1/1000. The order and ring hypotheses do not require division. -/
namespace TwinPrimes.TwinUpperBound.DoubledWeightCredit

def base (rough : Bool) (k : Nat) : Int :=
  if rough then 2 - (k : Int) else 0

def exceptional (k : Nat) : Int := ((k - 2 : Nat) : Int)

def rhs (rough : Bool) (k : Nat) : Int :=
  base rough k + if rough then exceptional k else 0

def primeWeight (prime : Bool) : Int := if prime then 2 else 0

theorem margin (prime rough : Bool) (k : Nat)
    (hp : prime = true → rough = true ∧ k = 0) :
    rhs rough k - primeWeight prime =
      if rough && !prime then ((2 - k : Nat) : Int) else 0 := by
  cases prime <;> cases rough <;>
    simp [rhs, base, primeWeight, exceptional] at * <;> omega

theorem extra_three (prime rough : Bool) (k : Nat)
    (hp : prime = true → rough = true ∧ k = 0) :
    primeWeight prime ≤ rhs rough k := by
  have h := margin prime rough k hp
  split at h <;> omega

/-- Pascal recursion. The three chosen marks in M4 are unordered. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => choose n r + choose n (r + 1)

def four (k : Nat) : Int := (choose k 3 : Int) - if k = 4 then 2 else 0

theorem four_exact (k : Nat) (h : k ≤ 4) : exceptional k = four k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with h | h | h | h | h <;> subst k <;> decide

theorem five_exact (k u : Nat) (h : k + u = 5) (hu : u ≤ 2) :
    exceptional k = 3 - (u : Int) := by
  unfold exceptional
  omega

theorem six_exact : exceptional 6 = 4 := by decide

section Exponents
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] [DecidableLT R]

def marked : List R → Nat
  | [] => 0
  | x :: xs => if x < 258 then marked xs + 1 else marked xs

def outside (xs : List R) : Nat := xs.length - marked xs

def copies (x : R) : Nat → R
  | 0 => 0
  | n + 1 => copies x n + x

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem marked_le (xs : List R) : marked xs ≤ xs.length := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih =>
    simp only [marked, List.length_cons]
    split <;> omega

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem count_split (xs : List R) : marked xs + outside xs = xs.length := by
  have := marked_le xs
  unfold outside
  omega

omit [DecidableLT R] in
theorem copies_mono (x : R) (hx : 0 ≤ x) {m n : Nat} (h : m ≤ n) :
    copies x m ≤ copies x n := by
  induction h with
  | refl => exact Std.le_refl _
  | step h ih => rw [copies]; grind

theorem budget (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t) :
    copies (160 : R) xs.length + copies (98 : R) (outside xs) ≤ xs.sum := by
  induction xs with
  | nil => simp [outside, marked, copies]; grind
  | cons x xs ih =>
    have hx := lo x (by simp)
    have h := ih (fun t ht => lo t (by simp [ht]))
    have hl := marked_le xs
    rw [List.sum_cons, List.length_cons, copies]
    by_cases hm : x < 258
    · have he : outside (x :: xs) = outside xs := by
        simp [outside, marked, hm]
      rw [he]
      grind
    · have he : outside (x :: xs) = outside xs + 1 := by
        simp [outside, marked, hm]
        omega
      rw [he, copies]
      grind

theorem no_seven (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t) (hi : xs.sum ≤ 1000) :
    xs.length ≤ 6 := by
  have h := budget xs lo
  have h0 := copies_mono (98 : R) (by grind) (Nat.zero_le (outside xs))
  apply Classical.byContradiction
  intro h7
  have h1 := copies_mono (160 : R) (by grind) (show 7 ≤ xs.length by omega)
  simp only [copies] at h0 h1
  grind

theorem five_outside (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t) (hi : xs.sum ≤ 1000)
    (hn : xs.length = 5) : outside xs ≤ 2 := by
  have h := budget xs lo
  apply Classical.byContradiction
  intro hu
  have h1 := copies_mono (98 : R) (by grind) (show 3 ≤ outside xs by omega)
  rw [hn] at h
  simp only [copies] at h h1
  grind

theorem six_marked (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t) (hi : xs.sum ≤ 1000)
    (hn : xs.length = 6) : marked xs = 6 := by
  have hc := count_split xs
  have h := budget xs lo
  apply Classical.byContradiction
  intro hk
  have h1 := copies_mono (98 : R) (by grind) (show 1 ≤ outside xs by omega)
  rw [hn] at h
  simp only [copies] at h h1
  grind

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem all_small (xs : List R) (hall : marked xs = xs.length) :
    ∀ x ∈ xs, x < 258 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := marked_le xs
    simp only [marked, List.length_cons] at hall
    split at hall
    · rename_i hx
      simp [hx]
      exact ih (by omega)
    · omega

omit [DecidableLT R] in
theorem ceiling_sum (xs : List R) (hall : ∀ t ∈ xs, t < 258) :
    xs.sum ≤ copies (258 : R) xs.length := by
  induction xs with
  | nil => simp [copies]
  | cons t xs ih =>
    have ht := hall t (by simp)
    have h := ih (fun x hx => hall x (by simp [hx]))
    rw [List.sum_cons, List.length_cons, copies]
    grind

omit [DecidableLT R] in
theorem complement_upper (xs : List R) (hall : ∀ t ∈ xs, t < 258)
    {t : R} (ht : t ∈ xs) :
    xs.sum + 258 ≤ copies (258 : R) xs.length + t := by
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    have hx := hall x (by simp)
    have hs : ∀ t ∈ xs, t < 258 := fun t h => hall t (by simp [h])
    rw [List.sum_cons, List.length_cons, copies]
    rcases List.mem_cons.mp ht with h | h
    · have h1 := ceiling_sum xs hs
      grind
    · have h1 := ih hs h
      grind

theorem complement_lower (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t)
    {t : R} (ht : t ∈ xs) :
    copies (160 : R) xs.length + t ≤ xs.sum + 160 := by
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    have hx := lo x (by simp)
    have hs : ∀ t ∈ xs, 160 ≤ t := fun t h => lo t (by simp [h])
    rw [List.sum_cons, List.length_cons, copies]
    rcases List.mem_cons.mp ht with h | h
    · have h1 := budget xs hs
      have h2 := copies_mono (98 : R) (by grind) (Nat.zero_le (outside xs))
      rw [copies] at h2
      grind
    · have h1 := ih hs h
      grind

theorem four_simplex (xs : List R) (hn : xs.length = 4) (hm : marked xs = 4)
    (htotal : xs.sum = 1000) {t : R} (ht : t ∈ xs) :
    226 ≤ t ∧ t < 258 := by
  have hall := all_small xs (hm.trans hn.symm)
  have hc := complement_upper xs hall ht
  rw [hn] at hc
  simp only [copies] at hc
  have h := hall t ht
  grind

theorem six_ceiling (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t) (hi : xs.sum ≤ 1000)
    (hn : xs.length = 6) {t : R} (ht : t ∈ xs) :
    t ≤ 200 := by
  have hc := complement_lower xs lo ht
  rw [hn] at hc
  simp only [copies] at hc
  grind

theorem three_too_small (xs : List R) (hfloor : 774 < xs.sum)
    (hn : xs.length ≤ 3) : marked xs ≤ 2 := by
  have hl := marked_le xs
  apply Classical.byContradiction
  intro hk
  have hall := all_small xs (by omega)
  have hs := ceiling_sum xs hall
  rw [show xs.length = 3 by omega] at hs
  simp only [copies] at hs
  grind

/-- Doubled zone correction, split by the TOTAL factor count.
The five-factor debit counts each outside position separately. -/
def sector (xs : List R) : Int :=
  if xs.length = 4 then four (marked xs)
  else if xs.length = 5 then 3 - (outside xs : Int)
  else if xs.length = 6 then 4
  else 0

theorem zone_exact (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t)
    (hfloor : 774 < xs.sum) (hi : xs.sum ≤ 1000) :
    exceptional (marked xs) = sector xs := by
  have hn := no_seven xs lo hi
  have hc := count_split xs
  unfold sector
  split
  · exact four_exact _ (by omega)
  split
  · rename_i h5
    exact five_exact _ _ (by omega) (five_outside xs lo hi h5)
  split
  · rename_i h6
    rw [six_marked xs lo hi h6]
    exact six_exact
  · have h := three_too_small xs hfloor (by omega)
    unfold exceptional
    omega

theorem corrected_margin (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t)
    (hfloor : 774 < xs.sum) (hi : xs.sum ≤ 1000)
    (prime : Bool) (hp : prime = true → marked xs = 0) :
    base true (marked xs) + sector xs - primeWeight prime =
      if !prime then ((2 - marked xs : Nat) : Int) else 0 := by
  rw [← zone_exact xs lo hfloor hi]
  simpa only [rhs, Bool.true_and, ↓reduceIte] using
    margin prime true (marked xs) (fun h => ⟨rfl, hp h⟩)

/-- Upper endpoint is excluded from the marked band. -/
def debit (x : R) : Nat := if x < 258 then 0 else 1

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem outside_sum (xs : List R) : outside xs = (xs.map debit).sum := by
  induction xs with
  | nil => simp [outside, marked]
  | cons x xs ih =>
    have hc := count_split xs
    have hc' := count_split (x :: xs)
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [marked, List.length_cons] at hc'
    unfold debit
    by_cases h : x < 258 <;> simp [h] at hc' ⊢ <;> omega

theorem five_positional (xs : List R) (lo : ∀ t ∈ xs, 160 ≤ t)
    (hi : xs.sum ≤ 1000) (hn : xs.length = 5) :
    exceptional (marked xs) = 3 - ((xs.map debit).sum : Int) := by
  rw [← outside_sum]
  exact five_exact _ _ ((count_split xs).trans hn) (five_outside xs lo hi hn)

omit [DecidableLT R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Mass calculation conditional on equality of the five position masses.
All terms on the left are doubled. -/
theorem mass_formula (M4 A4 M5 A5 M6 q₁ q₂ q₃ q₄ q₅ : R)
    (h₁ : q₁ = A5) (h₂ : q₂ = A5) (h₃ : q₃ = A5)
    (h₄ : q₄ = A5) (h₅ : q₅ = A5) :
    M4 - 2*A4 + (3*M5 - (q₁ + q₂ + q₃ + q₄ + q₅)) + 4*M6 =
      M4 - 2*A4 + 3*M5 - 5*A5 + 4*M6 := by grind

omit [DecidableLT R] in
/-- At the limiting simplex, the four deficits or the excesses over
the lower thresholds determine the respective radii. -/
theorem simplex_radii :
    4*(258 : R) - 1000 = 32 ∧
    1000 - 5*(160 : R) = 200 ∧
    1000 - 4*(160 : R) - 258 = 102 ∧
    1000 - 6*(160 : R) = 40 ∧
    (160 : R) < 1000 - 3*258 ∧ 3*(258 : R) + 2*160 > 1000 ∧
    7*(160 : R) > 1000 := by grind

omit [DecidableLT R] in
/-- On the additional direct strip h=1000-3t/2 and d=h-t.
The table argument is bounded after clearing denominators. -/
theorem direct_strip (t h d : R) (hlo : 257 ≤ t) (hhi : t ≤ 258)
    (hh : 2*h = 2000 - 3*t) (hd : d = h-t) :
    2*h ≤ 1000+t ∧ 355 ≤ d ∧ 2*160 < d ∧ 2*t < h ∧ t < 370 ∧
      5370*d ≤ 12000*160 := by grind

end Exponents
end TwinPrimes.TwinUpperBound.DoubledWeightCredit

#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.margin
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.extra_three
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.four_exact
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.five_exact
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.six_exact
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.no_seven
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.five_outside
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.six_marked
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.four_simplex
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.six_ceiling
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.three_too_small
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.zone_exact
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.corrected_margin

#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.outside_sum
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.five_positional
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.mass_formula
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.simplex_radii
#print axioms TwinPrimes.TwinUpperBound.DoubledWeightCredit.direct_strip
