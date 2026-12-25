import TwinPrimes.TwinUpperBound.LocalWindowTransfer
import TwinPrimes.TwinUpperBound.SingularSeriesEndpoints

/-!
@domain: TwinUpperBound
@role: theorem
@status: conditional-on:WindowEstimate,Evaluations
@requires: TwinPrimes.TwinUpperBound.LocalWindowTransfer, TwinPrimes.TwinUpperBound.SingularSeriesEndpoints
@provides: D, referencePrice, Inputs, price, mass, prime, first, shifted, retained, anchor, terminal, terms, coefficient, WindowEstimate, Evaluations, bound, coefficient_le, standard_limsup_le, standard_limsup_lt, standard_eventually
@combines-with: LocalWindowTransfer, SingularSeriesEndpoints, FixedCutoffBridge

Conditional enhanced bound, beta = 0.259555. The window input must
hold for ONE simultaneous choice of all the savings. The cell estimates
are separate hypotheses. No quadrature or distribution theorem is asserted. -/

open Filter
noncomputable section
namespace TwinPrimes.TwinUpperBound.EnhancedBetaBound
open DyadicWindowing

open LocalWindowTransfer (T)
open SingularSeriesEndpoints (standardCount singularSeries singularSeries_pos)

def D : ℝ := 1000000000000000000

/-- This exact price is the reference for the sector calculation. Only
the final upper bound on the positive product uses a rounded-up price. -/
def referencePrice : ℝ := 973189778385205 / (3 * T)

structure Inputs where
  integral : ℝ
  p160 : ℝ
  p200 : ℝ
  p220 : ℝ
  p249 : ℝ
  p250 : ℝ
  p257 : ℝ
  extension : ℝ
  K2 : ℝ
  K3 : ℝ
  K4 : ℝ
  K5 : ℝ
  M4 : ℝ
  B4 : ℝ
  A5 : ℝ
  B5 : ℝ
  A6 : ℝ
  sector : ℝ
  G2 : ℝ
  G3 : ℝ
  G4 : ℝ
  G2' : ℝ
  G3' : ℝ
  G4' : ℝ
  w220 : ℝ
  w240 : ℝ
  w250 : ℝ
  w257 : ℝ
  tail : ℝ
  slopeFactor : ℝ
  third : ℝ
  third' : ℝ
  fifthOrd : ℝ
  fifthRec : ℝ
  uniform3A : ℝ
  uniform3B : ℝ
  uniform2C : ℝ
  insert4C : ℝ
  anchor4A : ℝ
  anchor4B : ℝ
  shortOrd : ℝ
  shortRec : ℝ

def price (a : Inputs) : ℝ := 10 / 3 - (a.K2 + a.K3 + a.K4 + a.K5)
def mass (a : Inputs) : ℝ := (a.M4 - 2*a.B4 + 3*a.A5 - 5*a.B5 + 4*a.A6) / 2
def prime (a : Inputs) : ℝ := a.p160 + a.p200 + a.p220 + a.p249 + a.p250 + a.p257
def first (a : Inputs) : ℝ := (a.w220 + a.w240 + a.w250 + a.w257) / 2 + a.tail
def shifted (a : Inputs) : ℝ := a.slopeFactor * (a.third + a.third' / 2)
def retained (a : Inputs) : ℝ :=
  a.uniform3A + (a.uniform3B + a.uniform2C + a.insert4C) / 2
def anchor (a : Inputs) : ℝ := a.anchor4A + a.anchor4B / 2
def terminal (a : Inputs) : ℝ := retained a + anchor a + (a.shortOrd + a.shortRec)

/-- The last two pieces of the short row, the extension, the tail and
both fifth terms already include their outer weights. -/
def terms (a : Inputs) : LocalWindowTransfer.Terms where
  U := 10 / 3 * (1 + a.integral)
  P := prime a
  DP := a.extension
  C := referencePrice
  e := mass a
  G2 := a.G2
  G3 := a.G3
  G4 := a.G4
  G2' := a.G2'
  G3' := a.G3'
  G4' := a.G4'
  J1 := first a
  J3 := shifted a
  J5ord := a.fifthOrd
  J5rec := a.fifthRec

def coefficient (a : Inputs) : ℝ :=
  LocalWindowTransfer.coefficient (terms a) - a.sector - terminal a

/-- The window inequality is needed at the fixed admissible reference
price. The credit must be for that exact price, even if the kernel
evaluations happen to allow a lower one. -/
def WindowEstimate (S : ℝ) (a : Inputs) : Prop :=
  price a ≤ referencePrice →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    localCount x ≤ (coefficient a + ε) * (mainTerm S x / 2)

structure Evaluations (a : Inputs) : Prop where
  upper : a.integral ≤ 9267332999010 / T
  p160 : 51606124816119 / T ≤ a.p160
  p200 : 18556655189006 / T ≤ a.p200
  p220 : 21421596147525 / T ≤ a.p220
  p249 : 633649787937 / T ≤ a.p249
  p250 : 3822654349917 / T ≤ a.p250
  p257 : 445211027909 / T ≤ a.p257
  extension : 3196085401724086 / D ≤ a.extension
  k2 : 1504128661335 / T ≤ a.K2
  k3 : 5350955275779 / T ≤ a.K3
  k4 : 1810999301760 / T ≤ a.K4
  k5 : 270657299391 / T ≤ a.K5
  nonneg : 0 ≤ mass a
  m4 : a.M4 ≤ 50201834182967674 / D
  b4 : 99431774511834 / D ≤ a.B4
  a5 : a.A5 ≤ 1847699514183549 / D
  b5 : 122337472661326 / D ≤ a.B5
  a6 : a.A6 ≤ 55481381040 / D
  sector : 2285478618903 / 10000000000000000 ≤ a.sector
  g2 : 1362556085928 / T ≤ a.G2
  g3 : 1507917792424 / T ≤ a.G3
  g4 : 211218165438 / T ≤ a.G4
  g2' : 141665456182 / T ≤ a.G2'
  g3' : 2983904035211 / T ≤ a.G3'
  g4' : 1721128720999 / T ≤ a.G4'
  w220 : 891127080764 / T ≤ a.w220
  w240 : 446382510035 / T ≤ a.w240
  w250 : 333193410096 / T ≤ a.w250
  w257 : 129439994613 / T ≤ a.w257
  tail : 1388334550737049378476548551 / D / T ≤ a.tail
  factor : 101230678358996 / T ≤ a.slopeFactor
  third : 366224437212 / T ≤ a.third
  third' : 370939003725 / T ≤ a.third'
  fifthOrd : 737853564612 / T ≤ a.fifthOrd
  fifthRec : 56225138951 / T ≤ a.fifthRec
  uniform3A : 61160859 / T ≤ a.uniform3A
  uniform3B : 2787301760 / T ≤ a.uniform3B
  uniform2C : 227726368 / T ≤ a.uniform2C
  insert4C : 2436871632 / T ≤ a.insert4C
  anchor4A : 173389766905 / T ≤ a.anchor4A
  anchor4B : 155080481071 / T ≤ a.anchor4B
  shortOrd : 37115600596 / T ≤ a.shortOrd
  shortRec : 1546873324 / T ≤ a.shortRec

variable {a : Inputs}

theorem prime_lower (h : Evaluations a) : 96485891318413 / T ≤ prime a := by
  have hp := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    h.p160 h.p200) h.p220) h.p249) h.p250) h.p257
  exact le_trans (by norm_num [T]) hp

theorem extension_round :
    319608540172 / T ≤ 3196085401724086 / D ∧ 3196085401724086 / D < 319608540173 / T := by
  norm_num [T,D]

theorem extension_lower (h : Evaluations a) : 319608540172 / T ≤ a.extension :=
  extension_round.1.trans h.extension

theorem price_le (h : Evaluations a) : price a ≤ referencePrice := by
  have hk := add_le_add (add_le_add (add_le_add h.k2 h.k3) h.k4) h.k5
  exact (sub_le_sub_left hk (10 / 3)).trans (by norm_num [referencePrice, T])

theorem price_round :
    324396592795068 / T < referencePrice ∧ referencePrice ≤ 324396592795069 / T := by
  norm_num [referencePrice, T]

def massUpper : ℝ :=
  (50201834182967674 / D - 2 * (99431774511834 / D) + 3 * (1847699514183549 / D)
    - 5 * (122337472661326 / D) + 4 * (55481381040 / D)) / 2

theorem mass_round :
    2746730186935 / T < massUpper ∧ massUpper ≤ 2746730186936 / T := by
  norm_num [massUpper,D,T]

theorem mass_le (h : Evaluations a) : mass a ≤ 2746730186936 / T := by
  have h1 := sub_le_sub h.m4 (mul_le_mul_of_nonneg_left h.b4 (by norm_num : (0 : ℝ) ≤ 2))
  have h2 := add_le_add h1 (mul_le_mul_of_nonneg_left h.a5 (by norm_num : (0 : ℝ) ≤ 3))
  have h3 := sub_le_sub h2 (mul_le_mul_of_nonneg_left h.b5 (by norm_num : (0 : ℝ) ≤ 5))
  have h4 := add_le_add h3 (mul_le_mul_of_nonneg_left h.a6 (by norm_num : (0 : ℝ) ≤ 4))
  exact (div_le_div_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 2)).trans mass_round.2

theorem ordinary_lower (h : Evaluations a) : 5505041149986 / T ≤ LocalWindowTransfer.ordinary (terms a) := by
  have u := add_le_add (add_le_add h.g2 h.g3) h.g4
  have p := add_le_add (add_le_add h.g2' h.g3') h.g4'
  exact le_trans (by norm_num [T])
    (add_le_add u (div_le_div_of_nonneg_right p (by norm_num : (0 : ℝ) ≤ 2)))

theorem tail_round :
    1388334550 / T ≤ 1388334550737049378476548551 / D / T ∧
    1388334550737049378476548551 / D / T < 1388334551 / T := by
  norm_num [D,T]

theorem first_lower (h : Evaluations a) : 901459832304 / T ≤ first a := by
  have hw := add_le_add (add_le_add (add_le_add h.w220 h.w240) h.w250) h.w257
  have hu : 1800142995508 / T ≤ a.w220 + a.w240 + a.w250 + a.w257 :=
    le_trans (by norm_num [T]) hw
  exact le_trans (by norm_num [T]) (add_le_add
    (div_le_div_of_nonneg_right hu (by norm_num : (0 : ℝ) ≤ 2)) (tail_round.1.trans h.tail))

theorem shifted_round :
    558483516990 / T ≤ 101230678358996 / T * (366224437212 / T + 370939003725 / T / 2) ∧
    101230678358996 / T * (366224437212 / T + 370939003725 / T / 2) < 558483516991 / T := by
  exact ⟨LocalWindowTransfer.round_j3 le_rfl, by norm_num [T]⟩

theorem shifted_lower (h : Evaluations a) : 558483516990 / T ≤ shifted a := by
  have hv := add_le_add h.third (div_le_div_of_nonneg_right h.third' (by norm_num : (0 : ℝ) ≤ 2))
  exact shifted_round.1.trans (mul_le_mul h.factor hv (by norm_num [T])
    ((by norm_num [T] : (0 : ℝ) ≤ 101230678358996 / T).trans h.factor))

theorem fifth_lower (h : Evaluations a) : 794078703563 / T ≤ a.fifthOrd + a.fifthRec :=
  le_trans (by norm_num [T]) (add_le_add h.fifthOrd h.fifthRec)

theorem retained_lower (h : Evaluations a) : 5574221478 / (2*T) ≤ retained a := by
  have hb := add_le_add (add_le_add h.uniform3B h.uniform2C) h.insert4C
  exact le_trans (by norm_num [T]) (add_le_add h.uniform3A
    (div_le_div_of_nonneg_right hb (by norm_num : (0 : ℝ) ≤ 2)))

theorem anchor_lower (h : Evaluations a) : 501860014881 / (2*T) ≤ anchor a :=
  le_trans (by norm_num [T]) (add_le_add h.anchor4A
    (div_le_div_of_nonneg_right h.anchor4B (by norm_num : (0 : ℝ) ≤ 2)))

theorem short_lower (h : Evaluations a) : 38662473920 / T ≤ a.shortOrd + a.shortRec :=
  le_trans (by norm_num [T]) (add_le_add h.shortOrd h.shortRec)

theorem terminal_lower (h : Evaluations a) : 584759184199 / (2*T) ≤ terminal a :=
  le_trans (by norm_num [T]) (add_le_add (add_le_add (retained_lower h) (anchor_lower h))
    (short_lower h))

def bound : ℝ :=
  10 / 3 * (1 + 9267332999010 / T) - 96485891318413 / T / 2 - 319608540172 / T +
  324396592795069 / T * (2746730186936 / T) -
  5505041149986 / T - 901459832304 / T - 558483516990 / T - 794078703563 / T -
  2285478618903 / 10000000000000000 - 584759184199 / (2*T)

theorem coefficient_le (h : Evaluations a) : coefficient a ≤ bound := by
  have hu := mul_le_mul_of_nonneg_left (add_le_add_right h.upper 1)
    (by norm_num : (0 : ℝ) ≤ 10 / 3)
  have hp := div_le_div_of_nonneg_right (prime_lower h) (by norm_num : (0 : ℝ) ≤ 2)
  have hc := mul_le_mul price_round.2 (mass_le h) h.nonneg (by norm_num [T])
  have base := add_le_add (sub_le_sub (sub_le_sub hu hp) (extension_lower h)) hc
  have s := sub_le_sub (sub_le_sub base (ordinary_lower h)) (first_lower h)
  have t := sub_le_sub (sub_le_sub s (shifted_lower h)) (fifth_lower h)
  exact sub_le_sub (sub_le_sub t h.sector) (terminal_lower h)

theorem exact_bound :
    bound = 11868670900845649379415881969 / 3750000000000000000000000000 := by
  norm_num [bound, T]

theorem bound_nonneg : 0 ≤ bound := by rw [exact_bound]; norm_num
theorem bound_round :
    316497890689217 / T < bound ∧ bound < 316497890689218 / T := by
  rw [exact_bound]
  norm_num [T]
theorem bound_lt : bound < 3.164979 := by rw [exact_bound]; norm_num
theorem round_minimal : 3.164978 < bound := by rw [exact_bound]; norm_num

theorem local_from_window {S : ℝ} (hw : WindowEstimate S a) (he : Evaluations a) :
    LocalUpper S bound := by
  intro d hd
  have h := hw (price_le he) (d - coefficient a) (sub_pos.mpr ((coefficient_le he).trans_lt hd))
  rwa [add_sub_cancel] at h

theorem count_limsup_le (hw : WindowEstimate singularSeries a) (he : Evaluations a) :
    limsup (fun x => count x / mainTerm singularSeries x) atTop ≤ bound :=
  global_limsup singularSeries_pos bound_nonneg (local_from_window hw he)

theorem standard_limsup_le (hw : WindowEstimate singularSeries a) (he : Evaluations a) :
    limsup (fun x => standardCount x / mainTerm singularSeries x) atTop ≤ bound :=
  SingularSeriesEndpoints.standard_limsup singularSeries_pos bound_nonneg (local_from_window hw he)

theorem standard_limsup_lt (hw : WindowEstimate singularSeries a) (he : Evaluations a) :
    limsup (fun x => standardCount x / mainTerm singularSeries x) atTop < 3.164979 :=
  (standard_limsup_le hw he).trans_lt bound_lt

theorem standard_eventually (hw : WindowEstimate singularSeries a) (he : Evaluations a) :
    ∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.164979 :=
  SingularSeriesEndpoints.standard_eventually singularSeries_pos bound_nonneg (local_from_window hw he) bound_lt

#print axioms price_le
#print axioms price_round
#print axioms extension_round
#print axioms mass_round
#print axioms tail_round
#print axioms shifted_round
#print axioms terminal_lower
#print axioms coefficient_le
#print axioms exact_bound
#print axioms bound_round
#print axioms round_minimal
#print axioms count_limsup_le
#print axioms standard_limsup_le
#print axioms standard_limsup_lt
#print axioms standard_eventually
end TwinPrimes.TwinUpperBound.EnhancedBetaBound
