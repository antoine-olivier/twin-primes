import TwinPrimes.TwinUpperBound.SingularSeriesEndpoints
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic

/-!
@domain: TwinUpperBound
@role: theorem
@status: unconditional
@requires: TwinPrimes.TwinUpperBound.SingularSeriesEndpoints, Mathlib.Data.Nat.PrimeFin, Mathlib.Data.Nat.Factorization.Basic
@provides: base, primeInd, Rough, sift, marks, marked, excess, siftedCount, markedCount, exceptionalCost, Separate, ByStrip, stratum, extensionCount, extra_three, signed_sum, signed_powers, local_upper, window_estimate, standard_lt, at_most_six, exceptional_strata, combine_strips, window_by_strip, signed_identity, local_strata
@combines-with: DyadicWindowing, LocalWindowTransfer, SingularSeriesEndpoints, FixedCutoffBridge

Extra (3), with actual smaller primes in the open window. The lower
cutoff z is included among the marks, the upper cutoff y is excluded.
The three analytic estimates below are separate and remain hypotheses.
-/

open Filter
open scoped Classical
noncomputable section
namespace TwinPrimes.TwinUpperBound.SignedWindowIdentity
open DyadicWindowing LocalWindowTransfer

/-- Smaller primes in the open window, before testing the larger integer. -/
def base (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter fun p =>
    p.Prime ∧ x / 2 < p ∧ (p : ℝ) + 2 < x

theorem mem_base {x : ℝ} {p : ℕ} :
    p ∈ base x ↔ p.Prime ∧ x / 2 < p ∧ (p : ℝ) + 2 < x := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
  have hp : (p : ℝ) ≤ x := by linarith only [h.2.2]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp)), h⟩

theorem window_eq_image (x : ℝ) :
    window x = ((base x).filter fun p => (p + 2).Prime).image (fun p => p + 2) := by
  ext n
  constructor
  · intro hn
    obtain ⟨ht, hlo, hhi⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hn', hp⟩ := Finset.mem_filter.mp ht
    have h2 := hn'.two_le
    have he : n - 2 + 2 = n := Nat.sub_add_cancel h2
    refine Finset.mem_image.mpr ⟨n - 2, Finset.mem_filter.mpr ⟨?_, he.symm ▸ hn'⟩, he⟩
    rw [mem_base, Nat.cast_sub h2, Nat.cast_ofNat]
    exact ⟨hp, hlo, by linarith⟩
  · intro hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hb, ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp', hlo, hhi⟩ := mem_base.mp hb
    have hu : ((p + 2 : ℕ) : ℝ) < x := by simpa using hhi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ht, by simpa⟩, ?_, hu⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu.le))
    · simpa using hlo

def primeInd (m : ℕ) : ℝ := if m.Prime then 1 else 0

theorem count_eq (x : ℝ) :
    localCount x = ∑ p ∈ base x, primeInd (p + 2) := by
  have hinj : Function.Injective (fun p : ℕ => p + 2) :=
    fun _ _ he => Nat.add_right_cancel he
  unfold localCount primeInd
  rw [window_eq_image, Finset.card_image_of_injective _ hinj, Finset.sum_boole]

def Rough (z : ℝ) (m : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ m → z ≤ r

def sift (z : ℝ) (m : ℕ) : ℝ := if Rough z m then 1 else 0

def marks (z y : ℝ) (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun q => z ≤ q ∧ (q : ℝ) < y

theorem mem_marks {z y : ℝ} {m q : ℕ} :
    q ∈ marks z y m ↔ (q.Prime ∧ q ∣ m ∧ m ≠ 0) ∧ z ≤ q ∧ (q : ℝ) < y := by
  rw [marks, Finset.mem_filter, Nat.mem_primeFactors]

def marked (z y : ℝ) (m : ℕ) : ℝ :=
  ∑ q ∈ marks z y m, sift z (m / q)

def excess (z y : ℝ) (m : ℕ) : ℝ :=
  sift z m * max (((marks z y m).card : ℝ) / 2 - 1) 0

/-- A marked prime cannot be an obstruction to roughness, even at equality. -/
theorem rough_quotient {z y : ℝ} {m q : ℕ} (hq : q ∈ marks z y m) :
    Rough z (m / q) ↔ Rough z m := by
  obtain ⟨⟨hprime, hd, _⟩, hlow, _⟩ := mem_marks.mp hq
  constructor
  · intro h r hr hrm
    rw [← Nat.div_mul_cancel hd] at hrm
    rcases hr.dvd_mul.mp hrm with hdiv | hdiv
    · exact h r hr hdiv
    · rwa [(Nat.prime_dvd_prime_iff_eq hr hprime).mp hdiv]
  · intro h r hr hrm
    exact h r hr (dvd_trans hrm (Nat.div_dvd_of_dvd hd))

theorem marked_eq (z y : ℝ) (m : ℕ) :
    marked z y m = ((marks z y m).card : ℝ) * sift z m := by
  unfold marked
  calc
    _ = ∑ _q ∈ marks z y m, sift z m := by
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [sift, rough_quotient hq]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Extra (3), without any asymptotic or distribution assumptions. -/
theorem extra_three {z y : ℝ} {m : ℕ} (hz : z ≤ y) (hy : y ≤ m) :
    primeInd m ≤ sift z m - marked z y m / 2 + excess z y m := by
  rw [marked_eq, excess]
  by_cases hp : m.Prime
  · have hm : marks z y m = ∅ := by
      simp [marks, hp.primeFactors, hy]
    have hr : Rough z m := by
      intro r hr hd
      rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
      exact hz.trans hy
    norm_num [primeInd, hp, sift, hr, hm]
  · rw [primeInd, ite_eq_right hp]
    by_cases hr : Rough z m
    · simp only [sift, ite_eq_left hr, mul_one, one_mul]
      linarith only [le_max_left (((marks z y m).card : ℝ) / 2 - 1) 0]
    · simp [sift, hr]

def siftedCount (x z : ℝ) : ℝ := ∑ p ∈ base x, sift z (p + 2)
def markedCount (x z y : ℝ) : ℝ := ∑ p ∈ base x, marked z y (p + 2)
def exceptionalCost (x z y : ℝ) : ℝ := ∑ p ∈ base x, excess z y (p + 2)

theorem signed_sum {x z y : ℝ} (hz : z ≤ y) (hy : y ≤ x / 2) :
    localCount x ≤ siftedCount x z - markedCount x z y / 2 + exceptionalCost x z y := by
  rw [count_eq]
  unfold siftedCount markedCount exceptionalCost
  rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← div_eq_mul_inv]
  have hlo := (mem_base.mp hp).2.1
  apply extra_three hz
  push_cast
  linarith

/-- Cutoffs are real powers, with no rounding of prime endpoints. -/
theorem signed_powers {x α b : ℝ} (hx : 4 ≤ x) (hα : α ≤ b) (hb : b ≤ 1 / 2) :
    localCount x ≤ siftedCount x (x ^ α) - markedCount x (x ^ α) (x ^ b) / 2 +
      exceptionalCost x (x ^ α) (x ^ b) := by
  have hx' : 1 ≤ x := by linarith
  refine signed_sum (Real.rpow_le_rpow_of_exponent_le hx' hα)
    ((Real.rpow_le_rpow_of_exponent_le hx' hb).trans ?_)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

/-- Raw marked lower coefficient v, before the weight 1/2.
No hypothesis here mentions twin counts or a signed combination. -/
structure Separate (S α b u v w : ℝ) : Prop where
  sifted : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    siftedCount x (x ^ α) ≤ (u + ε) * (mainTerm S x / 2)
  marksLower : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    (v - ε) * (mainTerm S x / 2) ≤ markedCount x (x ^ α) (x ^ b)
  exceptional : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    exceptionalCost x (x ^ α) (x ^ b) ≤ (w + ε) * (mainTerm S x / 2)

theorem local_upper {S α b u v w : ℝ} (hα : α ≤ b) (hb : b ≤ 1 / 2)
    (h : Separate S α b u v w) : LocalUpper S (u - v / 2 + w) := by
  intro d hd
  let δ := (d - (u - v / 2 + w)) / 3
  have hδ : 0 < δ := by unfold δ; linarith only [hd]
  filter_upwards [eventually_ge_atTop (4 : ℝ), h.sifted δ hδ,
    h.marksLower (2 * δ) (by linarith only [hδ]), h.exceptional δ hδ] with x hx hu hv hw
  refine (signed_powers hx hα hb).trans ?_
  refine (add_le_add (sub_le_sub hu
    (div_le_div_of_nonneg_right hv (by norm_num : (0 : ℝ) ≤ 2))) hw).trans_eq ?_
  unfold δ
  ring

/-- In LocalWindowTransfer, J3 already includes its primed share with weight 1/2.
j is the unprimed contribution. J1 and both fifth savings are primed. -/
def upperPart (a : Terms) (j : ℝ) : ℝ :=
  a.U - (a.G2 + a.G3 + a.G4) - j

def lowerPart (a : Terms) (j : ℝ) : ℝ :=
  a.P + (a.G2' + a.G3' + a.G4') +
    2 * (a.DP + a.J1 + (a.J3 - j) + a.J5ord + a.J5rec)

theorem split_coefficient (a : Terms) (j : ℝ) :
    upperPart a j - lowerPart a j / 2 + a.C * a.e = coefficient a := by
  unfold upperPart lowerPart coefficient ordinary
  ring

def Inputs (S b : ℝ) (a : Terms) (j : ℝ) : Prop :=
  Separate S 0.16 b (upperPart a j) (lowerPart a j) (a.C * a.e)

theorem window_estimate {S b j : ℝ} {a : Terms} (hα : 0.16 ≤ b) (hb : b ≤ 1 / 2)
    (h : Inputs S b a j) : WindowEstimate S a := by
  have hlocal := local_upper hα hb h
  rw [split_coefficient] at hlocal
  intro ε hε
  exact hlocal _ (lt_add_of_pos_right _ hε)

/-- Specialization to the conservative branch and the smaller-prime endpoint. -/
theorem standard_lt {j : ℝ} {a : Terms}
    (h : Inputs SingularSeriesEndpoints.singularSeries 0.259555 a j) (he : Evaluations a) :
    limsup (fun x => SingularSeriesEndpoints.standardCount x / mainTerm SingularSeriesEndpoints.singularSeries x)
      atTop < 3.168862 :=
  SingularSeriesEndpoints.master_lt (window_estimate (by norm_num) (by norm_num) h) he

/-- Distinct marks can be multiplied without assuming that m is squarefree. -/
theorem mark_product_dvd (z y : ℝ) (m : ℕ) :
    (∏ q ∈ marks z y m, q) ∣ m := by
  have hs : marks z y m ⊆ m.primeFactors := Finset.filter_subset _ _
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun q => q) hs)
    (Nat.prod_primeFactors_dvd m)

/-- The cutoff 0.16 forbids seven distinct marks below x. -/
theorem at_most_six {x : ℝ} (y : ℝ) {m : ℕ} (hx : 1 < x)
    (hm : 0 < m) (hmx : (m : ℝ) < x) :
    (marks (x ^ (0.16 : ℝ)) y m).card ≤ 6 := by
  let s := marks (x ^ (0.16 : ℝ)) y m
  have hx0 : 0 ≤ x := by linarith
  have hp : (∏ q ∈ s, (q : ℝ)) ≤ m := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hm (mark_product_dvd _ _ _))
  have hl : (x ^ (0.16 : ℝ)) ^ s.card ≤ (m : ℝ) := by
    refine le_trans ?_ hp
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg hx0 _)
      (fun q hq => (mem_marks.mp hq).2.1)
  change s.card ≤ 6
  by_contra hn
  have hk : (7 : ℝ) ≤ s.card := by exact_mod_cast (show 7 ≤ s.card by omega)
  have he : 1 ≤ (0.16 : ℝ) * s.card := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le hx.le he
  rw [Real.rpow_one, Real.rpow_mul_natCast hx0] at hpow
  exact (not_le_of_gt hmx) (hpow.trans hl)

/-- Disjoint strata indexed by the number of distinct marks, not by Ω(m). -/
def stratum (x z y : ℝ) (k : ℕ) : ℝ :=
  ((base x).filter fun p => Rough z (p + 2) ∧ (marks z y (p + 2)).card = k).card

private def bin (z y : ℝ) (m k : ℕ) : ℝ :=
  if Rough z m ∧ (marks z y m).card = k then 1 else 0

private theorem sum_bin (x z y : ℝ) (k : ℕ) :
    (∑ p ∈ base x, bin z y (p + 2) k) = stratum x z y k := by
  unfold bin stratum
  rw [Finset.sum_boole]

private theorem excess_bins {z y : ℝ} {m : ℕ} (hk : (marks z y m).card ≤ 6) :
    excess z y m = bin z y m 3 * (1 / 2) + bin z y m 4 +
      bin z y m 5 * (3 / 2) + bin z y m 6 * 2 := by
  by_cases hr : Rough z m
  · let k := (marks z y m).card
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      change k ≤ 6 at hk
      omega
    rcases hc with h | h | h | h | h | h | h <;>
      unfold k at h <;> norm_num [excess, bin, sift, hr, h]
  · simp [excess, bin, sift, hr]

/-- Exact weights, including contributions from repeated prime factors.
No error term and no assumption on the upper cutoff. -/
theorem exceptional_strata {x : ℝ} (y : ℝ) (hx : 1 < x) :
    let z := x ^ (0.16 : ℝ)
    exceptionalCost x z y = stratum x z y 3 / 2 + stratum x z y 4 +
      stratum x z y 5 * (3 / 2) + stratum x z y 6 * 2 := by
  intro z
  have h (p : ℕ) (hp : p ∈ base x) := excess_bins (at_most_six y hx
    (show 0 < p + 2 by omega) (by simpa using (mem_base.mp hp).2.2))
  unfold exceptionalCost
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_bin]
  unfold z
  ring

/-- The extension is sifted at the original lower cutoff z, even on [t,y). -/
def extensionCount (x z t y : ℝ) : ℝ :=
  ∑ p ∈ base x, ∑ q ∈ marks t y (p + 2), sift z ((p + 2) / q)

theorem split_marks {z t y : ℝ} (hzt : z ≤ t) (hty : t ≤ y) (m : ℕ) :
    marks z y m = marks z t m ∪ marks t y m ∧ Disjoint (marks z t m) (marks t y m) := by
  constructor
  · ext q
    simp only [Finset.mem_union, mem_marks]
    constructor
    · rintro ⟨hp, hl, hh⟩
      rcases lt_or_ge (q : ℝ) t with h | h
      · exact Or.inl ⟨hp, hl, h⟩
      · exact Or.inr ⟨hp, h, hh⟩
    · rintro (⟨hp, hl, hh⟩ | ⟨hp, hl, hh⟩)
      · exact ⟨hp, hl, hh.trans_le hty⟩
      · exact ⟨hp, hzt.trans hl, hh⟩
  · refine Finset.disjoint_left.mpr fun q hq hq' => ?_
    exact (not_lt.mpr (mem_marks.mp hq').2.1) (mem_marks.mp hq).2.2

theorem marked_split (x : ℝ) {z t y : ℝ} (hzt : z ≤ t) (hty : t ≤ y) :
    markedCount x z y = markedCount x z t + extensionCount x z t y := by
  unfold markedCount marked extensionCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨he, hd⟩ := split_marks hzt hty (p + 2)
  rw [he, Finset.sum_union hd]

/-- A direct upper estimate from four independent estimates. v and r
are raw, unhalved lower coefficients for the old and new marks. The
exceptional term must be estimated on the whole enlarged interval. -/
structure ByStrip (S α c b u v r w : ℝ) : Prop where
  sifted : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    siftedCount x (x ^ α) ≤ (u + ε) * (mainTerm S x / 2)
  old : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    (v - ε) * (mainTerm S x / 2) ≤ markedCount x (x ^ α) (x ^ c)
  newMarks : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    (r - ε) * (mainTerm S x / 2) ≤ extensionCount x (x ^ α) (x ^ c) (x ^ b)
  exceptional : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
    exceptionalCost x (x ^ α) (x ^ b) ≤ (w + ε) * (mainTerm S x / 2)

theorem combine_strips {S α c b u v r w : ℝ} (hα : α ≤ c) (hc : c ≤ b)
    (h : ByStrip S α c b u v r w) : Separate S α b u (v + r) w := by
  refine ⟨h.sifted, ?_, h.exceptional⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.old _ (half_pos hε),
    h.newMarks _ (half_pos hε)] with x hx ho hn
  rw [marked_split x (Real.rpow_le_rpow_of_exponent_le hx hα)
    (Real.rpow_le_rpow_of_exponent_le hx hc)]
  refine le_trans (le_of_eq ?_) (add_le_add ho hn)
  ring

/-- An optional finer interface at the LocalWindowTransfer cutoff. d is the full
weighted saving on the added strip, e.g. DP plus any J1 tail there. -/
theorem window_by_strip {S j d : ℝ} {a : Terms}
    (h : ByStrip S 0.16 0.258 0.259555 (upperPart a j)
      (lowerPart a j - 2 * d) (2 * d) (a.C * a.e)) : WindowEstimate S a := by
  have hh := combine_strips (by norm_num) (by norm_num) h
  rw [sub_add_cancel] at hh
  exact window_estimate (by norm_num) (by norm_num : (0.259555 : ℝ) ≤ 1 / 2)
    (show Inputs S 0.259555 a j from hh)

/-- Exact cancellation above the first two marks. This is a finite
identity, independent of the window size and of the sieve estimates. -/
private theorem score_bins (z y : ℝ) (m : ℕ) :
    sift z m - marked z y m / 2 + excess z y m =
      bin z y m 0 + bin z y m 1 / 2 := by
  rw [marked_eq]
  by_cases hr : Rough z m
  · have hc : (marks z y m).card = 0 ∨ (marks z y m).card = 1 ∨
        2 ≤ (marks z y m).card := by omega
    rcases hc with h | h | h
    · norm_num [sift, excess, bin, hr, h]
    · norm_num [sift, excess, bin, hr, h]
    · have h0 : (marks z y m).card ≠ 0 := by omega
      have h1 : (marks z y m).card ≠ 1 := by omega
      have h2 : (2 : ℝ) ≤ (marks z y m).card := by exact_mod_cast h
      have hmax : 0 ≤ ((marks z y m).card : ℝ) / 2 - 1 := by linarith
      simp only [sift, excess, bin, hr, h0, h1, ite_eq_left, and_false, ite_false,
        max_eq_left hmax, mul_one, one_mul]
      ring
  · simp [sift, excess, bin, hr]

theorem signed_identity (x z y : ℝ) :
    siftedCount x z - markedCount x z y / 2 + exceptionalCost x z y =
      stratum x z y 0 + stratum x z y 1 / 2 := by
  have h := Finset.sum_congr (s₁ := base x) rfl fun p _ => score_bins z y (p + 2)
  simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_bin] at h
  simpa only [siftedCount, markedCount, exceptionalCost, div_eq_mul_inv] using h

theorem local_strata {x z y : ℝ} (hz : z ≤ y) (hy : y ≤ x / 2) :
    localCount x ≤ stratum x z y 0 + stratum x z y 1 / 2 :=
  (signed_sum hz hy).trans_eq (signed_identity x z y)

#print axioms signed_identity
#print axioms local_strata

#print axioms marked_split
#print axioms combine_strips
#print axioms window_by_strip

#print axioms mark_product_dvd
#print axioms at_most_six
#print axioms exceptional_strata

#print axioms count_eq
#print axioms rough_quotient
#print axioms extra_three
#print axioms signed_sum
#print axioms signed_powers
#print axioms local_upper
#print axioms split_coefficient
#print axioms window_estimate
#print axioms standard_lt

end TwinPrimes.TwinUpperBound.SignedWindowIdentity
