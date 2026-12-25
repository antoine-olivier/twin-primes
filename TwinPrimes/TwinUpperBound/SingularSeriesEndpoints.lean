import TwinPrimes.TwinUpperBound.LocalWindowTransfer
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
@domain: TwinUpperBound
@role: theorem
@status: unconditional
@requires: TwinPrimes.TwinUpperBound.LocalWindowTransfer, Mathlib.Analysis.PSeries, Mathlib.Analysis.SpecialFunctions.Log.Summable
@provides: oddPrimes, factor, twinConstant, localDensity, singularSeries, standardPairs, standardCount, singularSeries_eq, singularSeries_pos, endpoint_bounds, transfer, limsup_eq, standard_eventually, standard_limsup, master_limsup, master_eventually, master_lt
@combines-with: DyadicWindowing, LocalWindowTransfer, EnhancedBetaBound, SignedWindowIdentity

The two endpoint conventions and the Euler product of Extra §1.
Only the final transfer statements assume a sieve inequality. -/

open Filter Topology
noncomputable section
namespace TwinPrimes.TwinUpperBound.SingularSeriesEndpoints
open DyadicWindowing

def oddPrimes : Set Nat.Primes := {p | 2 < p.val}

def factor (p : Nat.Primes) : ℝ := 1 - 1 / ((p.val : ℝ) - 1) ^ 2

def twinConstant : ℝ := ∏' p : oddPrimes, factor p.val

/-- At the prime 2 the residues 0 and -2 coincide. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

def localDensity (p : Nat.Primes) : ℝ :=
  (1 - (if p = two then 1 else 2 : ℝ) / p.val) / (1 - 1 / (p.val : ℝ)) ^ 2

def singularSeries : ℝ := ∏' p : Nat.Primes, localDensity p

theorem factor_pos (p : oddPrimes) : 0 < factor p.val := by
  have hp : 2 < (p.val.val : ℝ) := by
    exact_mod_cast (show 2 < p.val.val from p.property)
  have h : 1 < ((p.val.val : ℝ) - 1) ^ 2 := by
    nlinarith [sq_nonneg ((p.val.val : ℝ) - 2)]
  apply sub_pos.mpr
  exact (div_lt_one (by linarith : 0 < ((p.val.val : ℝ) - 1) ^ 2)).mpr h

theorem summable_log_factor :
    Summable (fun p : oddPrimes => Real.log (factor p.val)) := by
  let j : oddPrimes → ℕ := fun p => p.val.val - 1
  have hinj : Function.Injective j := by
    intro p q h
    have hp : 2 < p.val.val := p.property
    have hq : 2 < q.val.val := q.property
    apply Subtype.ext
    apply Nat.Primes.coe_nat_injective
    unfold j at h
    omega
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hinj
  refine (Real.summable_log_one_add_of_summable hs.neg).congr ?_
  intro p
  have hp : 2 < p.val.val := p.property
  change Real.log (1 + -(1 / (((p.val.val - 1 : ℕ) : ℝ) ^ 2))) = _
  rw [Nat.cast_sub (by omega : 1 ≤ p.val.val), Nat.cast_one, ← sub_eq_add_neg]
  rfl

theorem hasProd_factor : HasProd (fun p : oddPrimes => factor p.val) twinConstant :=
  (Real.multipliable_of_summable_log factor_pos summable_log_factor).hasProd

theorem twinConstant_pos : 0 < twinConstant := by
  unfold twinConstant
  rw [← Real.rexp_tsum_eq_tprod factor_pos summable_log_factor]
  exact Real.exp_pos _

theorem localDensity_odd (p : Nat.Primes) (h : p ≠ two) :
    localDensity p = factor p := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have h0 : (p.val : ℝ) ≠ 0 := by linarith
  have h1 : (p.val : ℝ) - 1 ≠ 0 := by linarith
  unfold localDensity factor
  rw [ite_eq_right h, show 1 - 1 / (p.val : ℝ) = ((p.val : ℝ) - 1) / p.val by field_simp]
  field_simp
  ring

theorem hasProd_localDensity : HasProd localDensity (2 * twinConstant) := by
  have ho : HasProd (oddPrimes.mulIndicator factor) twinConstant :=
    hasProd_subtype_iff_mulIndicator.mp hasProd_factor
  refine ((hasProd_ite_eq two (2 : ℝ)).mul ho).congr_fun ?_
  intro p
  by_cases h : p = two
  · subst p
    have ht : two ∉ oddPrimes := by
      change ¬ (2 : ℕ) < 2
      decide
    rw [Set.mulIndicator_of_notMem ht, ite_eq_left (rfl : two = two), localDensity,
      ite_eq_left (rfl : two = two)]
    norm_num [two]
  · have hm : p ∈ oddPrimes := by
      have ne : p.val ≠ 2 := fun he => h (Nat.Primes.coe_nat_injective he)
      exact lt_of_le_of_ne p.property.two_le ne.symm
    rw [localDensity_odd p h, Set.mulIndicator_of_mem hm, ite_eq_right h, one_mul]

theorem singularSeries_eq : singularSeries = 2 * twinConstant :=
  hasProd_localDensity.tprod_eq

theorem singularSeries_pos : 0 < singularSeries := by
  rw [singularSeries_eq]
  exact mul_pos (by norm_num) twinConstant_pos

/-- The smaller prime is at most x. The larger one may exceed x. -/
def standardPairs (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ (p + 2).Prime

def standardCount (x : ℝ) : ℝ := (standardPairs x).card

theorem endpoint_bounds (x : ℝ) :
    count x ≤ standardCount x ∧ standardCount x ≤ count x + 2 := by
  let shift := fun n : ℕ => n + 2
  have hshift : Function.Injective shift := fun _ _ he => Nat.add_right_cancel he
  let s := (standardPairs x).image shift
  have hs : s.card = (standardPairs x).card := Finset.card_image_of_injective _ hshift
  have lo : twins x ⊆ s := by
    intro n hn
    obtain ⟨hr, hp, hq⟩ := Finset.mem_filter.mp hn
    have h₂ := hp.two_le
    have he : n - 2 + 2 = n := by omega
    refine Finset.mem_image.mpr ⟨n - 2, Finset.mem_filter.mpr ⟨?_, hq, he.symm ▸ hp⟩, he⟩
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_range.mp hr))
  let edge := Finset.Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + 2)
  have hi : s ⊆ twins x ∪ edge := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hr, ha, hb⟩ := Finset.mem_filter.mp hp
    have hr' := Finset.mem_range.mp hr
    apply Finset.mem_union.mpr
    by_cases h : p + 2 < ⌊x⌋₊ + 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hb, by simpa [shift]⟩)
    · exact Or.inr (Finset.mem_Icc.mpr ⟨le_of_not_gt h, by unfold shift; omega⟩)
  have he : edge.card = 2 := by unfold edge; rw [Nat.card_Icc]; omega
  have lower := (Finset.card_le_card lo).trans_eq hs
  have upper := (Finset.card_le_card hi).trans (Finset.card_union_le _ _)
  rw [hs, he] at upper
  unfold count standardCount
  constructor
  · exact_mod_cast lower
  · exact_mod_cast upper

/-- Transfer an eventual bound with any strictly positive amount of slack. -/
theorem transfer {S d e : ℝ} (hS : 0 < S) (hde : d < e)
    (h : ∀ᶠ x in atTop, count x / mainTerm S x < d) :
    ∀ᶠ x in atTop, standardCount x / mainTerm S x < e := by
  have he := (constant_error S 2).eventually (gt_mem_nhds (sub_pos.mpr hde))
  filter_upwards [h, he, eventually_gt_atTop 1] with x hx herr h₁
  have hm := main_pos hS h₁
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (endpoint_bounds x).2 hm.le)
  rw [add_div]
  change 2 / mainTerm S x < e - d at herr
  linarith

/-- The two limsups agree whenever the original ratio is eventually bounded above. -/
theorem limsup_eq {S : ℝ} (hS : 0 < S)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun x => count x / mainTerm S x)) :
    limsup (fun x => standardCount x / mainTerm S x) atTop =
      limsup (fun x => count x / mainTerm S x) atTop := by
  have ub (e : ℝ) (he : limsup (fun x => count x / mainTerm S x) atTop < e) :
      ∀ᶠ x in atTop, standardCount x / mainTerm S x ≤ e := by
    obtain ⟨d, hd, hde⟩ := exists_between he
    exact (transfer hS hde (eventually_lt_of_limsup_lt hd hb)).mono fun _ ht => ht.le
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro e he
    refine limsup_le_of_le ?_ (ub e he)
    refine isCoboundedUnder_le_of_eventually_le (atTop : Filter ℝ) (x := (0 : ℝ)) ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (by unfold standardCount; positivity) (main_pos hS hx).le
  · refine limsup_le_limsup ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_le_div_of_nonneg_right (endpoint_bounds x).1 (main_pos hS hx).le
    · refine isCoboundedUnder_le_of_eventually_le (atTop : Filter ℝ) (x := (0 : ℝ)) ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_nonneg (by unfold count; positivity) (main_pos hS hx).le
    · obtain ⟨e, he⟩ := exists_gt (limsup (fun x => count x / mainTerm S x) atTop)
      exact ⟨e, eventually_map.mpr (ub e he)⟩

theorem standard_eventually {S c e : ℝ} (hS : 0 < S) (hc : 0 ≤ c)
    (hw : LocalUpper S c) (he : c < e) :
    ∀ᶠ x in atTop, standardCount x / mainTerm S x < e := by
  obtain ⟨d, hd, hde⟩ := exists_between he
  exact transfer hS hde (global_eventually hS hc hw d hd)

theorem standard_limsup {S c : ℝ} (hS : 0 < S) (hc : 0 ≤ c) (hw : LocalUpper S c) :
    limsup (fun x => standardCount x / mainTerm S x) atTop ≤ c := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun x => count x / mainTerm S x) := by
    obtain ⟨e, he⟩ := exists_gt c
    exact ⟨e, eventually_map.mpr ((global_eventually hS hc hw e he).mono fun _ ht => ht.le)⟩
  rw [limsup_eq hS hb]
  exact global_limsup hS hc hw

open LocalWindowTransfer

theorem master_limsup {a : Terms} (hw : WindowEstimate singularSeries a)
    (he : Evaluations a) :
    limsup (fun x => standardCount x / mainTerm singularSeries x) atTop ≤ bound :=
  standard_limsup singularSeries_pos (by rw [exact_bound]; norm_num) (local_from_window hw he)

theorem master_eventually {a : Terms} (hw : WindowEstimate singularSeries a)
    (he : Evaluations a) :
    ∀ᶠ x in atTop, standardCount x / mainTerm singularSeries x < 3.168862 :=
  standard_eventually singularSeries_pos (by rw [exact_bound]; norm_num)
    (local_from_window hw he) bound_lt

theorem master_lt {a : Terms} (hw : WindowEstimate singularSeries a)
    (he : Evaluations a) :
    limsup (fun x => standardCount x / mainTerm singularSeries x) atTop < 3.168862 :=
  (master_limsup hw he).trans_lt bound_lt

#print axioms endpoint_bounds
#print axioms hasProd_factor
#print axioms hasProd_localDensity
#print axioms twinConstant_pos
#print axioms limsup_eq
#print axioms standard_eventually
#print axioms standard_limsup
#print axioms master_limsup
#print axioms master_eventually
#print axioms master_lt
#print axioms singularSeries_eq
#print axioms singularSeries_pos
end TwinPrimes.TwinUpperBound.SingularSeriesEndpoints
