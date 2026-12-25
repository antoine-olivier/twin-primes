import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import TwinPrimes.BoundedGapSieve.K11RectangularObstruction

/-!
# Penalized Rectangular Contraction, Forced Deletion, Dyadic Prefix Maximal Bound, and Unit Projection

Formalizes the core algebraic and combinatorial theorems of `04-dense/RESULT.md` (§2 formula (B)
and §5 formula (C)):

1. **Penalized rectangular minimization (C)**:
   - `rectSum`, `penalized`, `rowMargin`, `colMargin`,
   - `exists_min_subrect`: existence of a subrectangle `(I, J) ⊆ (I₀, J₀)` minimizing `penalized`,
   - `penalized_min_ineq`: for all `I' ⊆ I, J' ⊆ J`,
     `rectSum μ γ K I' J' ≥ rectSum μ γ K I J + p * (∑ u ∈ I \ I', μ u) + q * (∑ v ∈ J \ J', γ v)`,
   - `row_margin_le_neg_p`, `col_margin_le_neg_q`, `rectSum_ge_min`.
2. **Forced deletion with floor `-M` (`M > 0`) and dyadic prefix maximal bound**:
   - Iterative deletion of rows/columns with margin `< -M` and re-minimization terminates
     by strict decrease of `I.card + J.card` (`forcedDeletion`),
   - Output `(I*, J*)` satisfies the `-p, -q` ceilings, the `-M` floors, nested history chains,
     the loss inequality bounded by deleted margins and by `M⁻¹ * ∑ μ u * (rowMargin u)^2`
     (plus column transpose),
   - `dyadic_prefix_max_bound`: `L^2(μ)` bound on the prefix maximal operator via dyadic
     interval decomposition with factor `1 + Nat.clog 2 n`, plus `forcedDeletion_dyadic_row_bound`
     connecting `forcedDeletion` to the dyadic prefix maximal bound.
3. **Algebraic unit-projection identity (B)**:
   - `prod_sub_eq_sum_powerset`: over any `CommRing R`,
     `∏ i ∈ s, (a i - b i) = ∑ d ∈ s.powerset, (-1)^(s \ d).card * (∏ i ∈ d, a i) * (∏ i ∈ s \ d, b i)`,
   - `prod_sub_eq_sum_divisors_moebius`: specialization to `m.primeFactors` / `m.divisors` for
     squarefree `m` with `moebius (m / d)`,
   - `moebius_unit_projection` and `moebius_sub_mean_eq_zero`: specialization to `B_{p, a}(t)`
     and cancellation of subtracted means for `1 < m`.

Scope: pure finite combinatorics, algebra, and discrete `L^2` bounds; analytic sieve
estimates for `‖T‖` and error terms are external.

@domain BoundedGapSieve
@role rectangular-contraction-and-unit-projection
@status proved
@requires K11RectangularObstruction
@provides rectSum, penalized, rowMargin, colMargin, exists_min_subrect, penalized_min_ineq, row_margin_le_neg_p, col_margin_le_neg_q, rectSum_ge_min, forcedDeletion, forcedDeletion_invariants, forcedDeletion_bounds, dyadic_prefix_max_bound, forcedDeletion_dyadic_row_bound, prod_sub_eq_sum_powerset, prod_sub_eq_sum_divisors_moebius, moebius_unit_projection, moebius_sub_mean_eq_zero
@combines-with K11ProjectionCauchy, K11MobiusVanishing, K11ClippingMargin, K11DoubleInversion
-/

namespace TwinPrimes.BoundedGapSieve.K11RectangularContraction

open scoped BigOperators
open ArithmeticFunction

/-! ## 1. Penalized rectangular minimization (C) -/

section RectMinimization

variable {α β : Type*}

/-- Bilinear weighted rectangular sum `S(I, J) = ∑_{u ∈ I, v ∈ J} μ u * γ v * K u v`
(single source of truth delegated to `K11RectangularObstruction.rectSum`). -/
abbrev rectSum (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (I : Finset α) (J : Finset β) : ℝ :=
  K11RectangularObstruction.rectSum K μ γ I J

/-- Penalized rectangular objective `S(I, J) + p * ∑_{u ∈ I} μ u + q * ∑_{v ∈ J} γ v`. -/
def penalized (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (p q : ℝ) (I : Finset α) (J : Finset β) : ℝ :=
  rectSum μ γ K I J + p * (∑ u ∈ I, μ u) + q * (∑ v ∈ J, γ v)

/-- Row margin `∑_{v ∈ J} γ v * K u v`. -/
def rowMargin (γ : β → ℝ) (K : α → β → ℝ) (J : Finset β) (u : α) : ℝ :=
  ∑ v ∈ J, γ v * K u v

/-- Column margin `∑_{u ∈ I} μ u * K u v`. -/
def colMargin (μ : α → ℝ) (K : α → β → ℝ) (I : Finset α) (v : β) : ℝ :=
  ∑ u ∈ I, μ u * K u v

/-- Predicate expressing that `(I, J)` minimizes `penalized` among subrectangles of `(I₀, J₀)`. -/
def IsMinSubrect (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (p q : ℝ) (I₀ : Finset α) (J₀ : Finset β) (I : Finset α) (J : Finset β) : Prop :=
  I ⊆ I₀ ∧ J ⊆ J₀ ∧
    ∀ I' ⊆ I₀, ∀ J' ⊆ J₀, penalized μ γ K p q I J ≤ penalized μ γ K p q I' J'

/-- Existence of a minimizing subrectangle `(I, J) ⊆ (I₀, J₀)` for `penalized`. -/
theorem exists_min_subrect (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (p q : ℝ) (I₀ : Finset α) (J₀ : Finset β) :
    ∃ I ⊆ I₀, ∃ J ⊆ J₀,
      ∀ I' ⊆ I₀, ∀ J' ⊆ J₀, penalized μ γ K p q I J ≤ penalized μ γ K p q I' J' := by
  classical
  have hne : (I₀.powerset ×ˢ J₀.powerset).Nonempty :=
    ⟨(I₀, J₀), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr le_rfl, Finset.mem_powerset.mpr le_rfl⟩⟩
  obtain ⟨⟨I, J⟩, hmem, hmin⟩ :=
    Finset.exists_min_image (I₀.powerset ×ˢ J₀.powerset)
      (fun IJ => penalized μ γ K p q IJ.1 IJ.2) hne
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hmem
  refine ⟨I, hmem.1, J, hmem.2, fun I' hI' J' hJ' => ?_⟩
  exact hmin (I', J') (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hI', Finset.mem_powerset.mpr hJ'⟩)

variable [DecidableEq α] [DecidableEq β]

/-- Simultaneous withdrawal inequality for a minimizing subrectangle `(I, J)`. -/
theorem penalized_min_ineq {μ : α → ℝ} {γ : β → ℝ} {K : α → β → ℝ}
    {p q : ℝ} {I₀ I I' : Finset α} {J₀ J J' : Finset β}
    (hmin : IsMinSubrect μ γ K p q I₀ J₀ I J)
    (hI' : I' ⊆ I) (hJ' : J' ⊆ J) :
    rectSum μ γ K I' J' ≥
      rectSum μ γ K I J + p * (∑ u ∈ I \ I', μ u) + q * (∑ v ∈ J \ J', γ v) := by
  have hle := hmin.2.2 I' (hI'.trans hmin.1) J' (hJ'.trans hmin.2.1)
  unfold penalized at hle
  have hsumI : ∑ u ∈ I, μ u = ∑ u ∈ I \ I', μ u + ∑ u ∈ I', μ u :=
    (Finset.sum_sdiff hI').symm
  have hsumJ : ∑ v ∈ J, γ v = ∑ v ∈ J \ J', γ v + ∑ v ∈ J', γ v :=
    (Finset.sum_sdiff hJ').symm
  rw [hsumI, hsumJ] at hle
  linarith

/-- Row ceiling `rowMargin γ K J u ≤ -p` for every `u ∈ I` with `μ u > 0`. -/
theorem row_margin_le_neg_p {μ : α → ℝ} {γ : β → ℝ} {K : α → β → ℝ}
    {p q : ℝ} {I₀ I : Finset α} {J₀ J : Finset β}
    (hmin : IsMinSubrect μ γ K p q I₀ J₀ I J)
    {u : α} (hu : u ∈ I) (hμ : 0 < μ u) :
    ∑ v ∈ J, γ v * K u v ≤ -p := by
  have hineq := penalized_min_ineq hmin (Finset.erase_subset u I) le_rfl
  have hsdiffI : I \ I.erase u = {u} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hxI, hxne⟩
      by_contra h
      exact hxne ⟨h, hxI⟩
    · rintro rfl
      exact ⟨hu, fun h => h.1 rfl⟩
  have hrect : rectSum μ γ K I J =
      rectSum μ γ K (I.erase u) J + μ u * (∑ v ∈ J, γ v * K u v) := by
    unfold rectSum K11RectangularObstruction.rectSum
    rw [← Finset.add_sum_erase I (fun x => ∑ v ∈ J, μ x * γ v * K x v) hu]
    have hrow : ∑ v ∈ J, μ u * γ v * K u v = μ u * ∑ v ∈ J, γ v * K u v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hrow]; ring
  rw [hsdiffI, Finset.sum_singleton, Finset.sdiff_self, Finset.sum_empty, hrect] at hineq
  have hmul : μ u * (∑ v ∈ J, γ v * K u v + p) ≤ 0 := by linarith
  have hdiv : ∑ v ∈ J, γ v * K u v + p ≤ 0 := nonpos_of_mul_nonpos_right hmul hμ
  linarith

/-- Column ceiling `colMargin μ K I v ≤ -q` for every `v ∈ J` with `γ v > 0`. -/
theorem col_margin_le_neg_q {μ : α → ℝ} {γ : β → ℝ} {K : α → β → ℝ}
    {p q : ℝ} {I₀ I : Finset α} {J₀ J : Finset β}
    (hmin : IsMinSubrect μ γ K p q I₀ J₀ I J)
    {v : β} (hv : v ∈ J) (hγ : 0 < γ v) :
    ∑ u ∈ I, μ u * K u v ≤ -q := by
  have hineq := penalized_min_ineq hmin le_rfl (Finset.erase_subset v J)
  have hsdiffJ : J \ J.erase v = {v} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hxJ, hxne⟩
      by_contra h
      exact hxne ⟨h, hxJ⟩
    · rintro rfl
      exact ⟨hv, fun h => h.1 rfl⟩
  have hrect : rectSum μ γ K I J =
      rectSum μ γ K I (J.erase v) + γ v * (∑ u ∈ I, μ u * K u v) := by
    unfold rectSum K11RectangularObstruction.rectSum
    rw [Finset.sum_comm]
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.add_sum_erase J (fun y => ∑ u ∈ I, μ u * γ y * K u y) hv]
    have hcol : ∑ u ∈ I, μ u * γ v * K u v = γ v * ∑ u ∈ I, μ u * K u v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hcol]; ring
  rw [hsdiffJ, Finset.sum_singleton, Finset.sdiff_self, Finset.sum_empty, hrect] at hineq
  have hmul : γ v * (∑ u ∈ I, μ u * K u v + q) ≤ 0 := by linarith
  have hdiv : ∑ u ∈ I, μ u * K u v + q ≤ 0 := nonpos_of_mul_nonpos_right hmul hγ
  linarith

/-- Initial rectangle sum lower bound relative to a minimizing subrectangle. -/
theorem rectSum_ge_min {μ : α → ℝ} {γ : β → ℝ} {K : α → β → ℝ}
    {p q : ℝ} {I₀ I : Finset α} {J₀ J : Finset β}
    (hmin : IsMinSubrect μ γ K p q I₀ J₀ I J) :
    rectSum μ γ K I₀ J₀ ≥
      rectSum μ γ K I J - p * (∑ u ∈ I₀ \ I, μ u) - q * (∑ v ∈ J₀ \ J, γ v) := by
  have hle := hmin.2.2 I₀ le_rfl J₀ le_rfl
  unfold penalized at hle
  have hsumI : ∑ u ∈ I₀, μ u = ∑ u ∈ I₀ \ I, μ u + ∑ u ∈ I, μ u :=
    (Finset.sum_sdiff hmin.1).symm
  have hsumJ : ∑ v ∈ J₀, γ v = ∑ v ∈ J₀ \ J, γ v + ∑ v ∈ J, γ v :=
    (Finset.sum_sdiff hmin.2.1).symm
  rw [hsumI, hsumJ] at hle
  linarith

end RectMinimization

/-! ## 2. Forced deletion with floor `-M` -/

section ForcedDeletion

variable {α β : Type*}

/-- Output of the iterative forced-deletion and re-minimization procedure. -/
structure ForcedDelResult (α β : Type*) where
  rows : Finset α
  cols : Finset β
  delRows : List (α × Finset β)
  delCols : List (β × Finset α)

/-- Auxiliary: pick a minimizing subrectangle inside `(I, J)`. -/
noncomputable def chooseMinSubrect (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (p q : ℝ) (I : Finset α) (J : Finset β) : Finset α × Finset β :=
  let h := exists_min_subrect μ γ K p q I J
  (h.choose, h.choose_spec.2.choose)

lemma chooseMinSubrect_spec (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (p q : ℝ) (I : Finset α) (J : Finset β) :
    IsMinSubrect μ γ K p q I J
      (chooseMinSubrect μ γ K p q I J).1 (chooseMinSubrect μ γ K p q I J).2 := by
  unfold chooseMinSubrect
  set h := exists_min_subrect μ γ K p q I J
  exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2⟩

variable [DecidableEq α] [DecidableEq β]

/-- Iterative forced deletion with threshold `-M` and re-minimization.
Terminates by strict decrease of `I.card + J.card`. -/
noncomputable def forcedDeletion (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (p q M : ℝ) (I : Finset α) (J : Finset β) : ForcedDelResult α β :=
  let IJ := chooseMinSubrect μ γ K p q I J
  let I' := IJ.1
  let J' := IJ.2
  if hR : ∃ u ∈ I', rowMargin γ K J' u < -M then
    let u := hR.choose
    let res := forcedDeletion μ γ K p q M (I'.erase u) J'
    ⟨res.rows, res.cols, (u, J') :: res.delRows, res.delCols⟩
  else if hC : ∃ v ∈ J', colMargin μ K I' v < -M then
    let v := hC.choose
    let res := forcedDeletion μ γ K p q M I' (J'.erase v)
    ⟨res.rows, res.cols, res.delRows, (v, I') :: res.delCols⟩
  else
    ⟨I', J', [], []⟩
termination_by I.card + J.card
decreasing_by
  · have hmin := chooseMinSubrect_spec μ γ K p q I J
    have hu : hR.choose ∈ (chooseMinSubrect μ γ K p q I J).1 := hR.choose_spec.1
    have h1 : ((chooseMinSubrect μ γ K p q I J).1.erase hR.choose).card <
        (chooseMinSubrect μ γ K p q I J).1.card := Finset.card_erase_lt_of_mem hu
    have h2 : (chooseMinSubrect μ γ K p q I J).1.card ≤ I.card := Finset.card_le_card hmin.1
    have h3 : (chooseMinSubrect μ γ K p q I J).2.card ≤ J.card := Finset.card_le_card hmin.2.1
    omega
  · have hmin := chooseMinSubrect_spec μ γ K p q I J
    have hv : hC.choose ∈ (chooseMinSubrect μ γ K p q I J).2 := hC.choose_spec.1
    have h1 : ((chooseMinSubrect μ γ K p q I J).2.erase hC.choose).card <
        (chooseMinSubrect μ γ K p q I J).2.card := Finset.card_erase_lt_of_mem hv
    have h2 : (chooseMinSubrect μ γ K p q I J).1.card ≤ I.card := Finset.card_le_card hmin.1
    have h3 : (chooseMinSubrect μ γ K p q I J).2.card ≤ J.card := Finset.card_le_card hmin.2.1
    omega

/-- Invariants of `forcedDeletion`: subset inclusion, final minimality, `-M` floors,
distinctness and nesting of deleted rows/columns, and exact penalized telescoping bound. -/
theorem forcedDeletion_invariants (μ : α → ℝ) (γ : β → ℝ) (K : α → β → ℝ)
    (p q M : ℝ) (I₀ : Finset α) (J₀ : Finset β) :
    let res := forcedDeletion μ γ K p q M I₀ J₀
    res.rows ⊆ I₀ ∧
    res.cols ⊆ J₀ ∧
    IsMinSubrect μ γ K p q res.rows res.cols res.rows res.cols ∧
    (∀ u ∈ res.rows, -M ≤ rowMargin γ K res.cols u) ∧
    (∀ v ∈ res.cols, -M ≤ colMargin μ K res.rows v) ∧
    ((res.delRows.map Prod.fst).Nodup ∧
      (∀ x ∈ res.delRows, x.1 ∈ I₀ \ res.rows ∧ res.cols ⊆ x.2 ∧ x.2 ⊆ J₀ ∧
        rowMargin γ K x.2 x.1 < -M) ∧
      res.delRows.IsChain (fun a b => b.2 ⊆ a.2)) ∧
    ((res.delCols.map Prod.fst).Nodup ∧
      (∀ y ∈ res.delCols, y.1 ∈ J₀ \ res.cols ∧ res.rows ⊆ y.2 ∧ y.2 ⊆ I₀ ∧
        colMargin μ K y.2 y.1 < -M) ∧
      res.delCols.IsChain (fun a b => b.2 ⊆ a.2)) ∧
    penalized μ γ K p q res.rows res.cols ≤
      penalized μ γ K p q I₀ J₀ +
        (res.delRows.map (fun x => μ x.1 * (-rowMargin γ K x.2 x.1 - p))).sum +
        (res.delCols.map (fun y => γ y.1 * (-colMargin μ K y.2 y.1 - q))).sum := by
  classical
  induction hcard : I₀.card + J₀.card using Nat.strong_induction_on generalizing I₀ J₀ with
  | h k ih =>
    subst hcard
    rw [forcedDeletion]
    set IJ := chooseMinSubrect μ γ K p q I₀ J₀
    set I' := IJ.1
    set J' := IJ.2
    have hmin := chooseMinSubrect_spec μ γ K p q I₀ J₀
    have hpen_min : penalized μ γ K p q I' J' ≤ penalized μ γ K p q I₀ J₀ :=
      hmin.2.2 I₀ le_rfl J₀ le_rfl
    split_ifs with hR hC
    · set u := hR.choose
      have hu_mem : u ∈ I' := hR.choose_spec.1
      have hu_lt : rowMargin γ K J' u < -M := hR.choose_spec.2
      have hdec : (I'.erase u).card + J'.card < I₀.card + J₀.card := by
        have h1 : (I'.erase u).card < I'.card := Finset.card_erase_lt_of_mem hu_mem
        have h2 : I'.card ≤ I₀.card := Finset.card_le_card hmin.1
        have h3 : J'.card ≤ J₀.card := Finset.card_le_card hmin.2.1
        omega
      have hrec := ih _ hdec (I'.erase u) J' rfl
      set res := forcedDeletion μ γ K p q M (I'.erase u) J'
      rcases hrec with ⟨hrows, hcols, hmin_res, hfloorR, hfloorC,
        ⟨hndR, hmemR, hchR⟩, ⟨hndC, hmemC, hchC⟩, hpen_rec⟩
      have hrows_sub : res.rows ⊆ I₀ := hrows.trans ((Finset.erase_subset u I').trans hmin.1)
      have hcols_sub : res.cols ⊆ J₀ := hcols.trans hmin.2.1
      have hu_not_rows : u ∉ res.rows := fun hu_r =>
        (Finset.mem_erase.mp (hrows hu_r)).1 rfl
      have hu_not_del : u ∉ res.delRows.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨x, hx, hxu⟩ := hmem
        have hx1 := (hmemR x hx).1
        rw [Finset.mem_sdiff, Finset.mem_erase] at hx1
        exact hx1.1.1 hxu
      have hstep_pen : penalized μ γ K p q (I'.erase u) J' =
          penalized μ γ K p q I' J' + μ u * (-rowMargin γ K J' u - p) := by
        unfold penalized rectSum K11RectangularObstruction.rectSum rowMargin
        have hsumI : ∑ x ∈ I', μ x = ∑ x ∈ I'.erase u, μ x + μ u :=
          (Finset.add_sum_erase I' μ hu_mem).symm.trans (add_comm _ _)
        have hsumRect : (∑ x ∈ I', ∑ v ∈ J', μ x * γ v * K x v) =
            (∑ x ∈ I'.erase u, ∑ v ∈ J', μ x * γ v * K x v) +
              μ u * (∑ v ∈ J', γ v * K u v) := by
          rw [← Finset.add_sum_erase I' (fun x => ∑ v ∈ J', μ x * γ v * K x v) hu_mem]
          have hrow : ∑ v ∈ J', μ u * γ v * K u v = μ u * ∑ v ∈ J', γ v * K u v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hrow]; ring
        rw [hsumI, hsumRect]
        ring
      refine ⟨hrows_sub, hcols_sub, hmin_res, hfloorR, hfloorC, ?_, ?_, ?_⟩
      · refine ⟨List.nodup_cons.mpr ⟨hu_not_del, hndR⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_tail
          · exact ⟨Finset.mem_sdiff.mpr ⟨hmin.1 hu_mem, hu_not_rows⟩, hcols, hmin.2.1, hu_lt⟩
          · obtain ⟨hx1, hx2, hx3, hx4⟩ := hmemR x hx_tail
            rw [Finset.mem_sdiff] at hx1
            exact ⟨Finset.mem_sdiff.mpr ⟨hmin.1 (Finset.erase_subset u I' hx1.1), hx1.2⟩,
              hx2, hx3.trans hmin.2.1, hx4⟩
        · rw [List.isChain_cons]
          exact ⟨fun b hb => (hmemR b (List.mem_of_mem_head? hb)).2.2.1, hchR⟩
      · refine ⟨hndC, ?_, hchC⟩
        intro y hy
        obtain ⟨hy1, hy2, hy3, hy4⟩ := hmemC y hy
        rw [Finset.mem_sdiff] at hy1
        exact ⟨Finset.mem_sdiff.mpr ⟨hmin.2.1 hy1.1, hy1.2⟩,
          hy2, hy3.trans ((Finset.erase_subset u I').trans hmin.1), hy4⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
    · set v := hC.choose
      have hv_mem : v ∈ J' := hC.choose_spec.1
      have hv_lt : colMargin μ K I' v < -M := hC.choose_spec.2
      have hdec : I'.card + (J'.erase v).card < I₀.card + J₀.card := by
        have h1 : (J'.erase v).card < J'.card := Finset.card_erase_lt_of_mem hv_mem
        have h2 : I'.card ≤ I₀.card := Finset.card_le_card hmin.1
        have h3 : J'.card ≤ J₀.card := Finset.card_le_card hmin.2.1
        omega
      have hrec := ih _ hdec I' (J'.erase v) rfl
      set res := forcedDeletion μ γ K p q M I' (J'.erase v)
      rcases hrec with ⟨hrows, hcols, hmin_res, hfloorR, hfloorC,
        ⟨hndR, hmemR, hchR⟩, ⟨hndC, hmemC, hchC⟩, hpen_rec⟩
      have hrows_sub : res.rows ⊆ I₀ := hrows.trans hmin.1
      have hcols_sub : res.cols ⊆ J₀ := hcols.trans ((Finset.erase_subset v J').trans hmin.2.1)
      have hv_not_cols : v ∉ res.cols := fun hv_c =>
        (Finset.mem_erase.mp (hcols hv_c)).1 rfl
      have hv_not_del : v ∉ res.delCols.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨y, hy, hyv⟩ := hmem
        have hy1 := (hmemC y hy).1
        rw [Finset.mem_sdiff, Finset.mem_erase] at hy1
        exact hy1.1.1 hyv
      have hstep_pen : penalized μ γ K p q I' (J'.erase v) =
          penalized μ γ K p q I' J' + γ v * (-colMargin μ K I' v - q) := by
        unfold penalized rectSum K11RectangularObstruction.rectSum colMargin
        have hsumJ : ∑ y ∈ J', γ y = ∑ y ∈ J'.erase v, γ y + γ v :=
          (Finset.add_sum_erase J' γ hv_mem).symm.trans (add_comm _ _)
        have hsumRect : (∑ x ∈ I', ∑ y ∈ J', μ x * γ y * K x y) =
            (∑ x ∈ I', ∑ y ∈ J'.erase v, μ x * γ y * K x y) +
              γ v * (∑ x ∈ I', μ x * K x v) := by
          rw [Finset.sum_comm]
          nth_rw 2 [Finset.sum_comm]
          rw [← Finset.add_sum_erase J' (fun y => ∑ x ∈ I', μ x * γ y * K x y) hv_mem]
          have hcol : ∑ x ∈ I', μ x * γ v * K x v = γ v * ∑ x ∈ I', μ x * K x v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hcol]; ring
        rw [hsumJ, hsumRect]
        ring
      refine ⟨hrows_sub, hcols_sub, hmin_res, hfloorR, hfloorC, ?_, ?_, ?_⟩
      · refine ⟨hndR, ?_, hchR⟩
        intro x hx
        obtain ⟨hx1, hx2, hx3, hx4⟩ := hmemR x hx
        rw [Finset.mem_sdiff] at hx1
        exact ⟨Finset.mem_sdiff.mpr ⟨hmin.1 hx1.1, hx1.2⟩,
          hx2, hx3.trans ((Finset.erase_subset v J').trans hmin.2.1), hx4⟩
      · refine ⟨List.nodup_cons.mpr ⟨hv_not_del, hndC⟩, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy_tail
          · exact ⟨Finset.mem_sdiff.mpr ⟨hmin.2.1 hv_mem, hv_not_cols⟩, hrows, hmin.1, hv_lt⟩
          · obtain ⟨hy1, hy2, hy3, hy4⟩ := hmemC y hy_tail
            rw [Finset.mem_sdiff] at hy1
            exact ⟨Finset.mem_sdiff.mpr ⟨hmin.2.1 (Finset.erase_subset v J' hy1.1), hy1.2⟩,
              hy2, hy3.trans hmin.1, hy4⟩
        · rw [List.isChain_cons]
          exact ⟨fun b hb => (hmemC b (List.mem_of_mem_head? hb)).2.2.1, hchC⟩
      · simp only [List.map_cons, List.sum_cons]
        linarith
    · refine ⟨hmin.1, hmin.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨le_rfl, le_rfl, fun A hA B hB => hmin.2.2 A (hA.trans hmin.1) B (hB.trans hmin.2.1)⟩
      · intro u hu
        by_contra hlt
        exact hR ⟨u, hu, lt_of_not_ge hlt⟩
      · intro v hv
        by_contra hlt
        exact hC ⟨v, hv, lt_of_not_ge hlt⟩
      · exact ⟨List.nodup_nil, by simp, List.isChain_nil⟩
      · exact ⟨List.nodup_nil, by simp, List.isChain_nil⟩
      · simp [hpen_min]

/-- Algebraic inequality `x < -M → -x ≤ M⁻¹ * x^2` for `0 < M`. -/
lemma neg_le_inv_mul_sq_of_lt_neg {M x : ℝ} (hM : 0 < M) (hx : x < -M) :
    -x ≤ M⁻¹ * x ^ 2 := by
  have h1 : 0 ≤ (-x - M) * (-x) := mul_nonneg (by linarith) (by linarith)
  have h2 : M * (-x) ≤ x ^ 2 := by nlinarith
  calc -x = M⁻¹ * (M * (-x)) := by field_simp [hM.ne']
    _ ≤ M⁻¹ * x ^ 2 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hM.le)

lemma list_map_sum_le {γ : Type*} (l : List γ) (f g : γ → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

lemma list_map_sum_mul {γ : Type*} (l : List γ) (c : ℝ) (f : γ → ℝ) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Complete summary theorem for `forcedDeletion` when `0 ≤ p, 0 ≤ q, 0 < M` and `0 ≤ μ, 0 ≤ γ`:
the resulting `(I*, J*)` satisfies the `-p, -q` ceilings, the `-M` floors, the withdrawal inequality,
the margin-sum loss bound, and the quadratic `M⁻¹` loss bound. -/
theorem forcedDeletion_bounds {μ : α → ℝ} {γ : β → ℝ} {K : α → β → ℝ}
    {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hM : 0 < M)
    {I₀ : Finset α} {J₀ : Finset β}
    (hμ : ∀ u ∈ I₀, 0 ≤ μ u) (hγ : ∀ v ∈ J₀, 0 ≤ γ v) :
    let res := forcedDeletion μ γ K p q M I₀ J₀
    res.rows ⊆ I₀ ∧ res.cols ⊆ J₀ ∧
    (∀ I' ⊆ res.rows, ∀ J' ⊆ res.cols,
      rectSum μ γ K I' J' ≥
        rectSum μ γ K res.rows res.cols + p * (∑ u ∈ res.rows \ I', μ u) +
          q * (∑ v ∈ res.cols \ J', γ v)) ∧
    (∀ u ∈ res.rows, 0 < μ u → rowMargin γ K res.cols u ≤ -p) ∧
    (∀ v ∈ res.cols, 0 < γ v → colMargin μ K res.rows v ≤ -q) ∧
    (∀ u ∈ res.rows, -M ≤ rowMargin γ K res.cols u) ∧
    (∀ v ∈ res.cols, -M ≤ colMargin μ K res.rows v) ∧
    rectSum μ γ K I₀ J₀ ≥
      rectSum μ γ K res.rows res.cols - p * (∑ u ∈ I₀, μ u) - q * (∑ v ∈ J₀, γ v) -
        (res.delRows.map (fun x => μ x.1 * (-rowMargin γ K x.2 x.1))).sum -
        (res.delCols.map (fun y => γ y.1 * (-colMargin μ K y.2 y.1))).sum ∧
    rectSum μ γ K I₀ J₀ ≥
      rectSum μ γ K res.rows res.cols - p * (∑ u ∈ I₀, μ u) - q * (∑ v ∈ J₀, γ v) -
        M⁻¹ * (res.delRows.map (fun x => μ x.1 * (rowMargin γ K x.2 x.1) ^ 2)).sum -
        M⁻¹ * (res.delCols.map (fun y => γ y.1 * (colMargin μ K y.2 y.1) ^ 2)).sum := by
  have hinv := forcedDeletion_invariants μ γ K p q M I₀ J₀
  dsimp only at hinv ⊢
  rcases hinv with ⟨hrows, hcols, hmin_res, hfloorR, hfloorC,
    ⟨_, hmemR, _⟩, ⟨_, hmemC, _⟩, hpen⟩
  have hsum_R : ((forcedDeletion μ γ K p q M I₀ J₀).delRows.map
      (fun x => μ x.1 * (-rowMargin γ K x.2 x.1 - p))).sum ≤
      ((forcedDeletion μ γ K p q M I₀ J₀).delRows.map
        (fun x => μ x.1 * (-rowMargin γ K x.2 x.1))).sum := by
    refine list_map_sum_le _ _ _ fun x hx => ?_
    have hμx := hμ x.1 (Finset.mem_sdiff.mp (hmemR x hx).1).1
    nlinarith
  have hsum_C : ((forcedDeletion μ γ K p q M I₀ J₀).delCols.map
      (fun y => γ y.1 * (-colMargin μ K y.2 y.1 - q))).sum ≤
      ((forcedDeletion μ γ K p q M I₀ J₀).delCols.map
        (fun y => γ y.1 * (-colMargin μ K y.2 y.1))).sum := by
    refine list_map_sum_le _ _ _ fun y hy => ?_
    have hγy := hγ y.1 (Finset.mem_sdiff.mp (hmemC y hy).1).1
    nlinarith
  have hμ_res_nn : 0 ≤ ∑ u ∈ (forcedDeletion μ γ K p q M I₀ J₀).rows, μ u :=
    Finset.sum_nonneg fun u hu => hμ u (hrows hu)
  have hγ_res_nn : 0 ≤ ∑ v ∈ (forcedDeletion μ γ K p q M I₀ J₀).cols, γ v :=
    Finset.sum_nonneg fun v hv => hγ v (hcols hv)
  unfold penalized at hpen
  have hmargin_loss : rectSum μ γ K I₀ J₀ ≥
      rectSum μ γ K (forcedDeletion μ γ K p q M I₀ J₀).rows
        (forcedDeletion μ γ K p q M I₀ J₀).cols -
        p * (∑ u ∈ I₀, μ u) - q * (∑ v ∈ J₀, γ v) -
        ((forcedDeletion μ γ K p q M I₀ J₀).delRows.map
          (fun x => μ x.1 * (-rowMargin γ K x.2 x.1))).sum -
        ((forcedDeletion μ γ K p q M I₀ J₀).delCols.map
          (fun y => γ y.1 * (-colMargin μ K y.2 y.1))).sum := by
    have hp_nn : 0 ≤ p * ∑ u ∈ (forcedDeletion μ γ K p q M I₀ J₀).rows, μ u :=
      mul_nonneg hp hμ_res_nn
    have hq_nn : 0 ≤ q * ∑ v ∈ (forcedDeletion μ γ K p q M I₀ J₀).cols, γ v :=
      mul_nonneg hq hγ_res_nn
    linarith
  have hquad_R : ((forcedDeletion μ γ K p q M I₀ J₀).delRows.map
      (fun x => μ x.1 * (-rowMargin γ K x.2 x.1))).sum ≤
      M⁻¹ * ((forcedDeletion μ γ K p q M I₀ J₀).delRows.map
        (fun x => μ x.1 * (rowMargin γ K x.2 x.1) ^ 2)).sum := by
    rw [← list_map_sum_mul]
    refine list_map_sum_le _ _ _ fun x hx => ?_
    have hx_info := hmemR x hx
    have hμx := hμ x.1 (Finset.mem_sdiff.mp hx_info.1).1
    have hle := neg_le_inv_mul_sq_of_lt_neg hM hx_info.2.2.2
    calc μ x.1 * (-rowMargin γ K x.2 x.1)
        ≤ μ x.1 * (M⁻¹ * (rowMargin γ K x.2 x.1) ^ 2) := mul_le_mul_of_nonneg_left hle hμx
      _ = M⁻¹ * (μ x.1 * (rowMargin γ K x.2 x.1) ^ 2) := by ring
  have hquad_C : ((forcedDeletion μ γ K p q M I₀ J₀).delCols.map
      (fun y => γ y.1 * (-colMargin μ K y.2 y.1))).sum ≤
      M⁻¹ * ((forcedDeletion μ γ K p q M I₀ J₀).delCols.map
        (fun y => γ y.1 * (colMargin μ K y.2 y.1) ^ 2)).sum := by
    rw [← list_map_sum_mul]
    refine list_map_sum_le _ _ _ fun y hy => ?_
    have hy_info := hmemC y hy
    have hγy := hγ y.1 (Finset.mem_sdiff.mp hy_info.1).1
    have hle := neg_le_inv_mul_sq_of_lt_neg hM hy_info.2.2.2
    calc γ y.1 * (-colMargin μ K y.2 y.1)
        ≤ γ y.1 * (M⁻¹ * (colMargin μ K y.2 y.1) ^ 2) := mul_le_mul_of_nonneg_left hle hγy
      _ = M⁻¹ * (γ y.1 * (colMargin μ K y.2 y.1) ^ 2) := by ring
  refine ⟨hrows, hcols, ?_, ?_, ?_, hfloorR, hfloorC, hmargin_loss, ?_⟩
  · intro I' hI' J' hJ'
    exact penalized_min_ineq hmin_res hI' hJ'
  · intro u hu hμu
    exact row_margin_le_neg_p hmin_res hu hμu
  · intro v hv hγv
    exact col_margin_le_neg_q hmin_res hv hγv
  · linarith

end ForcedDeletion

/-! ## 3. Dyadic prefix maximal operator bound and forced-deletion connection -/

section DyadicPrefixMax

/-- Prefix sum `∑_{j < k} f u j` over `Fin n`. -/
def prefixSum {α : Type*} {n : ℕ} (f : α → Fin n → ℝ) (k : ℕ) (u : α) : ℝ :=
  ∑ j : Fin n, if (j : ℕ) < k then f u j else 0

/-- Prefix maximal operator `max_{0 ≤ k ≤ n} |prefixSum f k u|`. -/
def prefixMax {α : Type*} {n : ℕ} (f : α → Fin n → ℝ) (u : α) : ℝ :=
  (Finset.range (n + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun k => |prefixSum f k u|)

/-- Dyadic block sum at level `s` and index `m`: `∑_{j / 2^s = m} f u j`. -/
def dyadicBlock {α : Type*} {n : ℕ} (f : α → Fin n → ℝ) (s m : ℕ) (u : α) : ℝ :=
  ∑ j : Fin n, if (j : ℕ) / 2 ^ s = m then f u j else 0

lemma prefixMax_nonneg {α : Type*} {n : ℕ} (f : α → Fin n → ℝ) (u : α) :
    0 ≤ prefixMax f u := by
  unfold prefixMax
  have h0 : |prefixSum f 0 u| ≤ (Finset.range (n + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun k => |prefixSum f k u|) :=
    Finset.le_sup' (fun k => |prefixSum f k u|) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  exact le_trans (abs_nonneg _) h0

lemma abs_prefixSum_le_prefixMax {α : Type*} {n : ℕ} (f : α → Fin n → ℝ)
    {k : ℕ} (hk : k ≤ n) (u : α) :
    |prefixSum f k u| ≤ prefixMax f u := by
  unfold prefixMax
  exact Finset.le_sup' (fun m => |prefixSum f m u|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Pure arithmetic lemma: for `k ≤ 2 ^ B`, `[0, k)` partitions into at most one dyadic
interval `[2*(k/2^(s+1)) * 2^s, (2*(k/2^(s+1)) + 1) * 2^s)` per level `s ∈ {0, ..., B}`. -/
lemma dyadic_partition_spec :
    ∀ B j k : ℕ, k ≤ 2 ^ B →
      (j < k → ∃! s, s ∈ Finset.range (B + 1) ∧
        (k / 2 ^ s) % 2 = 1 ∧ j / 2 ^ s = 2 * (k / 2 ^ (s + 1))) ∧
      (k ≤ j → ∀ s ∈ Finset.range (B + 1),
        ¬ ((k / 2 ^ s) % 2 = 1 ∧ j / 2 ^ s = 2 * (k / 2 ^ (s + 1)))) := by
  intro B
  induction B with
  | zero =>
    intro j k hk
    have hk1 : k ≤ 1 := by simpa using hk
    constructor
    · intro hjk
      have hj0 : j = 0 := by omega
      have hk_eq : k = 1 := by omega
      subst hj0; subst hk_eq
      refine ⟨0, ?_, ?_⟩
      · simp
      · intro s hs
        rw [Finset.mem_range] at hs
        have : s = 0 := by omega
        exact this
    · intro hkj s hs
      rw [Finset.mem_range] at hs
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [pow_zero, Nat.div_one]
      omega
  | succ B ih =>
    intro j k hk
    have hlt_of_cond : ∀ s, (k / 2 ^ s) % 2 = 1 ∧ j / 2 ^ s = 2 * (k / 2 ^ (s + 1)) → j < k := by
      intro s ⟨hmod, hdiv⟩
      have hks : k / 2 ^ s = 2 * (k / 2 ^ (s + 1)) + 1 := by
        have hd : (k / 2 ^ s) / 2 = k / 2 ^ (s + 1) := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        omega
      have hj_lt_k : j / 2 ^ s < k / 2 ^ s := by omega
      by_contra hge
      have hkj := not_lt.mp hge
      have := Nat.div_le_div_right (c := 2 ^ s) hkj
      omega
    have huniq : ∀ s₁ s₂,
        ((k / 2 ^ s₁) % 2 = 1 ∧ j / 2 ^ s₁ = 2 * (k / 2 ^ (s₁ + 1))) →
        ((k / 2 ^ s₂) % 2 = 1 ∧ j / 2 ^ s₂ = 2 * (k / 2 ^ (s₂ + 1))) →
        s₁ = s₂ := by
      suffices h : ∀ a b, a < b →
          ((k / 2 ^ a) % 2 = 1 ∧ j / 2 ^ a = 2 * (k / 2 ^ (a + 1))) →
          ((k / 2 ^ b) % 2 = 1 ∧ j / 2 ^ b = 2 * (k / 2 ^ (b + 1))) → False by
        intro s₁ s₂ hs₁ hs₂
        rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
        · exact absurd hs₂ (fun h2 => h s₁ s₂ hlt hs₁ h2)
        · exact heq
        · exact absurd hs₁ (fun h1 => h s₂ s₁ hgt hs₂ h1)
      intro a b hab ⟨_, ha_div⟩ ⟨hb_mod, hb_div⟩
      have ha1 : j / 2 ^ (a + 1) = k / 2 ^ (a + 1) := by
        have hj1 : (j / 2 ^ a) / 2 = j / 2 ^ (a + 1) := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
      have hb_pow : 2 ^ b = 2 ^ (a + 1) * 2 ^ d := by
        rw [hd, pow_add]
      have hjk_b : j / 2 ^ b = k / 2 ^ b := by
        rw [hb_pow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ha1]
      have hkb : k / 2 ^ b = 2 * (k / 2 ^ (b + 1)) + 1 := by
        have hd2 : (k / 2 ^ b) / 2 = k / 2 ^ (b + 1) := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        omega
      omega
    constructor
    · intro hjk
      have hk2 : k / 2 ≤ 2 ^ B := by
        rw [pow_succ'] at hk
        exact Nat.div_le_of_le_mul hk
      by_cases hdiv2 : j / 2 = k / 2
      · refine ⟨0, ?_, ?_⟩
        · simp only [Finset.mem_range, Nat.zero_lt_succ, pow_zero, Nat.div_one, true_and]
          omega
        · intro s ⟨_, hs⟩
          exact huniq s 0 hs ⟨by simp; omega, by simp; omega⟩
      · have hj2_lt : j / 2 < k / 2 := by
          have := Nat.div_le_div_right (c := 2) hjk.le
          exact lt_of_le_of_ne this hdiv2
        obtain ⟨s, ⟨hs_mem, hs_cond⟩, _⟩ := (ih (j / 2) (k / 2) hk2).1 hj2_lt
        have hdiv_pow : ∀ (x m : ℕ), x / 2 ^ (m + 1) = (x / 2) / 2 ^ m := fun x m => by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        refine ⟨s + 1, ?_, ?_⟩
        · rw [Finset.mem_range] at hs_mem ⊢
          refine ⟨by omega, ?_, ?_⟩
          · rw [hdiv_pow k s]
            exact hs_cond.1
          · rw [hdiv_pow j s, hdiv_pow k (s + 1)]
            exact hs_cond.2
        · intro s' ⟨_, hs'⟩
          refine huniq s' (s + 1) hs' ⟨?_, ?_⟩
          · rw [hdiv_pow k s]
            exact hs_cond.1
          · rw [hdiv_pow j s, hdiv_pow k (s + 1)]
            exact hs_cond.2
    · intro hkj s _ hcond
      have hjk := hlt_of_cond s hcond
      omega

/-- Exact dyadic decomposition of `prefixSum` for `k ≤ 2 ^ B`. -/
lemma prefixSum_eq_sum_dyadicBlock {α : Type*} {n B : ℕ} (f : α → Fin n → ℝ)
    {k : ℕ} (hk : k ≤ 2 ^ B) (u : α) :
    prefixSum f k u =
      ∑ s ∈ Finset.range (B + 1),
        if (k / 2 ^ s) % 2 = 1 then dyadicBlock f s (2 * (k / 2 ^ (s + 1))) u else 0 := by
  unfold prefixSum dyadicBlock
  have hinner : ∀ s : ℕ,
      (if (k / 2 ^ s) % 2 = 1 then
        ∑ j : Fin n, if (j : ℕ) / 2 ^ s = 2 * (k / 2 ^ (s + 1)) then f u j else 0
      else 0) =
      ∑ j : Fin n,
        if (k / 2 ^ s) % 2 = 1 ∧ (j : ℕ) / 2 ^ s = 2 * (k / 2 ^ (s + 1)) then f u j else 0 := by
    intro s
    by_cases hs : (k / 2 ^ s) % 2 = 1
    · simp [hs]
    · simp [hs]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpart := dyadic_partition_spec B (j : ℕ) k hk
  by_cases hjk : (j : ℕ) < k
  · obtain ⟨s, ⟨hs_mem, hs_cond⟩, hs_uniq⟩ := hpart.1 hjk
    simp only [hjk, ↓reduceIte]
    symm
    rw [Finset.sum_eq_single s]
    · simp [hs_cond]
    · intro s' hs' hne
      simp only [ite_eq_right_iff, and_imp]
      intro h1 h2
      exact absurd (hs_uniq s' ⟨hs', h1, h2⟩) hne
    · intro hnot
      exact absurd hs_mem hnot
  · simp only [hjk, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun s hs => ?_
    simp [hpart.2 (not_lt.mp hjk) s hs]

/-- Two-term Minkowski inequality in `L^2(μ)` on a `Finset α`. -/
lemma l2_add_le {α : Type*} (I₀ : Finset α) (μ a b : α → ℝ)
    (hμ : ∀ u ∈ I₀, 0 ≤ μ u) :
    Real.sqrt (∑ u ∈ I₀, μ u * (a u + b u) ^ 2) ≤
      Real.sqrt (∑ u ∈ I₀, μ u * (a u) ^ 2) + Real.sqrt (∑ u ∈ I₀, μ u * (b u) ^ 2) := by
  have ha_nn : 0 ≤ ∑ u ∈ I₀, μ u * (a u) ^ 2 :=
    Finset.sum_nonneg fun u hu => mul_nonneg (hμ u hu) (sq_nonneg _)
  have hb_nn : 0 ≤ ∑ u ∈ I₀, μ u * (b u) ^ 2 :=
    Finset.sum_nonneg fun u hu => mul_nonneg (hμ u hu) (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I₀
    (fun u => Real.sqrt (μ u) * a u) (fun u => Real.sqrt (μ u) * b u)
  have hL : (∑ u ∈ I₀, (Real.sqrt (μ u) * a u) * (Real.sqrt (μ u) * b u)) =
      ∑ u ∈ I₀, μ u * a u * b u := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hsq := Real.mul_self_sqrt (hμ u hu)
    calc (Real.sqrt (μ u) * a u) * (Real.sqrt (μ u) * b u)
        = (Real.sqrt (μ u) * Real.sqrt (μ u)) * a u * b u := by ring
      _ = μ u * a u * b u := by rw [hsq]
  have hRA : (∑ u ∈ I₀, (Real.sqrt (μ u) * a u) ^ 2) = ∑ u ∈ I₀, μ u * (a u) ^ 2 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mul_pow, Real.sq_sqrt (hμ u hu)]
  have hRB : (∑ u ∈ I₀, (Real.sqrt (μ u) * b u) ^ 2) = ∑ u ∈ I₀, μ u * (b u) ^ 2 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mul_pow, Real.sq_sqrt (hμ u hu)]
  rw [hL, hRA, hRB] at hcs
  have hcross : ∑ u ∈ I₀, μ u * a u * b u ≤
      Real.sqrt (∑ u ∈ I₀, μ u * (a u) ^ 2) * Real.sqrt (∑ u ∈ I₀, μ u * (b u) ^ 2) := by
    have hsq_le : (∑ u ∈ I₀, μ u * a u * b u) ^ 2 ≤
        (Real.sqrt (∑ u ∈ I₀, μ u * (a u) ^ 2) * Real.sqrt (∑ u ∈ I₀, μ u * (b u) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      exact hcs
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∑ u ∈ I₀, μ u * (a u + b u) ^ 2 =
      ∑ u ∈ I₀, μ u * (a u) ^ 2 + 2 * (∑ u ∈ I₀, μ u * a u * b u) + ∑ u ∈ I₀, μ u * (b u) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hsq_total : ∑ u ∈ I₀, μ u * (a u + b u) ^ 2 ≤
      (Real.sqrt (∑ u ∈ I₀, μ u * (a u) ^ 2) + Real.sqrt (∑ u ∈ I₀, μ u * (b u) ^ 2)) ^ 2 := by
    rw [add_pow_two, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    linarith
  calc Real.sqrt (∑ u ∈ I₀, μ u * (a u + b u) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ u ∈ I₀, μ u * (a u) ^ 2) +
          Real.sqrt (∑ u ∈ I₀, μ u * (b u) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_total
    _ = Real.sqrt (∑ u ∈ I₀, μ u * (a u) ^ 2) + Real.sqrt (∑ u ∈ I₀, μ u * (b u) ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Finite Minkowski inequality in `L^2(μ)` over `S : Finset ℕ`. -/
lemma l2_finset_sum_le {α : Type*} (I₀ : Finset α) (S : Finset ℕ) (μ : α → ℝ)
    (g : ℕ → α → ℝ) (hμ : ∀ u ∈ I₀, 0 ≤ μ u) :
    Real.sqrt (∑ u ∈ I₀, μ u * (∑ s ∈ S, g s u) ^ 2) ≤
      ∑ s ∈ S, Real.sqrt (∑ u ∈ I₀, μ u * (g s u) ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    have h1 := l2_add_le I₀ μ (g s) (fun u => ∑ t ∈ S, g t u) hμ
    exact le_trans h1 (add_le_add le_rfl ih)

/-- Dyadic prefix maximal operator bound (formula (C)):
if every subset `D ⊆ Fin n` satisfies `∑ u ∈ I₀, μ u * (∑ j ∈ D, γ j * K u j)^2 ≤ opNorm^2 * ∑ j ∈ D, γ j`,
then the prefix maximal function `M(u) = max_{0 ≤ k ≤ n} |∑_{j < k} γ j * K u j|` satisfies
`√(∑ u ∈ I₀, μ u * (M u)^2) ≤ (1 + ⌈log₂ n⌉) * opNorm * √(∑ j, γ j)`. -/
theorem dyadic_prefix_max_bound {α : Type*} {n : ℕ}
    (I₀ : Finset α) (μ : α → ℝ) (γ : Fin n → ℝ) (K : α → Fin n → ℝ)
    (opNorm : ℝ) (hop : 0 ≤ opNorm)
    (hμ : ∀ u ∈ I₀, 0 ≤ μ u) (hγ : ∀ j : Fin n, 0 ≤ γ j)
    (hT : ∀ D : Finset (Fin n),
      ∑ u ∈ I₀, μ u * (∑ j ∈ D, γ j * K u j) ^ 2 ≤ opNorm ^ 2 * ∑ j ∈ D, γ j) :
    let f : α → Fin n → ℝ := fun u j => γ j * K u j
    Real.sqrt (∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2) ≤
      ((Nat.clog 2 n : ℝ) + 1) * opNorm * Real.sqrt (∑ j : Fin n, γ j) ∧
    ∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2 ≤
      ((Nat.clog 2 n : ℝ) + 1) ^ 2 * opNorm ^ 2 * (∑ j : Fin n, γ j) := by
  classical
  set f : α → Fin n → ℝ := fun u j => γ j * K u j
  set B : ℕ := Nat.clog 2 n
  have hnB : n ≤ 2 ^ B := Nat.le_pow_clog (by norm_num) n
  set g : ℕ → α → ℝ := fun s u =>
    Real.sqrt (∑ m ∈ Finset.range n, (dyadicBlock f s m u) ^ 2)
  have hpoint : ∀ u : α, prefixMax f u ≤ ∑ s ∈ Finset.range (B + 1), g s u := by
    intro u
    unfold prefixMax
    apply Finset.sup'_le
    intro k hk
    rw [Finset.mem_range] at hk
    have hk_le : k ≤ 2 ^ B := le_trans (Nat.lt_succ_iff.mp hk) hnB
    rw [prefixSum_eq_sum_dyadicBlock f hk_le u]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
    split_ifs
    · set m := 2 * (k / 2 ^ (s + 1))
      by_cases hm : m ∈ Finset.range n
      · have hsq : (dyadicBlock f s m u) ^ 2 ≤
            ∑ m' ∈ Finset.range n, (dyadicBlock f s m' u) ^ 2 :=
          Finset.single_le_sum (f := fun m' => (dyadicBlock f s m' u) ^ 2)
            (fun m' _ => sq_nonneg _) hm
        calc |dyadicBlock f s m u|
            = Real.sqrt ((dyadicBlock f s m u) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (∑ m' ∈ Finset.range n, (dyadicBlock f s m' u) ^ 2) :=
              Real.sqrt_le_sqrt hsq
      · have hzero : dyadicBlock f s m u = 0 := by
          unfold dyadicBlock
          refine Finset.sum_eq_zero fun j _ => ?_
          simp only [ite_eq_right_iff]
          intro heq
          exfalso
          apply hm
          rw [Finset.mem_range, ← heq]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) j.isLt
        rw [hzero, abs_zero]
        exact Real.sqrt_nonneg _
    · rw [abs_zero]
      exact Real.sqrt_nonneg _
  have hM_le_sum : Real.sqrt (∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2) ≤
      Real.sqrt (∑ u ∈ I₀, μ u * (∑ s ∈ Finset.range (B + 1), g s u) ^ 2) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun u hu => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hμ u hu)
    have hnn_M : 0 ≤ prefixMax f u := prefixMax_nonneg f u
    have hle_M := hpoint u
    exact sq_le_sq' (by linarith) hle_M
  have hmink := l2_finset_sum_le I₀ (Finset.range (B + 1)) μ g hμ
  have hlevel : ∀ s : ℕ,
      Real.sqrt (∑ u ∈ I₀, μ u * (g s u) ^ 2) ≤ opNorm * Real.sqrt (∑ j : Fin n, γ j) := by
    intro s
    have hgs_sq : ∀ u, (g s u) ^ 2 = ∑ m ∈ Finset.range n, (dyadicBlock f s m u) ^ 2 := by
      intro u
      exact Real.sq_sqrt (Finset.sum_nonneg fun m _ => sq_nonneg _)
    have hsum_eq : ∑ u ∈ I₀, μ u * (g s u) ^ 2 =
        ∑ m ∈ Finset.range n, ∑ u ∈ I₀, μ u * (dyadicBlock f s m u) ^ 2 := by
      calc ∑ u ∈ I₀, μ u * (g s u) ^ 2
          = ∑ u ∈ I₀, ∑ m ∈ Finset.range n, μ u * (dyadicBlock f s m u) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hgs_sq, Finset.mul_sum]
        _ = ∑ m ∈ Finset.range n, ∑ u ∈ I₀, μ u * (dyadicBlock f s m u) ^ 2 :=
            Finset.sum_comm
    let D : ℕ → Finset (Fin n) := fun m => Finset.univ.filter (fun j : Fin n => (j : ℕ) / 2 ^ s = m)
    have hblock : ∀ m u, dyadicBlock f s m u = ∑ j ∈ D m, γ j * K u j := by
      intro m u
      unfold dyadicBlock
      rw [← Finset.sum_filter]
    have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) D := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      exact hne (hj₁.symm.trans hj₂)
    have hγ_sum : ∑ m ∈ Finset.range n, ∑ j ∈ D m, γ j ≤ ∑ j : Fin n, γ j := by
      rw [← Finset.sum_biUnion hdisj]
      refine Finset.sum_le_univ_sum_of_nonneg hγ
    have hsq_le : ∑ u ∈ I₀, μ u * (g s u) ^ 2 ≤ opNorm ^ 2 * ∑ j : Fin n, γ j := by
      rw [hsum_eq]
      calc ∑ m ∈ Finset.range n, ∑ u ∈ I₀, μ u * (dyadicBlock f s m u) ^ 2
          = ∑ m ∈ Finset.range n, ∑ u ∈ I₀, μ u * (∑ j ∈ D m, γ j * K u j) ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun u _ => ?_
            rw [hblock]
        _ ≤ ∑ m ∈ Finset.range n, opNorm ^ 2 * ∑ j ∈ D m, γ j :=
            Finset.sum_le_sum fun m _ => hT (D m)
        _ = opNorm ^ 2 * ∑ m ∈ Finset.range n, ∑ j ∈ D m, γ j := by
            rw [← Finset.mul_sum]
        _ ≤ opNorm ^ 2 * ∑ j : Fin n, γ j :=
            mul_le_mul_of_nonneg_left hγ_sum (sq_nonneg _)
    calc Real.sqrt (∑ u ∈ I₀, μ u * (g s u) ^ 2)
        ≤ Real.sqrt (opNorm ^ 2 * ∑ j : Fin n, γ j) := Real.sqrt_le_sqrt hsq_le
      _ = opNorm * Real.sqrt (∑ j : Fin n, γ j) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hop]
  have hnorm_bound : Real.sqrt (∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2) ≤
      ((B : ℝ) + 1) * opNorm * Real.sqrt (∑ j : Fin n, γ j) := by
    calc Real.sqrt (∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2)
        ≤ ∑ s ∈ Finset.range (B + 1), Real.sqrt (∑ u ∈ I₀, μ u * (g s u) ^ 2) :=
          le_trans hM_le_sum hmink
      _ ≤ ∑ _s ∈ Finset.range (B + 1), opNorm * Real.sqrt (∑ j : Fin n, γ j) :=
          Finset.sum_le_sum fun s _ => hlevel s
      _ = ((B : ℝ) + 1) * opNorm * Real.sqrt (∑ j : Fin n, γ j) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  refine ⟨hnorm_bound, ?_⟩
  have hγ_nn : 0 ≤ ∑ j : Fin n, γ j := Finset.sum_nonneg fun j _ => hγ j
  have hL_nn : 0 ≤ ∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2 :=
    Finset.sum_nonneg fun u hu => mul_nonneg (hμ u hu) (sq_nonneg _)
  have hsq : (Real.sqrt (∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2)) ^ 2 ≤
      (((B : ℝ) + 1) * opNorm * Real.sqrt (∑ j : Fin n, γ j)) ^ 2 :=
    sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2)]) hnorm_bound
  rw [Real.sq_sqrt hL_nn, mul_pow, mul_pow, Real.sq_sqrt hγ_nn] at hsq
  exact hsq

lemma isChain_subset_head_forall {β : Type*} :
    ∀ (S : Finset β) (rest : List (Finset β)),
      (S :: rest).IsChain (· ⊆ ·) → ∀ A ∈ rest, S ⊆ A := by
  intro S rest
  induction rest generalizing S with
  | nil => intro _ _ h; simp at h
  | @cons B t ih =>
    intro hch A hA
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hA with rfl | hAt
    · exact hch.1
    · exact hch.1.trans (ih B hch.2 A hAt)

/-- Any increasing chain of subsets of `J₀` can be linearly ordered into a list `L` of length
`J₀.card` whose prefixes `(L.take S.card).toFinset` recover every `S` in the chain. -/
lemma increasing_chain_prefix_list {β : Type*} [DecidableEq β] :
    ∀ (k : ℕ) (Is : List (Finset β)) (J₀ : Finset β),
      Is.length = k → Is.IsChain (· ⊆ ·) → (∀ S ∈ Is, S ⊆ J₀) →
      ∃ L : List β, L.Nodup ∧ L.toFinset = J₀ ∧ L.length = J₀.card ∧
        ∀ S ∈ Is, (L.take S.card).toFinset = S := by
  intro k
  induction k with
  | zero =>
    intro Is J₀ hlen _ _
    cases Is with
    | nil =>
      exact ⟨J₀.toList, J₀.nodup_toList, J₀.toList_toFinset, Finset.length_toList J₀, by simp⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro Is J₀ hlen hchain hsub
    cases Is with
    | nil => simp at hlen
    | @cons S rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hS_sub : S ⊆ J₀ := hsub S List.mem_cons_self
      have hrest_chain : (rest.map (· \ S)).IsChain (· ⊆ ·) := by
        have hrc : rest.IsChain (· ⊆ ·) := List.IsChain.tail hchain
        clear hsub hchain hlen ih
        induction rest with
        | nil => simp
        | @cons a t ih_t =>
          cases t with
          | nil => simp
          | @cons b t' =>
            rw [List.isChain_cons_cons] at hrc
            simp only [List.map_cons, List.isChain_cons_cons]
            exact ⟨Finset.sdiff_subset_sdiff hrc.1 le_rfl, ih_t hrc.2⟩
      have hrest_sub : ∀ T ∈ rest.map (· \ S), T ⊆ J₀ \ S := by
        intro T hT
        rw [List.mem_map] at hT
        obtain ⟨A, hA, rfl⟩ := hT
        exact Finset.sdiff_subset_sdiff (hsub A (List.mem_cons_of_mem S hA)) le_rfl
      obtain ⟨L', hnd', htoF', hlen', htake'⟩ :=
        ih (rest.map (· \ S)) (J₀ \ S) (by simpa using hlen) hrest_chain hrest_sub
      refine ⟨S.toList ++ L', ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨S.nodup_toList, hnd', fun x hx₁ y hx₂ heq => ?_⟩
        subst heq
        have hxS : x ∈ S := S.mem_toList.mp hx₁
        have hxJS : x ∈ J₀ \ S := by rw [← htoF']; exact List.mem_toFinset.mpr hx₂
        exact (Finset.mem_sdiff.mp hxJS).2 hxS
      · rw [List.toFinset_append, S.toList_toFinset, htoF', Finset.union_sdiff_of_subset hS_sub]
      · rw [List.length_append, Finset.length_toList S, hlen', Finset.card_sdiff_of_subset hS_sub]
        have hcard := Finset.card_le_card hS_sub
        omega
      · intro A hA
        rcases List.mem_cons.mp hA with rfl | hA_rest
        · rw [← Finset.length_toList A, List.take_left, A.toList_toFinset]
        · have hSA : S ⊆ A := isChain_subset_head_forall S rest hchain A hA_rest
          have htake_A := htake' (A \ S) (List.mem_map.mpr ⟨A, hA_rest, rfl⟩)
          have hcard_diff : (A \ S).card = A.card - S.card :=
            Finset.card_sdiff_of_subset hSA
          have hSlen : S.toList.length ≤ A.card := by
            rw [Finset.length_toList S]
            exact Finset.card_le_card hSA
          rw [List.take_append, List.take_of_length_le hSlen, Finset.length_toList S]
          rw [List.toFinset_append, S.toList_toFinset, ← hcard_diff, htake_A,
            Finset.union_sdiff_of_subset hSA]

lemma list_nodup_sum_le_finset {α γ : Type*} [DecidableEq α]
    (l : List γ) (φ : γ → α) (g : α → ℝ) :
    ∀ I₀ : Finset α, (l.map φ).Nodup → (∀ x ∈ l, φ x ∈ I₀) → (∀ u ∈ I₀, 0 ≤ g u) →
      (l.map (fun x => g (φ x))).sum ≤ ∑ u ∈ I₀, g u := by
  induction l with
  | nil =>
    intro I₀ _ _ hg
    simp only [List.map_nil, List.sum_nil]
    exact Finset.sum_nonneg hg
  | @cons x xs ih =>
    intro I₀ hnd hsub hg
    rw [List.map_cons, List.nodup_cons] at hnd
    have hx_mem : φ x ∈ I₀ := hsub x List.mem_cons_self
    have hxs_sub : ∀ y ∈ xs, φ y ∈ I₀.erase (φ x) := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, hsub y (List.mem_cons_of_mem x hy)⟩
      intro heq
      apply hnd.1
      rw [← heq]
      exact List.mem_map.mpr ⟨y, hy, rfl⟩
    have ih_le := ih (I₀.erase (φ x)) hnd.2 hxs_sub (fun u hu => hg u (Finset.erase_subset _ _ hu))
    simp only [List.map_cons, List.sum_cons]
    rw [← Finset.add_sum_erase I₀ g hx_mem]
    linarith

/-- Combining `forcedDeletion` with `dyadic_prefix_max_bound`:
the sum of squared deleted row margins is bounded by `(1 + ⌈log₂ #J₀⌉)^2 * opNorm^2 * ∑_{J₀} γ`. -/
theorem forcedDeletion_dyadic_row_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : α → ℝ} {γ : β → ℝ} {K : α → β → ℝ}
    {p q M opNorm : ℝ} (hop : 0 ≤ opNorm)
    {I₀ : Finset α} {J₀ : Finset β}
    (hμ : ∀ u ∈ I₀, 0 ≤ μ u) (hγ : ∀ v ∈ J₀, 0 ≤ γ v)
    (hT : ∀ D ⊆ J₀,
      ∑ u ∈ I₀, μ u * (∑ v ∈ D, γ v * K u v) ^ 2 ≤ opNorm ^ 2 * ∑ v ∈ D, γ v) :
    let res := forcedDeletion μ γ K p q M I₀ J₀
    (res.delRows.map (fun x => μ x.1 * (rowMargin γ K x.2 x.1) ^ 2)).sum ≤
      ((Nat.clog 2 J₀.card : ℝ) + 1) ^ 2 * opNorm ^ 2 * (∑ v ∈ J₀, γ v) := by
  classical
  have hinv := forcedDeletion_invariants μ γ K p q M I₀ J₀
  dsimp only at hinv ⊢
  rcases hinv with ⟨_, _, _, _, _, ⟨hndR, hmemR, hchR⟩, _, _⟩
  set res := forcedDeletion μ γ K p q M I₀ J₀
  set Js := (res.delRows.map Prod.snd).reverse
  have hJs_chain : Js.IsChain (· ⊆ ·) := by
    have hm : ∀ l : List (α × Finset β),
        l.IsChain (fun a b => b.2 ⊆ a.2) → (l.map Prod.snd).IsChain (fun a b => b ⊆ a) := by
      intro l
      induction l with
      | nil => intro _; simp
      | @cons a t ih =>
        intro hl
        cases t with
        | nil => simp
        | @cons b t' =>
          rw [List.isChain_cons_cons] at hl
          simp only [List.map_cons, List.isChain_cons_cons]
          exact ⟨hl.1, ih hl.2⟩
    exact List.isChain_reverse.mpr (hm res.delRows hchR)
  have hJs_sub : ∀ J ∈ Js, J ⊆ J₀ := by
    intro J hJ
    rw [List.mem_reverse, List.mem_map] at hJ
    obtain ⟨x, hx, rfl⟩ := hJ
    exact (hmemR x hx).2.2.1
  obtain ⟨L, hL_nd, hL_fin, hL_len, hL_take⟩ :=
    increasing_chain_prefix_list Js.length Js J₀ rfl hJs_chain hJs_sub
  let e : Fin J₀.card → β := fun j => L[j.1]'(by rw [hL_len]; exact j.isLt)
  have he_inj : Function.Injective e := by
    intro j₁ j₂ heq
    exact Fin.ext (hL_nd.getElem_inj_iff.mp heq)
  have he_mem : ∀ j : Fin J₀.card, e j ∈ J₀ := by
    intro j
    rw [← hL_fin, List.mem_toFinset]
    exact List.getElem_mem _
  have hsum_J₀ : ∀ g : β → ℝ, (∑ j : Fin J₀.card, g (e j)) = ∑ v ∈ J₀, g v := by
    intro g
    refine Finset.sum_bij (fun j _ => e j) (fun j _ => he_mem j)
      (fun j₁ _ j₂ _ h => he_inj h) ?_ (fun _ _ => rfl)
    intro v hv
    rw [← hL_fin, List.mem_toFinset, List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    exact ⟨⟨i, by rw [← hL_len]; exact hi⟩, Finset.mem_univ _, rfl⟩
  have hsum_take : ∀ k ≤ J₀.card, ∀ g : β → ℝ,
      (∑ j : Fin J₀.card, if (j : ℕ) < k then g (e j) else 0) =
        ∑ v ∈ (L.take k).toFinset, g v := by
    intro k _ g
    have hfilt : (∑ j : Fin J₀.card, if (j : ℕ) < k then g (e j) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin J₀.card => (j : ℕ) < k), g (e j) := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun j _ => e j) ?_ (fun j₁ _ j₂ _ h => he_inj h) ?_ (fun _ _ => rfl)
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨j.1, ?_, ?_⟩
      · rw [List.length_take, hL_len]
        exact lt_min hj.2 j.isLt
      · simp [e]
    · intro v hv
      rw [List.mem_toFinset, List.mem_iff_getElem] at hv
      obtain ⟨i, hi, hget⟩ := hv
      rw [List.length_take, hL_len] at hi
      have hi_k : i < k := lt_of_lt_of_le hi (min_le_left _ _)
      have hi_J : i < J₀.card := lt_of_lt_of_le hi (min_le_right _ _)
      refine ⟨⟨i, hi_J⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_k⟩, ?_⟩
      simp only [e]
      rw [List.getElem_take] at hget
      exact hget
  have hT_fin : ∀ D : Finset (Fin J₀.card),
      ∑ u ∈ I₀, μ u * (∑ j ∈ D, γ (e j) * K u (e j)) ^ 2 ≤
        opNorm ^ 2 * ∑ j ∈ D, γ (e j) := by
    intro D
    have himg1 : ∀ u, ∑ j ∈ D, γ (e j) * K u (e j) = ∑ v ∈ D.image e, γ v * K u v := by
      intro u
      symm
      exact Finset.sum_image (fun j₁ _ j₂ _ h => he_inj h)
    have himg2 : ∑ j ∈ D, γ (e j) = ∑ v ∈ D.image e, γ v := by
      symm
      exact Finset.sum_image (fun j₁ _ j₂ _ h => he_inj h)
    simp_rw [himg1, himg2]
    refine hT (D.image e) ?_
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨j, _, rfl⟩ := hv
    exact he_mem j
  have hdyad := (dyadic_prefix_max_bound I₀ μ (fun j => γ (e j)) (fun u j => K u (e j))
    opNorm hop hμ (fun j => hγ (e j) (he_mem j)) hT_fin).2
  set f : α → Fin J₀.card → ℝ := fun u j => γ (e j) * K u (e j)
  have hrow_le : ∀ x ∈ res.delRows,
      μ x.1 * (rowMargin γ K x.2 x.1) ^ 2 ≤ μ x.1 * (prefixMax f x.1) ^ 2 := by
    intro x hx
    have hx_info := hmemR x hx
    have hμx := hμ x.1 (Finset.mem_sdiff.mp hx_info.1).1
    have hx_Js : x.2 ∈ Js := List.mem_reverse.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have htake := hL_take x.2 hx_Js
    have hcard : x.2.card ≤ J₀.card := Finset.card_le_card hx_info.2.2.1
    have hmargin : rowMargin γ K x.2 x.1 = prefixSum f x.2.card x.1 := by
      unfold rowMargin prefixSum f
      nth_rw 1 [← htake]
      rw [← hsum_take x.2.card hcard (fun v => γ v * K x.1 v)]
    have habs : |rowMargin γ K x.2 x.1| ≤ prefixMax f x.1 := by
      rw [hmargin]
      exact abs_prefixSum_le_prefixMax f hcard x.1
    have hsq : (rowMargin γ K x.2 x.1) ^ 2 ≤ (prefixMax f x.1) ^ 2 :=
      sq_le_sq' (by linarith [abs_le.mp habs]) (le_trans (le_abs_self _) habs)
    exact mul_le_mul_of_nonneg_left hsq hμx
  have hlist_to_fin : (res.delRows.map (fun x => μ x.1 * (prefixMax f x.1) ^ 2)).sum ≤
      ∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2 := by
    refine list_nodup_sum_le_finset res.delRows Prod.fst (fun u => μ u * (prefixMax f u) ^ 2)
      I₀ hndR (fun x hx => (Finset.mem_sdiff.mp (hmemR x hx).1).1) ?_
    intro u hu
    exact mul_nonneg (hμ u hu) (sq_nonneg _)
  calc (res.delRows.map (fun x => μ x.1 * (rowMargin γ K x.2 x.1) ^ 2)).sum
      ≤ (res.delRows.map (fun x => μ x.1 * (prefixMax f x.1) ^ 2)).sum :=
        list_map_sum_le _ _ _ hrow_le
    _ ≤ ∑ u ∈ I₀, μ u * (prefixMax f u) ^ 2 := hlist_to_fin
    _ ≤ ((Nat.clog 2 J₀.card : ℝ) + 1) ^ 2 * opNorm ^ 2 * (∑ j : Fin J₀.card, γ (e j)) := hdyad
    _ = ((Nat.clog 2 J₀.card : ℝ) + 1) ^ 2 * opNorm ^ 2 * (∑ v ∈ J₀, γ v) := by
        rw [hsum_J₀]

end DyadicPrefixMax

/-! ## 4. Algebraic unit-projection identity (B) -/

section UnitProjection

/-- General commutative-ring expansion of `∏_{i ∈ s} (a i - b i)`:
`∏ i ∈ s, (a i - b i) = ∑ d ∈ s.powerset, (-1)^(s \ d).card * (∏ i ∈ d, a i) * (∏ i ∈ s \ d, b i)`. -/
theorem prod_sub_eq_sum_powerset {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a b : ι → R) :
    ∏ i ∈ s, (a i - b i) =
      ∑ d ∈ s.powerset, (-1 : R) ^ (s \ d).card * (∏ i ∈ d, a i) * (∏ i ∈ s \ d, b i) := by
  have h1 : ∏ i ∈ s, (a i - b i) = ∏ i ∈ s, (a i + (-b i)) := by
    refine Finset.prod_congr rfl fun i _ => sub_eq_add_neg (a i) (b i)
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.prod_neg]
  ring

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS_primes : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_prime (hS_primes q hq)).mpr (fun heq => hp (heq ▸ hq))
    rw [Finset.prod_insert hp, hcop.primeFactors_mul, hp_prime.primeFactors, ih hS_primes]
    simp

lemma cardFactors_eq_card_primeFactors_of_squarefree :
    ∀ n : ℕ, Squarefree n → cardFactors n = n.primeFactors.card := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hn0 : n ≠ 0 := hn.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hm_mul : p * m = n := Nat.mul_div_cancel' hpd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul (hm_mul ▸ hn0)
      have hpm_not : ¬ p ∣ m := by
        intro hpm
        have hp2 : p * p ∣ n := hm_mul ▸ mul_dvd_mul_left p hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hn p hp2))
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_not
      have hm_sf : Squarefree m := hn.squarefree_of_dvd (hm_mul ▸ dvd_mul_left m p)
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have hcf_mul : cardFactors (p * m) = cardFactors p + cardFactors m :=
        ArithmeticFunction.cardFactors_mul hp.ne_zero hm0
      have hpf_mul : (p * m).primeFactors.card = p.primeFactors.card + m.primeFactors.card := by
        rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
      have hcf_p : cardFactors p = 1 := ArithmeticFunction.cardFactors_apply_prime hp
      have hpf_p : p.primeFactors.card = 1 := by rw [hp.primeFactors, Finset.card_singleton]
      rw [← hm_mul, hcf_mul, hpf_mul, hcf_p, hpf_p, ih m hm_lt hm_sf]

lemma moebius_eq_neg_one_pow_card_primeFactors {n : ℕ} (hn : Squarefree n) :
    (moebius n : ℤ) = (-1 : ℤ) ^ n.primeFactors.card := by
  rw [moebius_apply_of_squarefree hn, cardFactors_eq_card_primeFactors_of_squarefree n hn]

/-- Specialization of `prod_sub_eq_sum_powerset` to squarefree `m : ℕ` over `m.divisors`
with Möbius weights `μ(m / d)`:
`∏ p ∈ m.primeFactors, (a p - b p) = ∑ d ∈ m.divisors, (moebius (m / d) : R) * (∏ p ∈ d.primeFactors, a p) * (∏ p ∈ (m / d).primeFactors, b p)`. -/
theorem prod_sub_eq_sum_divisors_moebius {R : Type*} [CommRing R]
    {m : ℕ} (hm : Squarefree m) (a b : ℕ → R) :
    ∏ p ∈ m.primeFactors, (a p - b p) =
      ∑ d ∈ m.divisors,
        (moebius (m / d) : R) * (∏ p ∈ d.primeFactors, a p) *
          (∏ p ∈ (m / d).primeFactors, b p) := by
  rw [prod_sub_eq_sum_powerset]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Nat.mem_divisors]
    refine ⟨?_, hm.ne_zero⟩
    have hsub : ∏ p ∈ T, p ∣ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset T m.primeFactors (fun p => p) (Finset.mem_powerset.mp hT)
    rwa [Nat.prod_primeFactors_of_squarefree hm] at hsub
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := primeFactors_prod_primes (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp))
    have h2 := primeFactors_prod_primes (fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp))
    rw [← h1, ← h2, heq]
  · intro d hd
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm.ne_zero), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree
      (hm.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro T hT
    have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
    have hT_sub : T ⊆ m.primeFactors := Finset.mem_powerset.mp hT
    set d := ∏ p ∈ T, p
    have hd_pf : d.primeFactors = T := primeFactors_prod_primes hTp
    have hmul : d * (∏ p ∈ m.primeFactors \ T, p) = m := by
      have hs := Finset.prod_sdiff (s₁ := T) (s₂ := m.primeFactors) (f := fun p => p) hT_sub
      change (∏ p ∈ m.primeFactors \ T, p) * d = ∏ p ∈ m.primeFactors, p at hs
      rw [mul_comm, hs, Nat.prod_primeFactors_of_squarefree hm]
    have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hTp p hp).pos
    have hquot : m / d = ∏ p ∈ m.primeFactors \ T, p :=
      Nat.div_eq_of_eq_mul_right hd_pos hmul.symm
    have hq_primes : ∀ p ∈ m.primeFactors \ T, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
    have hquot_pf : (m / d).primeFactors = m.primeFactors \ T := by
      rw [hquot]
      exact primeFactors_prod_primes hq_primes
    have hdvd_quot : m / d ∣ m :=
      Nat.div_dvd_of_dvd ⟨∏ p ∈ m.primeFactors \ T, p, hmul.symm⟩
    have hquot_sf : Squarefree (m / d) := hm.squarefree_of_dvd hdvd_quot
    have hmob : (moebius (m / d) : R) = (-1 : R) ^ (m.primeFactors \ T).card := by
      have hz := moebius_eq_neg_one_pow_card_primeFactors hquot_sf
      rw [hquot_pf] at hz
      have hc : ((moebius (m / d) : ℤ) : R) = (((-1 : ℤ) ^ (m.primeFactors \ T).card : ℤ) : R) :=
        congrArg Int.cast hz
      simpa using hc
    rw [hd_pf, hquot_pf, hmob]

/-- Unit-projection factor `B_{p, a}(t) = 1_{t ≡ a mod p} - 1_{p ∤ t} / (p - 1)`. -/
noncomputable def unitResidueFactor (p a t : ℕ) : ℝ :=
  (if t ≡ a [MOD p] then (1 : ℝ) else 0) -
    (if ¬ p ∣ t then 1 / ((p : ℝ) - 1) else 0)

/-- For any prime `p`, averaging `1_{t ≡ r mod p}` uniformly over the reduced residue system
`{r < p | Nat.Coprime p r}` yields `1_{p ∤ t} / (p - 1)`. -/
lemma avg_units_mod_prime {p : ℕ} (hp : Nat.Prime p) (t : ℕ) :
    ((p : ℝ) - 1)⁻¹ *
      (∑ r ∈ (Finset.range p).filter (Nat.Coprime p),
        if t ≡ r [MOD p] then (1 : ℝ) else 0) =
      if ¬ p ∣ t then 1 / ((p : ℝ) - 1) else 0 := by
  by_cases hdiv : p ∣ t
  · simp only [hdiv, not_true_eq_false, ↓reduceIte]
    have hsum0 : (∑ r ∈ (Finset.range p).filter (Nat.Coprime p),
        if t ≡ r [MOD p] then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hr
      simp only [ite_eq_right_iff]
      intro hmod
      exfalso
      have htr : t % p = r % p := hmod
      rw [Nat.dvd_iff_mod_eq_zero.mp hdiv, Nat.mod_eq_of_lt hr.1] at htr
      have hr0 : r = 0 := htr.symm
      subst hr0
      exact hp.ne_one ((Nat.coprime_zero_right p).mp hr.2)
    rw [hsum0, mul_zero]
  · simp only [hdiv, not_false_eq_true, ↓reduceIte]
    have hcop_rem : Nat.Coprime p (t % p) := by
      rw [hp.coprime_iff_not_dvd]
      intro hpd
      exact hdiv (Nat.dvd_of_mod_eq_zero (Nat.dvd_iff_mod_eq_zero.mp hpd |> fun h => by simpa using h))
    have hrem_mem : t % p ∈ (Finset.range p).filter (Nat.Coprime p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hp.pos), hcop_rem⟩
    have hsum1 : (∑ r ∈ (Finset.range p).filter (Nat.Coprime p),
        if t ≡ r [MOD p] then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (t % p)]
      · simp [Nat.ModEq]
      · intro r hr hne
        rw [Finset.mem_filter, Finset.mem_range] at hr
        simp only [ite_eq_right_iff]
        intro hmod
        have htr : t % p = r % p := hmod
        rw [Nat.mod_eq_of_lt hr.1] at htr
        exact absurd htr.symm hne
      · intro hnot
        exact absurd hrem_mem hnot
    rw [hsum1, mul_one, one_div]

/-- Exact algebraic unit-projection identity (formula (B)):
`∏_{p ∣ m} B_{p, a_p}(t) = ∑_{d ∣ m} μ(m/d) * (∏_{p ∣ d} 1_{t ≡ a_p mod p}) * ∏_{p ∣ m/d} E_{b_p ∈ (ℤ/pℤ)ˣ}[1_{t ≡ b_p mod p}]`. -/
theorem moebius_unit_projection {m : ℕ} (hm : Squarefree m) (a : ℕ → ℕ) (t : ℕ) :
    ∏ p ∈ m.primeFactors, unitResidueFactor p (a p) t =
      ∑ d ∈ m.divisors,
        (moebius (m / d) : ℝ) *
          (∏ p ∈ d.primeFactors, if t ≡ a p [MOD p] then (1 : ℝ) else 0) *
          (∏ p ∈ (m / d).primeFactors,
            ((p : ℝ) - 1)⁻¹ *
              ∑ r ∈ (Finset.range p).filter (Nat.Coprime p),
                if t ≡ r [MOD p] then (1 : ℝ) else 0) := by
  have h1 := prod_sub_eq_sum_divisors_moebius (R := ℝ) hm
    (fun p => if t ≡ a p [MOD p] then (1 : ℝ) else 0)
    (fun p => if ¬ p ∣ t then 1 / ((p : ℝ) - 1) else 0)
  have hlhs : ∏ p ∈ m.primeFactors, unitResidueFactor p (a p) t =
      ∏ p ∈ m.primeFactors,
        ((if t ≡ a p [MOD p] then (1 : ℝ) else 0) -
          (if ¬ p ∣ t then 1 / ((p : ℝ) - 1) else 0)) := by
    refine Finset.prod_congr rfl fun p _ => rfl
  rw [hlhs, h1]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  exact (avg_units_mod_prime hp_prime t).symm

lemma sum_divisors_moebius_quotient {R : Type*} [CommRing R] {m : ℕ} (hm0 : m ≠ 0) :
    ∑ d ∈ m.divisors, (moebius (m / d) : R) = ∑ e ∈ m.divisors, (moebius e : R) := by
  refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₁)
    have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd₂)
    have hq0 : m / d₂ ≠ 0 := by
      intro hz0
      rw [hz0, zero_mul] at h2
      exact hm0 h2.symm
    have : d₁ * (m / d₂) = d₂ * (m / d₂) := by
      calc d₁ * (m / d₂) = (m / d₁) * d₁ := by rw [← heq, mul_comm]
        _ = m := h1
        _ = (m / d₂) * d₂ := h2.symm
        _ = d₂ * (m / d₂) := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) this
  · intro e he
    refine ⟨m / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hm0⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors he) hm0
  · intro _ _; rfl

/-- Cancellation of any subtracted mean `c` independent of `d` when `m > 1` is squarefree:
`∑_{d ∣ m} μ(m / d) * c = 0`. -/
theorem moebius_sub_mean_eq_zero {R : Type*} [CommRing R]
    {m : ℕ} (hm : Squarefree m) (hm1 : 1 < m) (c : R) :
    ∑ d ∈ m.divisors, (moebius (m / d) : R) * c = 0 := by
  have hz : ∑ e ∈ m.divisors, (moebius e : ℤ) = 0 := by
    have h := prod_sub_eq_sum_divisors_moebius (R := ℤ) hm (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))
    have hne : m.primeFactors.Nonempty := by
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1.ne'
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne_zero⟩⟩
    have h0 : ∏ _p ∈ m.primeFactors, ((1 : ℤ) - 1) = 0 := by
      obtain ⟨p, hp⟩ := hne
      exact Finset.prod_eq_zero hp (by norm_num)
    rw [h0] at h
    calc ∑ e ∈ m.divisors, (moebius e : ℤ)
        = ∑ d ∈ m.divisors, (moebius (m / d) : ℤ) :=
          (sum_divisors_moebius_quotient hm.ne_zero).symm
      _ = ∑ d ∈ m.divisors, (moebius (m / d) : ℤ) * (∏ _p ∈ d.primeFactors, 1) *
            (∏ _p ∈ (m / d).primeFactors, 1) := by
          refine Finset.sum_congr rfl fun d _ => by simp
      _ = 0 := h.symm
  have hsum_zero : ∑ e ∈ m.divisors, (moebius e : R) = 0 := by
    have hc : ((∑ e ∈ m.divisors, (moebius e : ℤ) : ℤ) : R) = ((0 : ℤ) : R) := congrArg Int.cast hz
    simpa using hc
  rw [← Finset.sum_mul, sum_divisors_moebius_quotient hm.ne_zero, hsum_zero, zero_mul]

end UnitProjection

#print axioms exists_min_subrect
#print axioms penalized_min_ineq
#print axioms row_margin_le_neg_p
#print axioms col_margin_le_neg_q
#print axioms rectSum_ge_min
#print axioms forcedDeletion_invariants
#print axioms forcedDeletion_bounds
#print axioms dyadic_prefix_max_bound
#print axioms forcedDeletion_dyadic_row_bound
#print axioms prod_sub_eq_sum_powerset
#print axioms prod_sub_eq_sum_divisors_moebius
#print axioms moebius_unit_projection
#print axioms moebius_sub_mean_eq_zero

end TwinPrimes.BoundedGapSieve.K11RectangularContraction
