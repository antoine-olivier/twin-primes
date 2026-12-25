import TwinPrimes.ParityBarriers.MobiusSelbergThreshold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# General `r`-Divisor Isolation on `Π_K` (`|π| ≤ 2^(r-1)` at the Sharp Threshold `ϑ ≥ 1 - x_max`)

Generalizes the prime (`r = 1`, `|π| = 1`) and semiprime (`r = 2`, `|π| = 2`) non-erasure
theorems of `MobiusSelbergThreshold` and `MobiusSelbergBurnside` to **arbitrary `r = d + 1`
signed divisors** (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Definition (`mobiusRDivisorRow`)**:
   For `S : Fin r → Finset (Fin K)`,
   `mobiusRDivisorRow S π := ∏ a : Fin r, mobiusDivisorRow (S a) π`.

2. **Exact indicator reconstruction (`sum_mobiusRDivisorRow_eq_unit_indicator`)**:
   Given any partition `τ : Setoid (Fin K)` with `Fintype.card (Quotient τ) ≤ 2 ^ d`
   and an injective encoding `code : Quotient τ ↪ (Fin d → Bool)`, fixing the `d` sets
   `U a := {i | code ⟦i⟧ a = true}` forces `π ≤ τ`, while summing the `(d+1)`-st set
   `S₀ = ⋃_v T_v` over `T_v ⊆ blockOf v \ {anchor v}` reconstructs `± 1_{π = τ}` with
   a sign `σ ∈ {+1, -1}` (`σ * σ = 1`).

3. **Sharp truncated & untruncated non-erasure (`no_r_divisor_erasure_at_or_above_threshold`,
   `no_r_divisor_erasure_untruncated`)**:
   Shifting `code` by XOR so `code ⟦i₀⟧ = fun _ => false` (where `x i₀ = x_max`) ensures
   `i₀ ∉ ⋃_{a : Fin (d+1)} S a`, hence `∑_{j ∈ ⋃_a S a} x j ≤ 1 - x_max ≤ ϑ` for every
   tuple in the sum. Thus, at the **exact same sharp LCM threshold `ϑ ≥ 1 - x_max`**,
   every partition `τ` with `|τ| ≤ 2 ^ d = 2 ^ (r - 1)` blocks satisfies `w τ = 0`.
-/

namespace TwinPrimes.ParityBarriers.MobiusRDivisorIsolation

open TwinPrimes.ParityBarriers.MobiusDegreeObstruction
open TwinPrimes.ParityBarriers.MobiusSelbergThreshold

open scoped Classical

noncomputable section

/-- The `r`-divisor signed Möbius row `∏_{a : Fin r} mobiusDivisorRow (S a) π`. -/
def mobiusRDivisorRow {K r : ℕ} (S : Fin r → Finset (Fin K)) (π : Setoid (Fin K)) : ℤ :=
  ∏ a : Fin r, mobiusDivisorRow (S a) π

lemma mobiusDivisorRow_empty {K : ℕ} (π : Setoid (Fin K)) :
    mobiusDivisorRow ∅ π = 1 := by
  simp only [mobiusDivisorRow]
  have hempty : isBlockUnion π ∅ := fun _ _ _ => by simp
  have hcard0 : (blocksIn π ∅).card = 0 := by
    rw [Finset.card_eq_zero]
    ext q
    simp [blocksIn]
  simp [hempty, hcard0]

/-- When `π` refines a disjoint family `B : ι → Finset (Fin K)` (so each `B v` is a block-union
of `π`) and `T v ⊆ B v`, `mobiusDivisorRow` factors multiplicatively over the disjoint union
`⋃_v T v`. -/
lemma mobiusDivisorRow_biUnion_factor {K : ℕ} {ι : Type*} [Fintype ι]
    (π : Setoid (Fin K))
    (B : ι → Finset (Fin K))
    (hdisj : ∀ u v : ι, u ≠ v → Disjoint (B u) (B v))
    (hbuB : ∀ v : ι, isBlockUnion π (B v))
    (T : ι → Finset (Fin K))
    (hTsub : ∀ v : ι, T v ⊆ B v) :
    mobiusDivisorRow (Finset.univ.biUnion T) π = ∏ v : ι, mobiusDivisorRow (T v) π := by
  have hbu_iff : isBlockUnion π (Finset.univ.biUnion T) ↔ ∀ v : ι, isBlockUnion π (T v) := by
    constructor
    · intro hU v i j hij
      constructor
      · intro hi
        have hiB : i ∈ B v := hTsub v hi
        have hjB : j ∈ B v := (hbuB v i j hij).mp hiB
        have hjU : j ∈ Finset.univ.biUnion T :=
          (hU i j hij).mp (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hi⟩)
        obtain ⟨u, _, hju⟩ := Finset.mem_biUnion.mp hjU
        by_cases huv : u = v
        · exact huv ▸ hju
        · exact (Finset.disjoint_left.mp (hdisj u v huv) (hTsub u hju) hjB).elim
      · intro hj
        have hjB : j ∈ B v := hTsub v hj
        have hiB : i ∈ B v := (hbuB v i j hij).mpr hjB
        have hiU : i ∈ Finset.univ.biUnion T :=
          (hU i j hij).mpr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hj⟩)
        obtain ⟨u, _, hiu⟩ := Finset.mem_biUnion.mp hiU
        by_cases huv : u = v
        · exact huv ▸ hiu
        · exact (Finset.disjoint_left.mp (hdisj u v huv) (hTsub u hiu) hiB).elim
    · intro hAll i j hij
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv⟩ => ⟨v, (hAll v i j hij).mp hv⟩,
             fun ⟨v, hv⟩ => ⟨v, (hAll v i j hij).mpr hv⟩⟩
  by_cases hAll : ∀ v : ι, isBlockUnion π (T v)
  · have hU : isBlockUnion π (Finset.univ.biUnion T) := hbu_iff.mpr hAll
    simp only [mobiusDivisorRow, hU, hAll, ite_true]
    have hblocks :
        blocksIn π (Finset.univ.biUnion T) = Finset.univ.biUnion (fun v => blocksIn π (T v)) := by
      ext q
      simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨a, ⟨v, hav⟩, rfl⟩
        exact ⟨v, a, hav, rfl⟩
      · rintro ⟨v, a, hav, rfl⟩
        exact ⟨a, ⟨v, hav⟩, rfl⟩
    have hblocks_disj :
        Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) (fun v => blocksIn π (T v)) := by
      intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hqu hqv
      simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and] at hqu hqv
      obtain ⟨a, ha, rfl⟩ := hqu
      obtain ⟨b, hb, hab⟩ := hqv
      have hrel : π a b := Quotient.exact hab.symm
      have haB : a ∈ B u := hTsub u ha
      have hbBu : b ∈ B u := (hbuB u a b hrel).mp haB
      have hbBv : b ∈ B v := hTsub v hb
      exact Finset.disjoint_left.mp (hdisj u v huv) hbBu hbBv
    rw [hblocks, Finset.card_biUnion hblocks_disj]
    rw [← Finset.prod_pow_eq_pow_sum]
  · have hnotU : ¬ isBlockUnion π (Finset.univ.biUnion T) := fun h => hAll (hbu_iff.mp h)
    simp only [mobiusDivisorRow, hnotU, ite_false]
    push Not at hAll
    obtain ⟨v₀, hv₀⟩ := hAll
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    simp [hv₀]

/-- Existence of an injective encoding `Quotient τ ↪ (Fin d → Bool)` sending `⟦i₀⟧` to
the all-`false` vector, whenever `Fintype.card (Quotient τ) ≤ 2 ^ d`. -/
lemma exists_code_zero_at {K d : ℕ} (τ : Setoid (Fin K)) (i₀ : Fin K)
    (hcard : Fintype.card (Quotient τ) ≤ 2 ^ d) :
    ∃ code : Quotient τ ↪ (Fin d → Bool), code (Quotient.mk τ i₀) = fun _ => false := by
  have hle : Fintype.card (Quotient τ) ≤ Fintype.card (Fin d → Bool) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let c₀ : Fin d → Bool := e (Quotient.mk τ i₀)
  refine ⟨⟨fun q a => xor (e q a) (c₀ a), ?_⟩, ?_⟩
  · intro q₁ q₂ h
    apply e.injective
    funext a
    have ha := congrFun h a
    cases h1 : e q₁ a <;> cases h2 : e q₂ a <;> cases h0 : c₀ a <;> simp_all
  · funext a
    exact Bool.xor_self (e (Quotient.mk τ i₀) a)

/-- **Exact `r`-divisor indicator reconstruction (`r = d + 1`, all `K ≥ 1`, all `|τ| ≤ 2^d`)**:
Given an injective encoding `code : Quotient τ ↪ (Fin d → Bool)`, the fixed separating sets
`U a := {i | code ⟦i⟧ a = true}` (`a : Fin d`), and anchors `anchor v ∈ blockOf v` for every
nonempty block `blockOf v := {i | code ⟦i⟧ = v}`, summing `mobiusRDivisorRow` over all
toggling tuples `T_v ⊆ (blockOf v).erase (anchor v)` yields `σ * 1_{π = τ}` where
`σ = ∏ a : Fin d, mobiusDivisorRow (U a) τ ∈ {+1, -1}`. -/
theorem sum_mobiusRDivisorRow_eq_unit_indicator {K d : ℕ}
    (τ : Setoid (Fin K)) (code : Quotient τ ↪ (Fin d → Bool))
    (anchor : (Fin d → Bool) → Fin K)
    (hanchor : ∀ v : Fin d → Bool,
      (Finset.univ.filter (fun i : Fin K => code (Quotient.mk τ i) = v)).Nonempty →
      anchor v ∈ Finset.univ.filter (fun i : Fin K => code (Quotient.mk τ i) = v))
    (π : Setoid (Fin K)) :
    let blockOf : (Fin d → Bool) → Finset (Fin K) :=
      fun v => Finset.univ.filter (fun i : Fin K => code (Quotient.mk τ i) = v)
    let U : Fin d → Finset (Fin K) :=
      fun a => Finset.univ.filter (fun i : Fin K => code (Quotient.mk τ i) a = true)
    let allowed : (Fin d → Bool) → Finset (Finset (Fin K)) :=
      fun v => if (blockOf v).Nonempty then ((blockOf v).erase (anchor v)).powerset else {∅}
    ∑ T ∈ Fintype.piFinset allowed,
      mobiusRDivisorRow (Fin.cons (Finset.univ.biUnion T) U) π =
      if π = τ then (∏ a : Fin d, mobiusDivisorRow (U a) τ) else 0 := by
  intro blockOf U allowed
  have hcons : ∀ T : (Fin d → Bool) → Finset (Fin K),
      mobiusRDivisorRow (Fin.cons (Finset.univ.biUnion T) U) π =
        mobiusDivisorRow (Finset.univ.biUnion T) π * ∏ a : Fin d, mobiusDivisorRow (U a) π := by
    intro T
    unfold mobiusRDivisorRow
    rw [Fin.prod_univ_succ]
    rfl
  simp_rw [hcons, ← Finset.sum_mul]
  have hU_iff : (∀ a : Fin d, isBlockUnion π (U a)) ↔ π ≤ τ := by
    constructor
    · intro hU i j hij
      have hcode : code (Quotient.mk τ i) = code (Quotient.mk τ j) := by
        funext a
        have ha := hU a i j hij
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        cases h1 : code (Quotient.mk τ i) a <;> cases h2 : code (Quotient.mk τ j) a <;>
          simp_all
      exact Quotient.exact (code.injective hcode)
    · intro hle a i j hij
      have hτ : τ i j := hle hij
      have hq : Quotient.mk τ i = Quotient.mk τ j := Quotient.sound hτ
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hq]
  by_cases hle : π ≤ τ
  · have hbuB : ∀ v : Fin d → Bool, isBlockUnion π (blockOf v) := by
      intro v i j hij
      have hq : Quotient.mk τ i = Quotient.mk τ j := Quotient.sound (hle hij)
      simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and, hq]
    have hdisjB : ∀ u v : Fin d → Bool, u ≠ v → Disjoint (blockOf u) (blockOf v) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro i hiu hiv
      simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hiu hiv
      exact huv (hiu.symm.trans hiv)
    have hTsub : ∀ T ∈ Fintype.piFinset allowed, ∀ v : Fin d → Bool, T v ⊆ blockOf v := by
      intro T hT v
      have hv : T v ∈ allowed v := Fintype.mem_piFinset.mp hT v
      dsimp only [allowed] at hv
      by_cases hne : (blockOf v).Nonempty
      · simp only [hne, ite_true, Finset.mem_powerset] at hv
        exact hv.trans (Finset.erase_subset _ _)
      · simp only [hne, ite_false, Finset.mem_singleton] at hv
        rw [hv]; exact Finset.empty_subset _
    have hsum_fac :
        (∑ T ∈ Fintype.piFinset allowed, mobiusDivisorRow (Finset.univ.biUnion T) π) =
          ∏ v : Fin d → Bool, ∑ Tv ∈ allowed v, mobiusDivisorRow Tv π := by
      calc
        (∑ T ∈ Fintype.piFinset allowed, mobiusDivisorRow (Finset.univ.biUnion T) π)
            = ∑ T ∈ Fintype.piFinset allowed, ∏ v : Fin d → Bool, mobiusDivisorRow (T v) π :=
              Finset.sum_congr rfl fun T hT =>
                mobiusDivisorRow_biUnion_factor π blockOf hdisjB hbuB T (hTsub T hT)
        _ = ∏ v : Fin d → Bool, ∑ Tv ∈ allowed v, mobiusDivisorRow Tv π := by
              have h1 : (∏ v : Fin d → Bool, ∑ Tv ∈ allowed v, mobiusDivisorRow Tv π) =
                  ∏ v : Fin d → Bool, ∑ Tv : {S // S ∈ allowed v}, mobiusDivisorRow Tv.1 π :=
                Finset.prod_congr rfl fun v _ => (Finset.sum_coe_sort (allowed v) _).symm
              rw [h1, Fintype.prod_sum]
              symm
              refine Finset.sum_nbij (fun g v => (g v).1) ?_ ?_ ?_ ?_
              · intro g _; exact Fintype.mem_piFinset.mpr fun v => (g v).2
              · intro g₁ _ g₂ _ h
                funext v
                exact Subtype.ext (congrFun h v)
              · intro T hT
                refine ⟨fun v => ⟨T v, Fintype.mem_piFinset.mp hT v⟩, Finset.mem_univ _, rfl⟩
              · intro g _; rfl
    rw [hsum_fac]
    have hterm : ∀ v : Fin d → Bool,
        (∑ Tv ∈ allowed v, mobiusDivisorRow Tv π) =
          if ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j then 1 else 0 := by
      intro v
      dsimp only [allowed]
      by_cases hne : (blockOf v).Nonempty
      · simp only [hne, ite_true]
        have ha : anchor v ∈ blockOf v := hanchor v hne
        rw [sum_mobiusDivisorRow_in_block π (blockOf v) (anchor v) ha (hbuB v)]
        have hiff :
            (blocksIn π (blockOf v)).erase (Quotient.mk π (anchor v)) = ∅ ↔
              ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j := by
          constructor
          · intro hemp i hi j hj
            have hqi : Quotient.mk π i = Quotient.mk π (anchor v) := by
              by_contra hne'
              have hm : Quotient.mk π i ∈
                  (blocksIn π (blockOf v)).erase (Quotient.mk π (anchor v)) :=
                Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, rfl⟩⟩
              rw [hemp] at hm; exact Finset.notMem_empty _ hm
            have hqj : Quotient.mk π j = Quotient.mk π (anchor v) := by
              by_contra hne'
              have hm : Quotient.mk π j ∈
                  (blocksIn π (blockOf v)).erase (Quotient.mk π (anchor v)) :=
                Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, rfl⟩⟩
              rw [hemp] at hm; exact Finset.notMem_empty _ hm
            exact Quotient.exact (hqi.trans hqj.symm)
          · intro hall
            ext q
            simp only [Finset.mem_erase, blocksIn, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            rintro hne' ⟨i, hi, rfl⟩
            exact hne' (Quotient.sound (hall i hi (anchor v) ha))
        by_cases h1 : ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j
        · rw [ite_eq_left_iff.mpr (fun h => (h (hiff.mpr h1)).elim),
              ite_eq_left_iff.mpr (fun h => (h h1).elim)]
        · have h2 : (blocksIn π (blockOf v)).erase (Quotient.mk π (anchor v)) ≠ ∅ :=
            fun h => h1 (hiff.mp h)
          rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim),
              ite_eq_right_iff.mpr (fun h => (h1 h).elim)]
      · simp only [hne, ite_false, Finset.sum_singleton, mobiusDivisorRow_empty]
        have hemp : ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j := by
          intro i hi
          exact (hne ⟨i, hi⟩).elim
        exact (ite_eq_left_iff.mpr (fun h => (h hemp).elim)).symm
    simp_rw [hterm]
    have heq_iff : (∀ v : Fin d → Bool, ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j) ↔ π = τ := by
      constructor
      · intro hall
        apply Setoid.ext
        intro i j
        constructor
        · exact fun h => hle h
        · intro hτ
          let v := code (Quotient.mk τ i)
          have hi : i ∈ blockOf v := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
          have hj : j ∈ blockOf v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [← Quotient.sound hτ]⟩
          exact hall v i hi j hj
      · intro heq v i hi j hj
        subst heq
        simp only [blockOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact Quotient.exact (code.injective (hi.trans hj.symm))
    by_cases hπτ : π = τ
    · subst hπτ
      have hall := heq_iff.mpr rfl
      have hprod1 : (∏ v : Fin d → Bool,
          if ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j then (1 : ℤ) else 0) = 1 := by
        calc
          (∏ v : Fin d → Bool,
              if ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j then (1 : ℤ) else 0)
              = ∏ _v : Fin d → Bool, (1 : ℤ) :=
            Finset.prod_congr rfl fun v _ => ite_eq_left_iff.mpr (fun h => (h (hall v)).elim)
          _ = 1 := Finset.prod_const_one
      rw [hprod1, one_mul]
      simp only [ite_true]
    · have hnot : ¬ ∀ v : Fin d → Bool, ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j :=
        fun h => hπτ (heq_iff.mp h)
      push Not at hnot
      obtain ⟨v₀, hv₀⟩ := hnot
      have hprod0 : (∏ v : Fin d → Bool,
          if ∀ i ∈ blockOf v, ∀ j ∈ blockOf v, π i j then (1 : ℤ) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
        have hnot' : ¬ ∀ i ∈ blockOf v₀, ∀ j ∈ blockOf v₀, π i j := by
          intro h
          obtain ⟨i, hi, j, hj, hnij⟩ := hv₀
          exact hnij (h i hi j hj)
        simp only [hnot', ite_false]
      rw [hprod0, zero_mul, ite_eq_right_iff.mpr (fun h => (hπτ h).elim)]
  · have hne : π ≠ τ := fun h => hle (h ▸ le_rfl)
    have hnotU : ¬ ∀ a : Fin d, isBlockUnion π (U a) := fun h => hle (hU_iff.mp h)
    push Not at hnotU
    obtain ⟨a₀, ha₀⟩ := hnotU
    have hprod0 : (∏ a : Fin d, mobiusDivisorRow (U a) π) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
      simp [mobiusDivisorRow, ha₀]
    rw [hprod0, mul_zero, ite_eq_right_iff.mpr (fun h => (hne h).elim)]

/-- **Sharp `r`-divisor non-erasure at `ϑ ≥ 1 - x_max` (all `K ≥ 1`, all `r = d + 1`, all `|τ| ≤ 2^d`)**:
For any log-sizes `x : Fin K → ℚ` (`x i ≥ 0`, `∑ x = 1`, `x i₀ = x_max`) and any LCM level
`ϑ ≥ 1 - x_max`, every weight `w : Π_K → R` annihilating all `(d + 1)`-divisor signed rows
with `∑_{j ∈ ⋃_a S a} x j ≤ ϑ` vanishes on **every** partition `τ` with `|τ| ≤ 2^d = 2^(r-1)` blocks. -/
theorem no_r_divisor_erasure_at_or_above_threshold {K d : ℕ} {R : Type*} [CommRing R]
    (x : Fin K → ℚ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (x_max ϑ : ℚ) (hi₀ : ∃ i₀ : Fin K, x i₀ = x_max) (hϑ : 1 - x_max ≤ ϑ)
    (τ : Setoid (Fin K)) (hcard : Fintype.card (Quotient τ) ≤ 2 ^ d)
    (w : Setoid (Fin K) → R)
    (hker : ∀ S : Fin (d + 1) → Finset (Fin K),
      ∑ j ∈ Finset.univ.biUnion S, x j ≤ ϑ →
      ∑ π : Setoid (Fin K), w π * (mobiusRDivisorRow S π : R) = 0) :
    w τ = 0 := by
  obtain ⟨i₀, hxi₀⟩ := hi₀
  obtain ⟨code, hcode0⟩ := exists_code_zero_at τ i₀ hcard
  let blockOf : (Fin d → Bool) → Finset (Fin K) :=
    fun v => Finset.univ.filter (fun i : Fin K => code (Quotient.mk τ i) = v)
  let U : Fin d → Finset (Fin K) :=
    fun a => Finset.univ.filter (fun i : Fin K => code (Quotient.mk τ i) a = true)
  let anchor : (Fin d → Bool) → Fin K := fun v =>
    if hv : v = (fun _ => false) then i₀
    else if hne : (blockOf v).Nonempty then hne.choose else i₀
  have hanchor : ∀ v : Fin d → Bool, (blockOf v).Nonempty → anchor v ∈ blockOf v := by
    intro v hne
    dsimp only [anchor]
    by_cases hv : v = (fun _ => false)
    · subst hv
      simp only [dite_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hcode0⟩
    · simp only [hv, dite_false, hne, dite_true]
      exact hne.choose_spec
  let allowed : (Fin d → Bool) → Finset (Finset (Fin K)) :=
    fun v => if (blockOf v).Nonempty then ((blockOf v).erase (anchor v)).powerset else {∅}
  let σ : ℤ := ∏ a : Fin d, mobiusDivisorRow (U a) τ
  have hσ2 : σ * σ = 1 := by
    have hbuτ : ∀ a : Fin d, isBlockUnion τ (U a) := by
      intro a i j hij
      have hq : Quotient.mk τ i = Quotient.mk τ j := Quotient.sound hij
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hq]
    have hsq : ∀ a : Fin d, mobiusDivisorRow (U a) τ * mobiusDivisorRow (U a) τ = 1 := by
      intro a
      simp only [mobiusDivisorRow, hbuτ a, ite_true]
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    calc
      σ * σ = ∏ a : Fin d, (mobiusDivisorRow (U a) τ * mobiusDivisorRow (U a) τ) :=
        (Finset.prod_mul_distrib).symm
      _ = ∏ _a : Fin d, (1 : ℤ) := Finset.prod_congr rfl fun a _ => hsq a
      _ = 1 := Finset.prod_const_one
  have hsum_eq :
      w τ = (σ : R) *
        ∑ π : Setoid (Fin K), w π * (if π = τ then (σ : R) else 0) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_left_comm, ← Int.cast_mul, hσ2, Int.cast_one, mul_one]
  rw [hsum_eq]
  have hind : ∀ π : Setoid (Fin K),
      (if π = τ then (σ : R) else 0) =
        ∑ T ∈ Fintype.piFinset allowed,
          (mobiusRDivisorRow (Fin.cons (Finset.univ.biUnion T) U) π : R) := by
    intro π
    have hZ := sum_mobiusRDivisorRow_eq_unit_indicator τ code anchor hanchor π
    have hcast :
        (∑ T ∈ Fintype.piFinset allowed,
          (mobiusRDivisorRow (Fin.cons (Finset.univ.biUnion T) U) π : R)) =
        ((∑ T ∈ Fintype.piFinset allowed,
          mobiusRDivisorRow (Fin.cons (Finset.univ.biUnion T) U) π : ℤ) : R) := by
      simp_rw [Int.cast_sum]
    rw [hcast, hZ]
    by_cases h : π = τ <;> simp [h, σ, U]
  have hinner :
      ∑ π : Setoid (Fin K), w π * (if π = τ then (σ : R) else 0) = 0 := by
    simp_rw [hind, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hsub : Finset.univ.biUnion (Fin.cons (Finset.univ.biUnion T) U) ⊆
        Finset.univ.erase i₀ := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
      intro hji0
      rw [hji0] at hj
      obtain ⟨a, _, hja⟩ := Finset.mem_biUnion.mp hj
      refine Fin.cases ?_ ?_ a hja
      · intro hi0T
        obtain ⟨v, _, hi0v⟩ := Finset.mem_biUnion.mp hi0T
        have hv : T v ∈ allowed v := Fintype.mem_piFinset.mp hT v
        dsimp only [allowed] at hv
        by_cases hne : (blockOf v).Nonempty
        · simp only [hne, ite_true, Finset.mem_powerset] at hv
          have hi0e := hv hi0v
          have hi0B : i₀ ∈ blockOf v := Finset.erase_subset _ _ hi0e
          have hv0 : v = fun _ => false := by
            have := (Finset.mem_filter.mp hi0B).2
            exact this.symm.trans hcode0
          subst hv0
          have hanc0 : anchor (fun _ => false) = i₀ := by simp [anchor]
          rw [hanc0] at hi0e
          exact (Finset.mem_erase.mp hi0e).1 rfl
        · simp only [hne, ite_false, Finset.mem_singleton] at hv
          rw [hv] at hi0v
          exact Finset.notMem_empty _ hi0v
      · intro a hi0U
        have htrue : code (Quotient.mk τ i₀) a = true := (Finset.mem_filter.mp hi0U).2
        have hfalse : code (Quotient.mk τ i₀) a = false := congrFun hcode0 a
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
    have hle : ∑ j ∈ Finset.univ.biUnion (Fin.cons (Finset.univ.biUnion T) U), x j ≤ ϑ := by
      have h1 : ∑ j ∈ Finset.univ.biUnion (Fin.cons (Finset.univ.biUnion T) U), x j ≤
          ∑ j ∈ Finset.univ.erase i₀, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hx_nonneg j)
      have h2 : ∑ j ∈ Finset.univ.erase i₀, x j + x i₀ = ∑ j : Fin K, x j :=
        Finset.sum_erase_add Finset.univ x (Finset.mem_univ i₀)
      linarith
    exact hker (Fin.cons (Finset.univ.biUnion T) U) hle
  rw [hinner, mul_zero]

/-- **Untruncated `r`-divisor non-erasure (all `K ≥ 1`, all `r = d + 1`, all `|τ| ≤ 2^d`)**:
Immediate corollary without log-sizes: any weight `w : Π_K → R` annihilating all `(d + 1)`-divisor
signed rows vanishes on every partition `τ` with `|τ| ≤ 2^d = 2^(r-1)` blocks. -/
theorem no_r_divisor_erasure_untruncated {K d : ℕ} {R : Type*} [CommRing R] (hK : 1 ≤ K)
    (τ : Setoid (Fin K)) (hcard : Fintype.card (Quotient τ) ≤ 2 ^ d)
    (w : Setoid (Fin K) → R)
    (hker : ∀ S : Fin (d + 1) → Finset (Fin K),
      ∑ π : Setoid (Fin K), w π * (mobiusRDivisorRow S π : R) = 0) :
    w τ = 0 := by
  let x : Fin K → ℚ := fun i => if i = ⟨0, hK⟩ then 1 else 0
  have hx_nonneg : ∀ i : Fin K, 0 ≤ x i := by
    intro i; dsimp only [x]; split_ifs <;> linarith
  have hx_sum : ∑ i : Fin K, x i = 1 := by
    simp [x]
  exact no_r_divisor_erasure_at_or_above_threshold x hx_nonneg hx_sum 1 1
    ⟨⟨0, hK⟩, by simp [x]⟩ (by linarith) τ hcard w (fun S _ => hker S)

#print axioms mobiusDivisorRow_biUnion_factor
#print axioms exists_code_zero_at
#print axioms sum_mobiusRDivisorRow_eq_unit_indicator
#print axioms no_r_divisor_erasure_at_or_above_threshold
#print axioms no_r_divisor_erasure_untruncated

end

end TwinPrimes.ParityBarriers.MobiusRDivisorIsolation
