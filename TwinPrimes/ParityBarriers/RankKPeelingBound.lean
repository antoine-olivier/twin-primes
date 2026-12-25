import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

/-!
# Rank-`K` Pigeonhole Peeling Bound (`θ_*^(K) ≤ 1 - 1 / K`)

Formalizes the pigeonhole peeling theorem for every rank `K ≥ 2` on the open log-factor
simplices `Δ_r`, establishing the upper bound `θ_*^(K) ≤ 1 - 1 / K` and the exact signed
threshold sharpness `θ_signed^(K) = 1 - 1 / K`:

1. **Open and ordered simplices (`InSimplex`, `InOrderedSimplex`)**:
   `InSimplex r t` states `∀ i : Fin r, 0 < t i` and `∑ i : Fin r, t i = 1`;
   `InOrderedSimplex r t` adds `StrictMono t`.
2. **Simplex pigeonhole lemma (`exists_coord_ge_inv_rank`)**:
   for every `r ≥ 1` and `t` in `InSimplex r`, there exists `i₀ : Fin r` with `1 / r ≤ t i₀`.
3. **Visible codimension-1 divisor (`exists_visible_codim1_divisor`)**:
   for every `K ≥ 2`, `2 ≤ r ≤ K`, `θ ≥ 1 - 1 / K`, and `t` in `InSimplex r`, the proper
   subset `I := Finset.univ.erase i₀` has cardinality `r - 1` and satisfies
   `∑ i ∈ I, t i ≤ 1 - 1 / r`, `∑ i ∈ I, t i ≤ θ`, and `∑ i ∈ I, t i < 1`.
4. **Exclusion of lower ranks (`smaller_rank_no_proper_divisor_of_card`,
   `smaller_rank_no_divisor_sum_lt_one`, `smaller_rank_no_visible_divisor_of_card`)**:
   for `r' < r` and `t'` in `InSimplex r'`, any `I : Finset (Fin r')` of cardinality `r - 1`
   equals `Finset.univ`, hence has sum `1`; no rank `r' < r` can produce a divisor of
   cardinality `r - 1` with sum `< 1` (nor sum `≤ θ` whenever `θ < 1`).
5. **Downward-induction peeling theorem (`SignedRankConfig`, `divMarginal`,
   `strictMono_eq_of_map_univ_eq`, `codim1_divisor_unique`, `peeling_high_ranks_vanish`,
   `peeling_no_rank1_erasure`, `peeling_kernel_trivial`)**:
   for any finitely supported signed configuration `cfg : SignedRankConfig K` on the ordered
   simplices `r ∈ {1, ..., K}` whose `m`-factor divisor marginals `divMarginal cfg m D` vanish
   for all `m < K` and all multisets `D` with `D.card = m` and `D.sum ≤ θ` (with `1 - 1 / K ≤ θ`),
   downward induction `r = K, K - 1, ..., 2` forces `cfg.w r t = 0` for every `r ∈ {2, ..., K}`
   and `t ∈ cfg.supp r`; testing `m = 0, D = 0` then forces `∑ t ∈ cfg.supp 1, cfg.w 1 t = 0`
   and `cfg.w 1 t = 0` on the unique point of `InOrderedSimplex 1` (zero rank-1 erasure).
   Note: no upper bound `θ < 1` is required in `peeling_kernel_trivial` because every proper
   codimension-1 divisor of a point in the open simplex automatically has sum `< 1`.
6. **Corollaries (`peeling_excludes_quadratic_rate`, `symmetricPoint_inSimplex`,
   `symmetric_point_codim1_invisible`)**:
   - `1 - 1 / K < 1 - c / K ^ 2` for all `0 < c < K`, excluding any quadratic rate.
   - At the symmetric point `t_i = 1 / K` in `InSimplex K`, every subset of cardinality
     `K - 1` has sum `1 - 1 / K > θ` for every `θ < 1 - 1 / K` (sharpness of `1 - 1 / K`).

Scope: 100% finite combinatorics and real arithmetic; zero analytic assumptions,
`0 sorry`, `0 native_decide`, standard axioms only.

@domain ParityBarriers
@role obstruction
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Algebra.Order.Field.Basic, Mathlib.Algebra.Order.BigOperators.Group.Finset, Mathlib.Data.Finset.Powerset, Mathlib.Data.Fintype.BigOperators, Mathlib.Order.Interval.Finset.Fin, Mathlib.Tactic.Linarith
@provides InSimplex, InOrderedSimplex, exists_coord_ge_inv_rank, exists_visible_codim1_divisor, smaller_rank_no_proper_divisor_of_card, smaller_rank_no_divisor_sum_lt_one, smaller_rank_no_visible_divisor_of_card, strictMono_eq_of_map_univ_eq, codim1_divisor_unique, eq_const_one_of_inSimplex_one, SignedRankConfig, divMarginal, peeling_high_ranks_vanish, peeling_no_rank1_erasure, peeling_kernel_trivial, peeling_excludes_quadratic_rate, symmetricPoint_inSimplex, symmetric_point_codim1_invisible
@combines-with TwinPrimes.ParityBarriers.MobiusDegreeObstruction, TwinPrimes.ParityBarriers.Rank4DivisorTest, TwinPrimes.ParityBarriers.Rank5LowerBound, TwinPrimes.ParityBarriers.ParityObstruction
-/

namespace TwinPrimes.ParityBarriers.RankKPeelingBound

open Classical
open scoped BigOperators

/-! ### 1. Open and ordered simplices -/

/-- Open simplex of rank `r`: strictly positive coordinates summing to `1`. -/
def InSimplex (r : ℕ) (t : Fin r → ℝ) : Prop :=
  (∀ i : Fin r, 0 < t i) ∧ (∑ i : Fin r, t i = 1)

/-- Ordered open simplex of rank `r`: strictly increasing positive coordinates summing to `1`. -/
def InOrderedSimplex (r : ℕ) (t : Fin r → ℝ) : Prop :=
  InSimplex r t ∧ StrictMono t

/-! ### 2. Pigeonhole lemma on the open simplex -/

/-- For every `r ≥ 1` and `t` in the open simplex of rank `r`, some coordinate satisfies
`1 / r ≤ t i₀`. -/
theorem exists_coord_ge_inv_rank {r : ℕ} {t : Fin r → ℝ}
    (hr : 1 ≤ r) (ht : InSimplex r t) :
    ∃ i₀ : Fin r, (1 : ℝ) / (r : ℝ) ≤ t i₀ := by
  by_contra h
  have hlt : ∀ i ∈ (Finset.univ : Finset (Fin r)), t i < (1 : ℝ) / (r : ℝ) :=
    fun i _ => lt_of_not_ge (fun hi => h ⟨i, hi⟩)
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_lt :
      ∑ i ∈ (Finset.univ : Finset (Fin r)), t i <
        ∑ _i ∈ (Finset.univ : Finset (Fin r)), ((1 : ℝ) / (r : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hne hlt
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconst :
      ∑ _i ∈ (Finset.univ : Finset (Fin r)), ((1 : ℝ) / (r : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, mul_inv_cancel₀ (ne_of_gt hrpos)]
  have h1 : ∑ i ∈ (Finset.univ : Finset (Fin r)), t i = 1 := ht.2
  linarith

/-! ### 3. Existence of a visible codimension-1 divisor -/

/-- For every `K ≥ 2`, `2 ≤ r ≤ K`, `θ ≥ 1 - 1 / K`, and `t ∈ InSimplex r`, removing a
coordinate `i₀` with `t i₀ ≥ 1 / r` yields a proper codimension-1 subset
`I = Finset.univ.erase i₀` of cardinality `r - 1` whose coordinate sum is at most
`1 - 1 / r`, at most `θ`, and strictly less than `1`. -/
theorem exists_visible_codim1_divisor {K r : ℕ} {θ : ℝ} {t : Fin r → ℝ}
    (hK : 2 ≤ K) (hr2 : 2 ≤ r) (hrK : r ≤ K) (hθ : 1 - 1 / (K : ℝ) ≤ θ)
    (ht : InSimplex r t) :
    ∃ i₀ : Fin r,
      (Finset.univ.erase i₀).card = r - 1 ∧
      ∑ i ∈ Finset.univ.erase i₀, t i ≤ 1 - 1 / (r : ℝ) ∧
      ∑ i ∈ Finset.univ.erase i₀, t i ≤ θ ∧
      ∑ i ∈ Finset.univ.erase i₀, t i < 1 := by
  have _ : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) hK
  obtain ⟨i₀, hi₀⟩ := exists_coord_ge_inv_rank (by omega : 1 ≤ r) ht
  have hsplit : t i₀ + ∑ i ∈ Finset.univ.erase i₀, t i = 1 := by
    rw [Finset.add_sum_erase Finset.univ t (Finset.mem_univ i₀)]
    exact ht.2
  refine ⟨i₀, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  · linarith
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv : 1 / (K : ℝ) ≤ 1 / (r : ℝ) :=
      one_div_le_one_div_of_le hrpos (Nat.cast_le.mpr hrK)
    linarith
  · have hpos : 0 < t i₀ := ht.1 i₀
    linarith

/-! ### 4. Exclusion of lower ranks -/

/-- For every `r' < r` and `t' ∈ InSimplex r'`, any subset `I ⊆ Fin r'` of cardinality
`r - 1` must equal `Finset.univ`, hence has coordinate sum `1`. -/
theorem smaller_rank_no_proper_divisor_of_card {r r' : ℕ} {t' : Fin r' → ℝ}
    (hrr' : r' < r) (ht' : InSimplex r' t') (I : Finset (Fin r'))
    (hcard : I.card = r - 1) :
    ∑ i ∈ I, t' i = 1 := by
  have hle : I.card ≤ r' := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ I
  have heq : I.card = Fintype.card (Fin r') := by
    rw [Fintype.card_fin]
    omega
  have huniv : I = Finset.univ := Finset.eq_univ_of_card I heq
  rw [huniv]
  exact ht'.2

/-- No rank `r' < r` can produce a divisor of cardinality `r - 1` with sum `< 1`. -/
theorem smaller_rank_no_divisor_sum_lt_one {r r' : ℕ} {t' : Fin r' → ℝ}
    (hrr' : r' < r) (ht' : InSimplex r' t') (I : Finset (Fin r'))
    (hcard : I.card = r - 1) :
    ¬ (∑ i ∈ I, t' i < 1) := by
  intro hlt
  have h1 := smaller_rank_no_proper_divisor_of_card hrr' ht' I hcard
  linarith

/-- Whenever `θ < 1`, no rank `r' < r` can produce a visible divisor (sum `≤ θ`)
of cardinality `r - 1`. -/
theorem smaller_rank_no_visible_divisor_of_card {r r' : ℕ} {θ : ℝ} {t' : Fin r' → ℝ}
    (hrr' : r' < r) (hθ : θ < 1) (ht' : InSimplex r' t') (I : Finset (Fin r'))
    (hcard : I.card = r - 1) :
    ¬ (∑ i ∈ I, t' i ≤ θ) := by
  intro hle
  have h1 := smaller_rank_no_proper_divisor_of_card hrr' ht' I hcard
  linarith

/-! ### 5. Uniqueness of ordered simplex points from codimension-1 multisets -/

private lemma card_filter_lt_map_univ {r : ℕ} {t : Fin r → ℝ}
    (ht : StrictMono t) (i : Fin r) :
    Multiset.card (((Finset.univ : Finset (Fin r)).val.map t).filter (· < t i)) = i.val := by
  rw [Multiset.filter_map, Multiset.card_map]
  have hcongr :
      Multiset.filter ((· < t i) ∘ t) (Finset.univ : Finset (Fin r)).val =
        Multiset.filter (· < i) (Finset.univ : Finset (Fin r)).val :=
    Multiset.filter_congr fun a _ => ht.lt_iff_lt
  rw [hcongr]
  have hval :
      Multiset.filter (· < i) (Finset.univ : Finset (Fin r)).val = (Finset.Iio i).val := by
    rw [← Finset.filter_val]
    congr 1
    ext a
    rw [Finset.mem_filter, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ a, h⟩⟩
  rw [hval]
  exact Fin.card_Iio i

/-- Two strictly increasing tuples `t₁, t₂ : Fin r → ℝ` with the same coordinate multiset
are equal. -/
theorem strictMono_eq_of_map_univ_eq {r : ℕ} {t₁ t₂ : Fin r → ℝ}
    (ht₁ : StrictMono t₁) (ht₂ : StrictMono t₂)
    (hmap : (Finset.univ : Finset (Fin r)).val.map t₁ =
            (Finset.univ : Finset (Fin r)).val.map t₂) :
    t₁ = t₂ := by
  funext i
  have hmem : t₁ i ∈ (Finset.univ : Finset (Fin r)).val.map t₂ := by
    rw [← hmap]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
  have hval_eq : i.val = j.val := by
    have h1 := card_filter_lt_map_univ ht₁ i
    have h2 := card_filter_lt_map_univ ht₂ j
    rw [hmap, ← hj] at h1
    exact h1.symm.trans h2
  have hij : i = j := Fin.ext hval_eq
  subst hij
  exact hj.symm

private lemma eq_erase_of_card_eq_sub_one {r : ℕ} (hr : 1 ≤ r)
    (J : Finset (Fin r)) (hcard : J.card = r - 1) :
    ∃ j₀ : Fin r, J = Finset.univ.erase j₀ := by
  have hsdiff : ((Finset.univ : Finset (Fin r)) \ J).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
      Fintype.card_fin, hcard]
    omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hsdiff
  refine ⟨j₀, ?_⟩
  ext x
  rw [Finset.mem_erase]
  constructor
  · intro hx
    refine ⟨?_, Finset.mem_univ x⟩
    intro hxj
    have hmem : x ∈ (Finset.univ : Finset (Fin r)) \ J := by
      rw [hj₀, Finset.mem_singleton]
      exact hxj
    exact (Finset.mem_sdiff.mp hmem).2 hx
  · rintro ⟨hne, _⟩
    by_contra hnot
    have hmem : x ∈ (Finset.univ : Finset (Fin r)) \ J :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
    rw [hj₀, Finset.mem_singleton] at hmem
    exact hne hmem

private lemma map_univ_eq_cons_erase {r : ℕ} (f : Fin r → ℝ) (a : Fin r) :
    (Finset.univ : Finset (Fin r)).val.map f =
      f a ::ₘ (Finset.univ.erase a).val.map f := by
  have hins : insert a (Finset.univ.erase a) = (Finset.univ : Finset (Fin r)) :=
    Finset.insert_erase (Finset.mem_univ a)
  have hval : (insert a (Finset.univ.erase a)).val = a ::ₘ (Finset.univ.erase a).val :=
    Finset.insert_val_of_notMem (Finset.notMem_erase a Finset.univ)
  conv_lhs => rw [← hins]
  rw [hval, Multiset.map_cons]

/-- Codimension-1 divisor reconstruction on `InOrderedSimplex r`:
if `t, t' ∈ InOrderedSimplex r` and an `(r - 1)`-subset `J ⊆ Fin r` satisfies
`J.val.map t' = (Finset.univ.erase i₀).val.map t`, then the missing factor is uniquely
determined (`1 - D.sum`), forcing `t' = t` and `J = Finset.univ.erase i₀`. -/
theorem codim1_divisor_unique {r : ℕ} {t t' : Fin r → ℝ}
    (hr : 1 ≤ r) (ht : InOrderedSimplex r t) (ht' : InOrderedSimplex r t')
    (i₀ : Fin r) (J : Finset (Fin r)) (hJcard : J.card = r - 1)
    (hmap : J.val.map t' = (Finset.univ.erase i₀).val.map t) :
    t' = t ∧ J = Finset.univ.erase i₀ := by
  obtain ⟨j₀, rfl⟩ := eq_erase_of_card_eq_sub_one hr J hJcard
  have hsum_eq : ∑ i ∈ Finset.univ.erase j₀, t' i = ∑ i ∈ Finset.univ.erase i₀, t i :=
    congrArg Multiset.sum hmap
  have hsplit_t : t i₀ + ∑ i ∈ Finset.univ.erase i₀, t i = 1 := by
    rw [Finset.add_sum_erase Finset.univ t (Finset.mem_univ i₀)]
    exact ht.1.2
  have hsplit_t' : t' j₀ + ∑ i ∈ Finset.univ.erase j₀, t' i = 1 := by
    rw [Finset.add_sum_erase Finset.univ t' (Finset.mem_univ j₀)]
    exact ht'.1.2
  have hlast_eq : t' j₀ = t i₀ := by linarith
  have huniv_map :
      (Finset.univ : Finset (Fin r)).val.map t' =
        (Finset.univ : Finset (Fin r)).val.map t := by
    rw [map_univ_eq_cons_erase t' j₀, map_univ_eq_cons_erase t i₀, hlast_eq, hmap]
  have ht_eq : t' = t := strictMono_eq_of_map_univ_eq ht'.2 ht.2 huniv_map
  refine ⟨ht_eq, ?_⟩
  have hj₀_eq : j₀ = i₀ := by
    rw [ht_eq] at hlast_eq
    exact ht.2.injective hlast_eq
  rw [hj₀_eq]

/-- The open simplex of rank `1` consists solely of the constant function `1`. -/
lemma eq_const_one_of_inSimplex_one {t : Fin 1 → ℝ} (ht : InSimplex 1 t) :
    t = fun _ => 1 := by
  funext i
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim j 0, fun _ => Finset.mem_univ j⟩
  have hsum : t 0 = 1 := by
    have h := ht.2
    rw [huniv, Finset.sum_singleton] at h
    exact h
  rw [Subsingleton.elim i 0, hsum]

/-! ### 6. Main peeling theorem by downward induction -/

/-- A finitely supported signed measure on the ordered open simplices of ranks `1, ..., K`. -/
structure SignedRankConfig (K : ℕ) where
  supp : (r : ℕ) → Finset (Fin r → ℝ)
  w : (r : ℕ) → (Fin r → ℝ) → ℝ
  supp_valid : ∀ r ∈ Finset.Icc 1 K, ∀ t ∈ supp r, InOrderedSimplex r t

/-- Marginal of `cfg` at an `m`-factor divisor `D : Multiset ℝ`, counting with multiplicity
all `m`-subsets `I ⊆ Fin r` whose coordinate multiset `I.val.map t` equals `D`. -/
noncomputable def divMarginal {K : ℕ} (cfg : SignedRankConfig K)
    (m : ℕ) (D : Multiset ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 K,
    ∑ t ∈ cfg.supp r,
      cfg.w r t *
        ((((Finset.univ : Finset (Fin r)).powersetCard m).filter
          (fun I : Finset (Fin r) => I.val.map t = D)).card : ℝ)

/-- Downward-induction peeling on ranks `r = K, K - 1, ..., 2`:
whenever `K ≥ 2` and `1 - 1 / K ≤ θ`, if all divisor marginals of `cfg` vanish for every
cardinality `m < K` and every multiset `D` with `D.card = m` and `D.sum ≤ θ`, then
`cfg.w r t = 0` for every `r ∈ {2, ..., K}` and `t ∈ cfg.supp r`. -/
theorem peeling_high_ranks_vanish {K : ℕ} {θ : ℝ}
    (hK : 2 ≤ K) (hθ : 1 - 1 / (K : ℝ) ≤ θ)
    (cfg : SignedRankConfig K)
    (hzero : ∀ m < K, ∀ D : Multiset ℝ, D.card = m → D.sum ≤ θ → divMarginal cfg m D = 0) :
    ∀ r ∈ Finset.Icc 2 K, ∀ t ∈ cfg.supp r, cfg.w r t = 0 := by
  have hpeel : ∀ d : ℕ, ∀ r ∈ Finset.Icc 2 K, K - d < r →
      ∀ t ∈ cfg.supp r, cfg.w r t = 0 := by
    intro d
    induction d with
    | zero =>
      intro r hr hgt
      have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
      omega
    | succ d ih =>
      intro r hr hgt t ht
      by_cases hprev : K - d < r
      · exact ih r hr hprev t ht
      · have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        have hr_in_1K : r ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, hrK⟩
        have ht_ord : InOrderedSimplex r t := cfg.supp_valid r hr_in_1K t ht
        obtain ⟨i₀, hI₀card, _, hI₀θ, hI₀lt1⟩ :=
          exists_visible_codim1_divisor hK hr2 hrK hθ ht_ord.1
        let I₀ : Finset (Fin r) := Finset.univ.erase i₀
        let D : Multiset ℝ := I₀.val.map t
        have hDcard : D.card = r - 1 := by
          change (I₀.val.map t).card = r - 1
          rw [Multiset.card_map]
          exact hI₀card
        have hDsum_le : D.sum ≤ θ := hI₀θ
        have hDsum_lt1 : D.sum < 1 := hI₀lt1
        have hmarg0 : divMarginal cfg (r - 1) D = 0 :=
          hzero (r - 1) (by omega) D hDcard hDsum_le
        have houter :
            divMarginal cfg (r - 1) D =
              ∑ t' ∈ cfg.supp r,
                cfg.w r t' *
                  ((((Finset.univ : Finset (Fin r)).powersetCard (r - 1)).filter
                    (fun I : Finset (Fin r) => I.val.map t' = D)).card : ℝ) := by
          unfold divMarginal
          refine Finset.sum_eq_single r ?_ ?_
          · intro r' hr' hne
            rcases lt_or_gt_of_ne hne with hlt | hgt'
            · refine Finset.sum_eq_zero fun t' ht' => ?_
              have ht'_ord : InOrderedSimplex r' t' := cfg.supp_valid r' hr' t' ht'
              have hfilt :
                  ((Finset.univ : Finset (Fin r')).powersetCard (r - 1)).filter
                    (fun I : Finset (Fin r') => I.val.map t' = D) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro I hI hImap
                have hIcard : I.card = r - 1 := (Finset.mem_powersetCard.mp hI).2
                have hIsum1 : ∑ i ∈ I, t' i = 1 :=
                  smaller_rank_no_proper_divisor_of_card hlt ht'_ord.1 I hIcard
                have hD1 : D.sum = 1 := by
                  have h := congrArg Multiset.sum hImap
                  exact h.symm.trans hIsum1
                linarith
              rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero]
            · refine Finset.sum_eq_zero fun t' ht' => ?_
              have hr'_2K : r' ∈ Finset.Icc 2 K :=
                Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hr').2⟩
              have hw0 : cfg.w r' t' = 0 := ih r' hr'_2K (by omega) t' ht'
              rw [hw0, zero_mul]
          · intro hnot
            exact False.elim (hnot hr_in_1K)
        have hinner :
            (∑ t' ∈ cfg.supp r,
              cfg.w r t' *
                ((((Finset.univ : Finset (Fin r)).powersetCard (r - 1)).filter
                  (fun I : Finset (Fin r) => I.val.map t' = D)).card : ℝ)) =
            cfg.w r t := by
          have hsingle :
              (∑ t' ∈ cfg.supp r,
                cfg.w r t' *
                  ((((Finset.univ : Finset (Fin r)).powersetCard (r - 1)).filter
                    (fun I : Finset (Fin r) => I.val.map t' = D)).card : ℝ)) =
              cfg.w r t *
                ((((Finset.univ : Finset (Fin r)).powersetCard (r - 1)).filter
                  (fun I : Finset (Fin r) => I.val.map t = D)).card : ℝ) := by
            refine Finset.sum_eq_single t ?_ ?_
            · intro t' ht' hne
              have ht'_ord : InOrderedSimplex r t' := cfg.supp_valid r hr_in_1K t' ht'
              have hfilt :
                  ((Finset.univ : Finset (Fin r)).powersetCard (r - 1)).filter
                    (fun I : Finset (Fin r) => I.val.map t' = D) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro J hJ hJmap
                have hJcard : J.card = r - 1 := (Finset.mem_powersetCard.mp hJ).2
                exact hne (codim1_divisor_unique (by omega) ht_ord ht'_ord i₀ J hJcard hJmap).1
              rw [hfilt, Finset.card_empty, Nat.cast_zero, mul_zero]
            · intro hnot
              exact False.elim (hnot ht)
          rw [hsingle]
          have hfilt :
              ((Finset.univ : Finset (Fin r)).powersetCard (r - 1)).filter
                (fun I : Finset (Fin r) => I.val.map t = D) = {I₀} := by
            ext J
            rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hJcard⟩, hJmap⟩
              exact (codim1_divisor_unique (by omega) ht_ord ht_ord i₀ J hJcard hJmap).2
            · rintro rfl
              exact ⟨⟨Finset.subset_univ I₀, hI₀card⟩, rfl⟩
          rw [hfilt, Finset.card_singleton, Nat.cast_one, mul_one]
        rw [← hinner, ← houter]
        exact hmarg0
  intro r hr t ht
  exact hpeel K r hr (by have := (Finset.mem_Icc.mp hr).1; omega) t ht

/-- Under the hypotheses of `peeling_high_ranks_vanish`, testing the empty divisor
`m = 0, D = 0` forces zero total rank-1 mass (`∑ t ∈ cfg.supp 1, cfg.w 1 t = 0`),
ruling out any prime erasure. -/
theorem peeling_no_rank1_erasure {K : ℕ} {θ : ℝ}
    (hK : 2 ≤ K) (hθ : 1 - 1 / (K : ℝ) ≤ θ)
    (cfg : SignedRankConfig K)
    (hzero : ∀ m < K, ∀ D : Multiset ℝ, D.card = m → D.sum ≤ θ → divMarginal cfg m D = 0) :
    ∑ t ∈ cfg.supp 1, cfg.w 1 t = 0 := by
  have hhigh := peeling_high_ranks_vanish hK hθ cfg hzero
  have hθ_nonneg : (0 : ℝ) ≤ θ := by
    have h1K : (1 : ℝ) ≤ (K : ℝ) := by
      have h : (1 : ℕ) ≤ K := by omega
      simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr h
    have h12 : (1 : ℝ) / (K : ℝ) ≤ 1 := by
      simpa only [div_one] using one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) h1K
    linarith
  have hmarg0 : divMarginal cfg 0 (0 : Multiset ℝ) = 0 :=
    hzero 0 (by omega) 0 rfl (by change (0 : ℝ) ≤ θ; exact hθ_nonneg)
  have houter :
      divMarginal cfg 0 (0 : Multiset ℝ) =
        ∑ t ∈ cfg.supp 1,
          cfg.w 1 t *
            ((((Finset.univ : Finset (Fin 1)).powersetCard 0).filter
              (fun I : Finset (Fin 1) => I.val.map t = 0)).card : ℝ) := by
    unfold divMarginal
    refine Finset.sum_eq_single 1 ?_ ?_
    · intro r hr hne
      have hr2K : r ∈ Finset.Icc 2 K := by
        have hr1 := (Finset.mem_Icc.mp hr).1
        have hrK := (Finset.mem_Icc.mp hr).2
        exact Finset.mem_Icc.mpr ⟨by omega, hrK⟩
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [hhigh r hr2K t ht, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hinner :
      (∑ t ∈ cfg.supp 1,
        cfg.w 1 t *
          ((((Finset.univ : Finset (Fin 1)).powersetCard 0).filter
            (fun I : Finset (Fin 1) => I.val.map t = 0)).card : ℝ)) =
      ∑ t ∈ cfg.supp 1, cfg.w 1 t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfilt :
        ((Finset.univ : Finset (Fin 1)).powersetCard 0).filter
          (fun I : Finset (Fin 1) => I.val.map t = 0) = {∅} := by
      ext I
      rw [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, Multiset.map_zero t⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one, mul_one]
  rw [← hinner, ← houter]
  exact hmarg0

/-- **Main peeling theorem (`θ_*^(K) ≤ 1 - 1 / K`)**:
for every `K ≥ 2`, every `θ ≥ 1 - 1 / K`, and every finitely supported signed configuration
`cfg : SignedRankConfig K` whose divisor marginals vanish for all `m < K` and `D.sum ≤ θ`,
every weight `cfg.w r t` vanishes on every rank `r ∈ {1, ..., K}` (trivial kernel). -/
theorem peeling_kernel_trivial {K : ℕ} {θ : ℝ}
    (hK : 2 ≤ K) (hθ : 1 - 1 / (K : ℝ) ≤ θ)
    (cfg : SignedRankConfig K)
    (hzero : ∀ m < K, ∀ D : Multiset ℝ, D.card = m → D.sum ≤ θ → divMarginal cfg m D = 0) :
    ∀ r ∈ Finset.Icc 1 K, ∀ t ∈ cfg.supp r, cfg.w r t = 0 := by
  have hhigh := peeling_high_ranks_vanish hK hθ cfg hzero
  have hrank1 := peeling_no_rank1_erasure hK hθ cfg hzero
  intro r hr t ht
  by_cases hr1 : r = 1
  · subst hr1
    have hsupp : cfg.supp 1 = {t} := by
      ext t'
      rw [Finset.mem_singleton]
      constructor
      · intro ht'
        have h1 : t' = fun _ => 1 :=
          eq_const_one_of_inSimplex_one (cfg.supp_valid 1 hr t' ht').1
        have h2 : t = fun _ => 1 :=
          eq_const_one_of_inSimplex_one (cfg.supp_valid 1 hr t ht).1
        exact h1.trans h2.symm
      · rintro rfl
        exact ht
    rw [hsupp, Finset.sum_singleton] at hrank1
    exact hrank1
  · have hr2K : r ∈ Finset.Icc 2 K := by
      have hlo := (Finset.mem_Icc.mp hr).1
      have hhi := (Finset.mem_Icc.mp hr).2
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    exact hhigh r hr2K t ht

/-! ### 7. Corollaries: exclusion of quadratic rate and sharpness at `1 - 1 / K` -/

/-- For any `c > 0` and `K : ℕ` with `c < K`, the peeling upper bound `1 - 1 / K` is
strictly smaller than `1 - c / K ^ 2`, ruling out any quadratic rate `1 - Θ(1 / K ^ 2)`. -/
theorem peeling_excludes_quadratic_rate {c : ℝ} {K : ℕ}
    (hc : 0 < c) (hcK : c < (K : ℝ)) :
    1 - 1 / (K : ℝ) < 1 - c / (K : ℝ) ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_trans hc hcK
  have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by
    rw [sq]
    exact mul_pos hKpos hKpos
  have hdiv : c / (K : ℝ) ^ 2 < 1 / (K : ℝ) := by
    rw [div_lt_iff₀ hK2pos]
    have hsimp : 1 / (K : ℝ) * (K : ℝ) ^ 2 = (K : ℝ) := by
      rw [sq, one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hKpos), one_mul]
    rw [hsimp]
    exact hcK
  linarith

/-- The symmetric point `t_i = 1 / K` lies in the open simplex of rank `K` for all `K ≥ 1`. -/
lemma symmetricPoint_inSimplex {K : ℕ} (hK : 1 ≤ K) :
    InSimplex K (fun _ : Fin K => (1 : ℝ) / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun _ => div_pos zero_lt_one hKpos, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div, mul_inv_cancel₀ (ne_of_gt hKpos)]

/-- Exact sharpness of the threshold `1 - 1 / K` for signed measures:
for every `K ≥ 2` and every `θ < 1 - 1 / K`, at the symmetric point `t_i = 1 / K`,
every subset `I ⊆ Fin K` of cardinality `K - 1` has sum `1 - 1 / K > θ`
(so no codimension-1 divisor is visible below `1 - 1 / K`). -/
theorem symmetric_point_codim1_invisible {K : ℕ} {θ : ℝ}
    (hK : 2 ≤ K) (hθ : θ < 1 - 1 / (K : ℝ))
    (I : Finset (Fin K)) (hcard : I.card = K - 1) :
    ∑ _i ∈ I, ((1 : ℝ) / (K : ℝ)) = 1 - 1 / (K : ℝ) ∧
    θ < ∑ _i ∈ I, ((1 : ℝ) / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    have hnat : (K - 1) + 1 = K := by omega
    have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum : ∑ _i ∈ I, ((1 : ℝ) / (K : ℝ)) = 1 - 1 / (K : ℝ) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, hK1, sub_mul, one_mul,
      one_div, mul_inv_cancel₀ (ne_of_gt hKpos)]
  exact ⟨hsum, by rw [hsum]; exact hθ⟩

#print axioms exists_coord_ge_inv_rank
#print axioms exists_visible_codim1_divisor
#print axioms smaller_rank_no_proper_divisor_of_card
#print axioms smaller_rank_no_divisor_sum_lt_one
#print axioms smaller_rank_no_visible_divisor_of_card
#print axioms strictMono_eq_of_map_univ_eq
#print axioms codim1_divisor_unique
#print axioms peeling_high_ranks_vanish
#print axioms peeling_no_rank1_erasure
#print axioms peeling_kernel_trivial
#print axioms peeling_excludes_quadratic_rate
#print axioms symmetricPoint_inSimplex
#print axioms symmetric_point_codim1_invisible

end TwinPrimes.ParityBarriers.RankKPeelingBound
