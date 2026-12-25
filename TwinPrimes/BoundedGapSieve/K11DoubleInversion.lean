import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Exact double-inversion vanishing of the phase-weighted symbol `H_j(t)`

Formalizes the two-level inclusion–exclusion / Möbius inversion for the K=11 phase-weighted kernel
for a completely multiplicative phase homomorphism `z : ℕ →* R` into a commutative
ring `R` (e.g. `z_d = exp(-i π j log_X d)` in `ℂ`):

1. `gIdx_eq` and `g_primeFactors`: exact closed form
   `g(F_d; n) = μ(d) * (z d - 1 + z (d * n)) - z n * V_2(d)`.
2. `GIdx_eq_zero_of_complement_le` and `G_eq_zero_of_complement_le`:
   if a leaf has complement product `≤ A` while the total product exceeds `A^2`,
   then `G(F) = 0`.
3. `H_eq_zero_of_rp_le`: `H_j(r * p * q) = 0` when `r * p ≤ A`.
4. `H_eq_zero_of_r_le`: `H_j(r * p * q) = 0` when `r ≤ B` and `A < r * p`.

Scope: exact algebraic and combinatorial identities; analytic Fourier and
large-sieve error bounds are external.

@domain BoundedGapSieve
@role double-inversion-vanishing
@status proved
@requires none
@provides gIdx_eq, GIdx_eq_zero_of_complement_le, G_eq_zero_of_complement_le, H_eq_zero_of_rp_le, g_primeFactors, H_eq_zero_of_r_le
@combines-with K11MobiusVanishing, K11ProjectionCauchy, K11ClippingMargin
-/

namespace TwinPrimes.BoundedGapSieve.K11DoubleInversion

open scoped BigOperators
open ArithmeticFunction

section PhaseOperators

variable {R : Type*} [CommRing R]

/-- Leaf product `P_0(F)` forced to `0` when `F.card ≤ 1`. -/
def P₀ (z : ℕ →* R) (F : Multiset ℕ) : R :=
  if F.card ≤ 1 then 0 else (F.map (fun a => 1 - z a)).prod

/-- Indexed inner inversion `g(U; n)` on a subset `U` of an indexed leaf family `F`. -/
def gIdx (z : ℕ →* R) {k : ℕ} (F : Fin k → ℕ) (U : Finset (Fin k)) (n : ℕ) : R :=
  ∑ V ∈ U.powerset, (-1 : R) ^ V.card *
    P₀ z (((U \ V).val.map F) + {n * ∏ i ∈ V, F i})

/-- List form of `g(U; n)`. -/
def g (z : ℕ →* R) (U : List ℕ) (n : ℕ) : R :=
  gIdx z (fun i : Fin U.length => U[i]) Finset.univ n

/-- Indexed first-inversion symbol `G_A(F)`. -/
def GIdx (z : ℕ →* R) (A : ℕ) {k : ℕ} (F : Fin k → ℕ) : R :=
  P₀ z (Finset.univ.val.map F) -
    ∑ U ∈ Finset.univ.powerset.filter (fun U => (∏ i ∈ U, F i) ≤ A),
      gIdx z F U (∏ i ∈ Finset.univ \ U, F i)

/-- List form of `G_A(F)`. -/
def G (z : ℕ →* R) (A : ℕ) (F : List ℕ) : R :=
  GIdx z A (fun i : Fin F.length => F[i])

/-- Phase product `V_l(d) = ∏_{p ∣ d} (1 - l * z_p)`. -/
def V (l : R) (z : ℕ →* R) (d : ℕ) : R :=
  ∏ p ∈ d.primeFactors, (1 - l * z p)

/-- Second-inversion kernel `Φ(e; a, b')`. -/
def Phi (z : ℕ →* R) (A e a b' : ℕ) : R :=
  ∑ f ∈ e.divisors, ∑ u ∈ (e / f).divisors,
    (moebius u : R) * (moebius (e / (f * u)) : R) *
      G z A (f.primeFactors.sort (· ≤ ·) ++ [u * a, (e / (f * u)) * b'])

/-- Filtered phase symbol `H_j(t)` on `t`. -/
def H (z : ℕ →* R) (A B t : ℕ) : R :=
  G z A (t.primeFactors.sort (· ≤ ·)) -
    ∑ e ∈ t.divisors.filter (· ≤ B),
      ∑ p ∈ ((t / e).divisors ×ˢ (t / e).divisors).filter
        (fun p => B < p.1 ∧ p.1 < p.2 ∧ p.1 * p.2 = t / e),
        Phi z A e p.1 p.2

private lemma prod_one_sub_add {α : Type*} [DecidableEq α] (U : Finset α) (a b : α → R) :
    ∑ V ∈ U.powerset, (-1 : R) ^ V.card *
      ((∏ i ∈ U \ V, a i) * ∏ i ∈ V, b i) =
    ∏ i ∈ U, (a i - b i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [Finset.prod_insert hx, Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ V ∈ U.powerset, (-1 : R) ^ V.card *
          ((∏ i ∈ insert x U \ V, a i) * ∏ i ∈ V, b i) =
          a x * ∏ i ∈ U, (a i - b i) := by
        rw [← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun V hV => ?_
        have hxV : x ∉ V := fun h => hx (Finset.mem_powerset.mp hV h)
        have hdiff : insert x U \ V = insert x (U \ V) := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hy1 | hy1, hy2⟩
            · exact Or.inl hy1
            · exact Or.inr ⟨hy1, hy2⟩
          · rintro (hy1 | ⟨hy1, hy2⟩)
            · exact ⟨Or.inl hy1, hy1 ▸ hxV⟩
            · exact ⟨Or.inr hy1, hy2⟩
        have hxUV : x ∉ U \ V := fun h => hx (Finset.mem_sdiff.mp h).1
        rw [hdiff, Finset.prod_insert hxUV]
        ring
      have h2 : ∑ V ∈ U.powerset.image (insert x), (-1 : R) ^ V.card *
          ((∏ i ∈ insert x U \ V, a i) * ∏ i ∈ V, b i) =
          - b x * ∏ i ∈ U, (a i - b i) := by
        rw [Finset.sum_image]
        · rw [← ih, Finset.mul_sum]
          refine Finset.sum_congr rfl fun V hV => ?_
          have hxV : x ∉ V := fun h => hx (Finset.mem_powerset.mp hV h)
          have hdiff : insert x U \ insert x V = U \ V := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hy1 | heq, hy2⟩
              · exfalso; exact hy2 (Or.inl hy1)
              · exact ⟨heq, fun h => hy2 (Or.inr h)⟩
            · rintro ⟨hy1, hy2⟩
              refine ⟨Or.inr hy1, fun h => ?_⟩
              rcases h with heq | h
              · exact hx (heq ▸ hy1)
              · exact hy2 h
          rw [hdiff, Finset.card_insert_of_notMem hxV, Finset.prod_insert hxV, pow_succ']
          ring
        · intro V₁ hV₁ V₂ hV₂ heq
          have hx1 : x ∉ V₁ := fun h => hx (Finset.mem_powerset.mp hV₁ h)
          have hx2 : x ∉ V₂ := fun h => hx (Finset.mem_powerset.mp hV₂ h)
          ext y
          have hy := congrArg (y ∈ ·) heq
          simp only [Finset.mem_insert] at hy
          by_cases hyx : y = x
          · subst hyx; exact iff_of_false hx1 hx2
          · simpa [hyx] using hy
      rw [h1, h2]
      ring
    · rw [Finset.disjoint_left]
      intro V hV1 hV2
      rw [Finset.mem_image] at hV2
      rcases hV2 with ⟨W, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hV1 (Finset.mem_insert_self x W))

/-- Exact closed form for `gIdx z F U n`. -/
theorem gIdx_eq (z : ℕ →* R) {k : ℕ} (F : Fin k → ℕ) (U : Finset (Fin k)) (n : ℕ) :
    gIdx z F U n =
      (-1 : R) ^ U.card * (z (∏ i ∈ U, F i) - 1 + z (n * ∏ i ∈ U, F i)) -
        z n * ∏ i ∈ U, (1 - 2 * z (F i)) := by
  unfold gIdx P₀
  have hsplit : ∀ V ∈ U.powerset,
      (-1 : R) ^ V.card *
        (if (((U \ V).val.map F) + {n * ∏ i ∈ V, F i}).card ≤ 1 then (0 : R)
         else ((((U \ V).val.map F) + {n * ∏ i ∈ V, F i}).map (fun a => 1 - z a)).prod) =
      (-1 : R) ^ V.card * ((∏ i ∈ U \ V, (1 - z (F i))) * (1 - z n * ∏ i ∈ V, z (F i))) -
        (if V = U then (-1 : R) ^ U.card * (1 - z n * ∏ i ∈ U, z (F i)) else 0) := by
    intro V hV
    have hVU : V ⊆ U := Finset.mem_powerset.mp hV
    have hcard : (((U \ V).val.map F) + {n * ∏ i ∈ V, F i}).card = (U \ V).card + 1 := by
      rw [Multiset.card_add, Multiset.card_singleton, Multiset.card_map]
      rfl
    have hprod_map :
        ((((U \ V).val.map F) + {n * ∏ i ∈ V, F i}).map (fun a => 1 - z a)).prod =
        (∏ i ∈ U \ V, (1 - z (F i))) * (1 - z n * ∏ i ∈ V, z (F i)) := by
      rw [Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton,
        Multiset.map_map, Function.comp_def, map_mul, map_prod]
      rfl
    have hle1 : (U \ V).card + 1 ≤ 1 ↔ V = U := by
      rw [Nat.add_le_add_iff_right, Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm hVU h, fun h => h ▸ Finset.Subset.refl U⟩
    rw [hcard]
    by_cases hVU_eq : V = U
    · simp [hVU_eq]
    · have hc : ¬ ((U \ V).card + 1 ≤ 1) := fun h => hVU_eq (hle1.mp h)
      simp only [hc, ↓reduceIte, hVU_eq, sub_zero]
      rw [hprod_map]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hU_mem : U ∈ U.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl U)
  simp only [hU_mem, ↓reduceIte]
  have hmain : (∑ V ∈ U.powerset, (-1 : R) ^ V.card *
      ((∏ i ∈ U \ V, (1 - z (F i))) * (1 - z n * ∏ i ∈ V, z (F i)))) =
      (∑ V ∈ U.powerset, (-1 : R) ^ V.card * ((∏ i ∈ U \ V, (1 - z (F i))) * ∏ _i ∈ V, (1 : R))) -
      z n * (∑ V ∈ U.powerset, (-1 : R) ^ V.card *
        ((∏ i ∈ U \ V, (1 - z (F i))) * ∏ i ∈ V, z (F i))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    ring
  rw [hmain, prod_one_sub_add, prod_one_sub_add]
  have h1 : ∏ i ∈ U, ((1 - z (F i)) - 1) = (-1 : R) ^ U.card * z (∏ i ∈ U, F i) := by
    have hsub : ∀ i ∈ U, (1 - z (F i)) - 1 = (-1 : R) * z (F i) := fun i _ => by ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  have h2 : ∏ i ∈ U, ((1 - z (F i)) - z (F i)) = ∏ i ∈ U, (1 - 2 * z (F i)) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [h1, h2, map_mul, map_prod]
  ring

/-- Invariance of `GIdx` under an index equivalence `σ`. -/
lemma GIdx_equiv (z : ℕ →* R) (A : ℕ) {k₁ k₂ : ℕ} (σ : Fin k₁ ≃ Fin k₂)
    (F₁ : Fin k₁ → ℕ) (F₂ : Fin k₂ → ℕ) (hF : ∀ i, F₂ (σ i) = F₁ i) :
    GIdx z A F₁ = GIdx z A F₂ := by
  unfold GIdx
  have hP : P₀ z (Finset.univ.val.map F₁) = P₀ z (Finset.univ.val.map F₂) := by
    congr 1
    have hmap : Finset.univ.val.map F₁ = (Finset.univ.val.map σ).map F₂ := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => (hF i).symm
    rw [hmap]
    congr 1
    exact congrArg Finset.val (Finset.map_univ_equiv σ)
  have hsum :
      ∑ U ∈ Finset.univ.powerset.filter (fun U => (∏ i ∈ U, F₁ i) ≤ A),
        gIdx z F₁ U (∏ i ∈ Finset.univ \ U, F₁ i) =
      ∑ U ∈ Finset.univ.powerset.filter (fun U => (∏ i ∈ U, F₂ i) ≤ A),
        gIdx z F₂ U (∏ i ∈ Finset.univ \ U, F₂ i) := by
    refine Finset.sum_bij (fun U _ => U.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_filter] at hU ⊢
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rw [Finset.prod_map]
      simpa [hF] using hU.2
    · intro U₁ _ U₂ _ heq
      ext i
      have := congrArg (σ i ∈ ·) heq
      simpa using this
    · intro U₂ hU₂
      rw [Finset.mem_filter] at hU₂
      refine ⟨U₂.map σ.symm.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        rw [Finset.prod_map]
        have hprod : ∏ i ∈ U₂, F₁ (σ.symm i) = ∏ i ∈ U₂, F₂ i :=
          Finset.prod_congr rfl fun i _ => by rw [← hF (σ.symm i), σ.apply_symm_apply]
        simpa [hprod] using hU₂.2
      · ext j
        simp
    · intro U _
      rw [gIdx_eq, gIdx_eq]
      have hcard : (U.map σ.toEmbedding).card = U.card := Finset.card_map _
      have hprodU : ∏ i ∈ U.map σ.toEmbedding, F₂ i = ∏ i ∈ U, F₁ i := by
        rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun i _ => hF i
      have hprod_compl : ∏ i ∈ Finset.univ \ U.map σ.toEmbedding, F₂ i =
          ∏ i ∈ Finset.univ \ U, F₁ i := by
        refine Finset.prod_bij (fun i _ => σ.symm i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_sdiff] at hi ⊢
          refine ⟨Finset.mem_univ _, fun h => hi.2 ?_⟩
          rw [Finset.mem_map]
          exact ⟨σ.symm i, h, σ.apply_symm_apply i⟩
        · intro i₁ _ i₂ _ h
          exact σ.symm.injective h
        · intro j hj
          rw [Finset.mem_sdiff] at hj
          refine ⟨σ j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩, σ.symm_apply_apply j⟩
          rw [Finset.mem_map] at h
          rcases h with ⟨k, hk, hkj⟩
          exact hj.2 ((σ.injective hkj) ▸ hk)
        · intro i _
          rw [← hF (σ.symm i), σ.apply_symm_apply]
      have hprodV : ∏ i ∈ U.map σ.toEmbedding, (1 - 2 * z (F₂ i)) =
          ∏ i ∈ U, (1 - 2 * z (F₁ i)) := by
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact congrArg (fun x => 1 - 2 * z x) (hF i)
      rw [hcard, hprodU, hprod_compl, hprodV]
  rw [hP, hsum]

private lemma perm_exists_equiv {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₂[σ i] = L₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨{
      toFun := fun i => Fin.cases 0 (fun j => (σ j).succ) i
      invFun := fun i => Fin.cases 0 (fun j => (σ.symm j).succ) i
      left_inv := fun i => by
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun i => by
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
    }, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; exact hσ j
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => ?_) i') i
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have hne0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
      have hne1 : j.succ.succ ≠ 1 := by
        intro h1
        have h2 := congrArg Fin.val h1
        simp at h2
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | trans _ _ ih1 ih2 =>
    obtain ⟨σ₁, hσ₁⟩ := ih1
    obtain ⟨σ₂, hσ₂⟩ := ih2
    exact ⟨σ₁.trans σ₂, fun i => by simp [hσ₂, hσ₁]⟩

/-- Invariance of `G` under list permutation. -/
lemma G_perm (z : ℕ →* R) (A : ℕ) {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    G z A L₁ = G z A L₂ := by
  obtain ⟨σ, hσ⟩ := perm_exists_equiv h
  exact GIdx_equiv z A σ _ _ hσ

/-- **Complement vanishing for `GIdx`**:
if all leaves are `≥ 1`, total product exceeds `A^2`, and some leaf `i₀`
has complement product `≤ A`, then `GIdx z A F = 0`. -/
theorem GIdx_eq_zero_of_complement_le (z : ℕ →* R) (A : ℕ) {k : ℕ} (F : Fin k → ℕ)
    (hpos : ∀ i, 1 ≤ F i) (hprod : A ^ 2 < ∏ i, F i)
    (hcomp : ∃ i₀ : Fin k, (∏ i ∈ Finset.univ.erase i₀, F i) ≤ A) :
    GIdx z A F = 0 := by
  obtain ⟨i₀, hi₀⟩ := hcomp
  set Rset := Finset.univ.erase i₀
  have hFi₀ : A < F i₀ := by
    have hmul : F i₀ * ∏ i ∈ Rset, F i = ∏ i, F i :=
      Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i₀)
    by_contra hle
    have hle' : F i₀ ≤ A := not_lt.mp hle
    have : F i₀ * ∏ i ∈ Rset, F i ≤ A * A := Nat.mul_le_mul hle' hi₀
    rw [hmul, ← sq] at this
    omega
  have hfilt : Finset.univ.powerset.filter (fun U : Finset (Fin k) => (∏ i ∈ U, F i) ≤ A) =
      Rset.powerset := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨_, hUA⟩ i hiU
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
      intro heq
      subst heq
      have hdiv : F i ∣ ∏ j ∈ U, F j := Finset.dvd_prod_of_mem F hiU
      have hprod_pos : 0 < ∏ j ∈ U, F j :=
        Finset.prod_pos fun j _ => hpos j
      have hle : F i ≤ ∏ j ∈ U, F j := Nat.le_of_dvd hprod_pos hdiv
      omega
    · intro hUR
      refine ⟨Finset.subset_univ U, ?_⟩
      exact le_trans (Finset.prod_le_prod_of_subset_of_one_le' hUR fun j _ _ => hpos j) hi₀
  unfold GIdx
  rw [hfilt]
  have hsum :
      (∑ U ∈ Rset.powerset, gIdx z F U (∏ i ∈ Finset.univ \ U, F i)) =
      P₀ z (Finset.univ.val.map F) := by
    unfold gIdx
    set S_UV := Rset.powerset.sigma (fun U => U.powerset)
    set T_MV := Rset.powerset.sigma (fun M => (Rset \ M).powerset)
    have hsig :
        (∑ U ∈ Rset.powerset, ∑ V ∈ U.powerset, (-1 : R) ^ V.card *
          P₀ z (((U \ V).val.map F) + {(∏ i ∈ Finset.univ \ U, F i) * ∏ i ∈ V, F i})) =
        ∑ x ∈ S_UV, (-1 : R) ^ x.2.card *
          P₀ z (((x.1 \ x.2).val.map F) + {(∏ i ∈ Finset.univ \ x.1, F i) * ∏ i ∈ x.2, F i}) := by
      unfold S_UV
      rw [Finset.sum_sigma']
    rw [hsig]
    have hbij :
        (∑ x ∈ S_UV, (-1 : R) ^ x.2.card *
          P₀ z (((x.1 \ x.2).val.map F) + {(∏ i ∈ Finset.univ \ x.1, F i) * ∏ i ∈ x.2, F i})) =
        ∑ y ∈ T_MV, (-1 : R) ^ y.2.card *
          P₀ z ((y.1.val.map F) + {∏ i ∈ Finset.univ \ y.1, F i}) := by
      refine Finset.sum_bij (fun x _ => ⟨x.1 \ x.2, x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sigma] at hx ⊢
        have hx1 : x.1 ⊆ Rset := Finset.mem_powerset.mp hx.1
        have hx2 : x.2 ⊆ x.1 := Finset.mem_powerset.mp hx.2
        refine ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hx1), ?_⟩
        rw [Finset.mem_powerset]
        intro i hi
        exact Finset.mem_sdiff.mpr ⟨hx1 (hx2 hi), fun h => (Finset.mem_sdiff.mp h).2 hi⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_sigma] at hx₁ hx₂
        have hx12 : x₁.2 ⊆ x₁.1 := Finset.mem_powerset.mp hx₁.2
        have hx22 : x₂.2 ⊆ x₂.1 := Finset.mem_powerset.mp hx₂.2
        have hM : x₁.1 \ x₁.2 = x₂.1 \ x₂.2 := congrArg Sigma.fst heq
        have hV : x₁.2 = x₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have hU : x₁.1 = x₂.1 := by
          calc x₁.1 = (x₁.1 \ x₁.2) ∪ x₁.2 := (Finset.sdiff_union_of_subset hx12).symm
            _ = (x₂.1 \ x₂.2) ∪ x₂.2 := by rw [hM, hV]
            _ = x₂.1 := Finset.sdiff_union_of_subset hx22
        exact Sigma.ext hU (heq_of_eq hV)
      · intro y hy
        rw [Finset.mem_sigma] at hy
        have hy1 : y.1 ⊆ Rset := Finset.mem_powerset.mp hy.1
        have hy2 : y.2 ⊆ Rset \ y.1 := Finset.mem_powerset.mp hy.2
        have hdisj : Disjoint y.1 y.2 := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact (Finset.mem_sdiff.mp (hy2 hi2)).2 hi1
        refine ⟨⟨y.1 ∪ y.2, y.2⟩, Finset.mem_sigma.mpr ?_, ?_⟩
        · exact ⟨Finset.mem_powerset.mpr (Finset.union_subset hy1 (hy2.trans Finset.sdiff_subset)),
            Finset.mem_powerset.mpr Finset.subset_union_right⟩
        · have hsdiff : (y.1 ∪ y.2) \ y.2 = y.1 := Finset.union_sdiff_cancel_right hdisj
          simp [hsdiff]
      · intro x hx
        rw [Finset.mem_sigma] at hx
        have hx2 : x.2 ⊆ x.1 := Finset.mem_powerset.mp hx.2
        have hpart : Disjoint (Finset.univ \ x.1) x.2 := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact (Finset.mem_sdiff.mp hi1).2 (hx2 hi2)
        have hunion : (Finset.univ \ x.1) ∪ x.2 = Finset.univ \ (x.1 \ x.2) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.prod_union hpart, hunion]
    rw [hbij]
    have hT_sig :
        (∑ y ∈ T_MV, (-1 : R) ^ y.2.card *
          P₀ z ((y.1.val.map F) + {∏ i ∈ Finset.univ \ y.1, F i})) =
        ∑ M ∈ Rset.powerset, ∑ V ∈ (Rset \ M).powerset,
          (-1 : R) ^ V.card * P₀ z ((M.val.map F) + {∏ i ∈ Finset.univ \ M, F i}) := by
      unfold T_MV
      rw [Finset.sum_sigma']
    rw [hT_sig]
    have hM_term : ∀ M ∈ Rset.powerset,
        (∑ V ∈ (Rset \ M).powerset,
          (-1 : R) ^ V.card * P₀ z ((M.val.map F) + {∏ i ∈ Finset.univ \ M, F i})) =
        if M = Rset then P₀ z (Finset.univ.val.map F) else 0 := by
      intro M hM
      rw [← Finset.sum_mul]
      have hpow_sum : ∑ V ∈ (Rset \ M).powerset, (-1 : R) ^ V.card =
          if M = Rset then 1 else 0 := by
        have h1 : ∑ V ∈ (Rset \ M).powerset, (-1 : R) ^ V.card =
            ∏ _i ∈ Rset \ M, (1 + (-1 : R)) := by
          rw [Finset.prod_one_add]
          refine Finset.sum_congr rfl fun V _ => ?_
          rw [Finset.prod_const]
        rw [h1, Finset.prod_const]
        norm_num
        have hsub : M ⊆ Rset := Finset.mem_powerset.mp hM
        by_cases hMR : M = Rset
        · subst hMR; simp
        · have hpos_c : 0 < (Rset \ M).card := by
            rw [Finset.card_pos, Finset.sdiff_nonempty]
            intro hRM
            exact hMR (Finset.Subset.antisymm hsub hRM)
          simp [hMR, zero_pow hpos_c.ne']
      rw [hpow_sum]
      split_ifs with hMR
      · subst hMR
        rw [one_mul]
        have hcompl : Finset.univ \ Rset = {i₀} := by
          ext i
          simp [Rset]
        rw [hcompl, Finset.prod_singleton]
        congr 1
        have hval : (Finset.univ : Finset (Fin k)) = insert i₀ Rset := by
          ext i
          simp [Rset]
        have hni : i₀ ∉ Rset := Finset.notMem_erase i₀ Finset.univ
        rw [hval, Finset.insert_val_of_notMem hni, Multiset.map_cons, add_comm]
        simp
      · simp
    rw [Finset.sum_congr rfl hM_term]
    simp
  rw [hsum, sub_self]

private lemma list_prod_fin_nat : ∀ (L : List ℕ), (∏ i : Fin L.length, L[i]) = L.prod
  | [] => by simp
  | a :: l => by
    change (∏ i : Fin (l.length + 1), (a :: l)[i]) = _
    rw [Fin.prod_univ_succ, List.prod_cons, ← list_prod_fin_nat l]
    rfl

/-- List version of `GIdx_eq_zero_of_complement_le`. -/
theorem G_eq_zero_of_complement_le (z : ℕ →* R) (A : ℕ) (F : List ℕ)
    (hpos : ∀ x ∈ F, 1 ≤ x) (hprod : A ^ 2 < F.prod)
    (hcomp : ∃ i₀ : Fin F.length, (∏ i ∈ Finset.univ.erase i₀, F[i]) ≤ A) :
    G z A F = 0 := by
  unfold G
  refine GIdx_eq_zero_of_complement_le z A (fun i : Fin F.length => F[i])
    (fun i => hpos _ (List.getElem_mem i.isLt)) ?_ hcomp
  rwa [list_prod_fin_nat F]

/-- Symmetry of `Phi` in `a` and `b'`. -/
lemma Phi_comm (z : ℕ →* R) (A e a b' : ℕ) :
    Phi z A e a b' = Phi z A e b' a := by
  unfold Phi
  refine Finset.sum_congr rfl fun f hf => ?_
  by_cases he0 : e = 0
  · subst he0; simp at hf
  have hf_dvd : f ∣ e := Nat.dvd_of_mem_divisors hf
  have hf_pos : 0 < f := Nat.pos_of_mem_divisors hf
  have hq_pos : 0 < e / f := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hf_dvd) hf_pos
  refine Finset.sum_bij (fun u _ => (e / f) / u) ?_ ?_ ?_ ?_
  · intro u hu
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hu), hq_pos.ne'⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hd1 := Nat.dvd_of_mem_divisors hu₁
    have hd2 := Nat.dvd_of_mem_divisors hu₂
    have h1 : u₁ * ((e / f) / u₁) = u₂ * ((e / f) / u₂) := by
      rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
    rw [heq] at h1
    exact Nat.mul_right_cancel (Nat.div_pos (Nat.le_of_dvd hq_pos hd2)
      (Nat.pos_of_mem_divisors hu₂)) h1
  · intro v hv
    have hvd := Nat.dvd_of_mem_divisors hv
    exact ⟨(e / f) / v, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hvd, hq_pos.ne'⟩,
      Nat.div_div_self hvd hq_pos.ne'⟩
  · intro u hu
    have hu_dvd : u ∣ e / f := Nat.dvd_of_mem_divisors hu
    have hv_eq : e / (f * u) = (e / f) / u := (Nat.div_div_eq_div_mul e f u).symm
    have hv_eq2 : e / (f * ((e / f) / u)) = u := by
      rw [← Nat.div_div_eq_div_mul, Nat.div_div_self hu_dvd hq_pos.ne']
    rw [hv_eq, hv_eq2, mul_comm (moebius u : R)]
    congr 1
    refine G_perm z A ?_
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)

private lemma sort_primeFactors_prod {n : ℕ} (hn : Squarefree n) :
    (n.primeFactors.sort (· ≤ ·)).prod = n := by
  have h1 : (n.primeFactors.sort (· ≤ ·)).prod = ∏ p ∈ n.primeFactors, p := by
    rw [← Multiset.prod_coe]
    change (Multiset.ofList (n.primeFactors.sort (· ≤ ·))).prod = (n.primeFactors.val.map id).prod
    rw [Finset.sort_eq, Multiset.map_id]
  rw [h1]
  exact Nat.prod_primeFactors_of_squarefree hn

private lemma sort_primeFactors_pos {n : ℕ} :
    ∀ x ∈ n.primeFactors.sort (· ≤ ·), 1 ≤ x := by
  intro x hx
  rw [Finset.mem_sort] at hx
  exact (Nat.prime_of_mem_primeFactors hx).one_le

private lemma list_prod_fin_map {α M : Type*} [CommMonoid M] (f : α → M) :
    ∀ (L : List α), (∏ i : Fin L.length, f L[i]) = (L.map f).prod
  | [] => by simp
  | a :: l => by
    change (∏ i : Fin (l.length + 1), f (a :: l)[i]) = _
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, ← list_prod_fin_map f l]
    rfl

private lemma erase_prod_list_eq {L : List ℕ} (i₀ : Fin L.length) :
    L[i₀] * (∏ i ∈ Finset.univ.erase i₀, L[i]) = L.prod := by
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin L.length)) (fun i => L[i])
    (Finset.mem_univ i₀)
  rwa [list_prod_fin_nat L] at h1

/-- **Double-inversion vanishing (case `r * p ≤ A`)**:
for squarefree `t = r * p * q` with primes `p < q`, `B ≤ A`, `A^2 < t`, and `r * p ≤ A`,
we have `H z A B t = 0`. -/
theorem H_eq_zero_of_rp_le (z : ℕ →* R) {A B r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hBA : B ≤ A) (hAt : A ^ 2 < r * p * q) (hrp : r * p ≤ A) :
    H z A B (r * p * q) = 0 := by
  have _ : Nat.Prime p := hp
  have _ : p < q := hpq
  have hAq : A < q := by
    by_contra hle
    have hqA : q ≤ A := not_lt.mp hle
    have : r * p * q ≤ A * A := Nat.mul_le_mul hrp hqA
    rw [← sq] at this
    omega
  have hBq : B < q := lt_of_le_of_lt hBA hAq
  have hq_mem : q ∈ (r * p * q).primeFactors.sort (· ≤ ·) := by
    rw [Finset.mem_sort]
    exact Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q (r * p), ht.ne_zero⟩
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp hq_mem
  have hG_main : G z A ((r * p * q).primeFactors.sort (· ≤ ·)) = 0 := by
    refine G_eq_zero_of_complement_le z A _ sort_primeFactors_pos ?_ ?_
    · rw [sort_primeFactors_prod ht]; exact hAt
    · let j₀ : Fin ((r * p * q).primeFactors.sort (· ≤ ·)).length := ⟨i₀, hi₀_lt⟩
      have hj₀_eq : ((r * p * q).primeFactors.sort (· ≤ ·))[j₀] = q := hi₀_eq
      refine ⟨j₀, ?_⟩
      have hmul := erase_prod_list_eq (L := (r * p * q).primeFactors.sort (· ≤ ·)) j₀
      rw [sort_primeFactors_prod ht, hj₀_eq] at hmul
      have hprod_eq : (∏ i ∈ Finset.univ.erase j₀,
          ((r * p * q).primeFactors.sort (· ≤ ·))[i]) = r * p :=
        Nat.mul_left_cancel hq.pos (hmul.trans (mul_comm (r * p) q))
      rw [hprod_eq]
      exact hrp
  have hPhi_zero : ∀ e ∈ (r * p * q).divisors.filter (· ≤ B),
      ∀ ab ∈ ((r * p * q / e).divisors ×ˢ (r * p * q / e).divisors).filter
        (fun x => B < x.1 ∧ x.1 < x.2 ∧ x.1 * x.2 = r * p * q / e),
        Phi z A e ab.1 ab.2 = 0 := by
    intro e he ab hab
    have he_mem := Finset.mem_filter.mp he
    have he_dvd : e ∣ r * p * q := Nat.dvd_of_mem_divisors he_mem.1
    have heB : e ≤ B := he_mem.2
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he_mem.1
    have hab_mem := (Finset.mem_filter.mp hab).2
    have hmul_ab : e * (ab.1 * ab.2) = r * p * q := by
      rw [hab_mem.2.2, Nat.mul_div_cancel' he_dvd]
    have hq_not_e : ¬ q ∣ e := by
      intro hqe
      have := Nat.le_of_dvd he_pos hqe
      omega
    have hq_dvd_ab : q ∣ ab.1 * ab.2 := by
      have h1 : q ∣ e * (ab.1 * ab.2) := by rw [hmul_ab]; exact dvd_mul_left q (r * p)
      exact (hq.dvd_mul.mp h1).resolve_left hq_not_e
    unfold Phi
    refine Finset.sum_eq_zero fun f hf => Finset.sum_eq_zero fun u hu => ?_
    have hf_dvd : f ∣ e := Nat.dvd_of_mem_divisors hf
    have hf_sf : Squarefree f := ht.squarefree_of_dvd (hf_dvd.trans he_dvd)
    have hf_pos : 0 < f := Nat.pos_of_mem_divisors hf
    have hu_dvd : u ∣ e / f := Nat.dvd_of_mem_divisors hu
    have hu_pos : 0 < u := Nat.pos_of_mem_divisors hu
    set v := e / (f * u)
    have hfuv : f * u * v = e := by
      have h1 : f * u ∣ e := by
        rw [← Nat.mul_div_cancel' hf_dvd]
        exact mul_dvd_mul_left f hu_dvd
      exact Nat.mul_div_cancel' h1
    have hv_pos : 0 < v := by
      by_contra hv0
      rw [Nat.not_lt, Nat.le_zero] at hv0
      rw [hv0, mul_zero] at hfuv
      exact he_pos.ne' hfuv.symm
    set L := f.primeFactors.sort (· ≤ ·) ++ [u * ab.1, v * ab.2]
    have hL_prod : L.prod = r * p * q := by
      simp only [L, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        sort_primeFactors_prod hf_sf]
      calc f * (u * ab.1 * (v * ab.2)) = (f * u * v) * (ab.1 * ab.2) := by ring
        _ = e * (ab.1 * ab.2) := by rw [hfuv]
        _ = r * p * q := hmul_ab
    have hL_pos : ∀ x ∈ L, 1 ≤ x := by
      intro x hx
      simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact sort_primeFactors_pos x hx
      · exact Nat.mul_pos hu_pos (Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)
      · exact Nat.mul_pos hv_pos (Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2)
    have hG_term : G z A L = 0 := by
      rcases hq.dvd_mul.mp hq_dvd_ab with hqa | hqb
      · -- `q ∣ ab.1`: delete `u * ab.1` at index `n₀`
        let n₀ : Fin L.length := ⟨(f.primeFactors.sort (· ≤ ·)).length, by simp [L]⟩
        have hn₀_val : L[n₀] = u * ab.1 := by simp [L, n₀]
        refine G_eq_zero_of_complement_le z A L hL_pos (hL_prod ▸ hAt) ⟨n₀, ?_⟩
        have hmul := erase_prod_list_eq n₀
        rw [hn₀_val, hL_prod] at hmul
        obtain ⟨k, hk⟩ := hqa
        have hrp_pos : 0 < r * p := Nat.pos_of_ne_zero (left_ne_zero_of_mul ht.ne_zero)
        have hdvd_rp : (∏ i ∈ Finset.univ.erase n₀, L[i]) ∣ r * p := by
          refine ⟨u * k, ?_⟩
          rw [hk] at hmul
          apply Nat.mul_right_cancel hq.pos
          calc r * p * q
              = (u * (q * k)) * (∏ i ∈ Finset.univ.erase n₀, L[i]) := hmul.symm
            _ = (∏ i ∈ Finset.univ.erase n₀, L[i]) * (u * k) * q := by ring
        exact le_trans (Nat.le_of_dvd hrp_pos hdvd_rp) hrp
      · -- `q ∣ ab.2`: delete `v * ab.2` at index `n₁`
        let n₁ : Fin L.length := ⟨(f.primeFactors.sort (· ≤ ·)).length + 1, by simp [L]⟩
        have hn₁_val : L[n₁] = v * ab.2 := by simp [L, n₁]
        refine G_eq_zero_of_complement_le z A L hL_pos (hL_prod ▸ hAt) ⟨n₁, ?_⟩
        have hmul := erase_prod_list_eq n₁
        rw [hn₁_val, hL_prod] at hmul
        obtain ⟨k, hk⟩ := hqb
        have hrp_pos : 0 < r * p := Nat.pos_of_ne_zero (left_ne_zero_of_mul ht.ne_zero)
        have hdvd_rp : (∏ i ∈ Finset.univ.erase n₁, L[i]) ∣ r * p := by
          refine ⟨v * k, ?_⟩
          rw [hk] at hmul
          apply Nat.mul_right_cancel hq.pos
          calc r * p * q
              = (v * (q * k)) * (∏ i ∈ Finset.univ.erase n₁, L[i]) := hmul.symm
            _ = (∏ i ∈ Finset.univ.erase n₁, L[i]) * (v * k) * q := by ring
        exact le_trans (Nat.le_of_dvd hrp_pos hdvd_rp) hrp
    rw [hG_term, mul_zero]
  unfold H
  rw [hG_main, zero_sub]
  simp only [neg_eq_zero]
  refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun ab hab => hPhi_zero e he ab hab

private lemma cardFactors_eq_card_primeFactors_of_sf {n : ℕ} (hn : Squarefree n) :
    cardFactors n = n.primeFactors.card := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hm_mul : p * m = n := Nat.mul_div_cancel' hpd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul (hm_mul ▸ hn.ne_zero)
      have hpm_not : ¬ p ∣ m := fun hpm =>
        hp.ne_one (Nat.isUnit_iff.mp (hn p (hm_mul ▸ mul_dvd_mul_left p hpm)))
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_not
      have hm_sf : Squarefree m := hn.squarefree_of_dvd (hm_mul ▸ dvd_mul_left m p)
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn.ne_zero) hp.one_lt
      rw [← hm_mul, ArithmeticFunction.cardFactors_mul hp.ne_zero hm0,
        ArithmeticFunction.cardFactors_apply_prime hp,
        hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
        hp.primeFactors, Finset.card_singleton, ih m hm_lt hm_sf]

private lemma primeFactors_prod_primes_di {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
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

private lemma sum_moebius_divisors_ring_of_sf {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (moebius d : R) = if n = 1 then 1 else 0 := by
  have hmob : ∀ d ∈ n.divisors, (moebius d : R) = (-1 : R) ^ d.primeFactors.card := by
    intro d hd
    have hdsf : Squarefree d := hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    rw [moebius_apply_of_squarefree hdsf, cardFactors_eq_card_primeFactors_of_sf hdsf]
    norm_cast
  rw [Finset.sum_congr rfl hmob]
  have hbij : ∑ d ∈ n.divisors, (-1 : R) ^ d.primeFactors.card =
      ∑ T ∈ n.primeFactors.powerset, (-1 : R) ^ T.card := by
    refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne_zero)
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.prod_primeFactors_of_squarefree
        (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁))
      have h2 := Nat.prod_primeFactors_of_squarefree
        (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂))
      rw [← h1, ← h2, heq]
    · intro T hT
      have hTp : ∀ p ∈ T, Nat.Prime p := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      refine ⟨∏ p ∈ T, p, Nat.mem_divisors.mpr ⟨?_, hn.ne_zero⟩, primeFactors_prod_primes_di hTp⟩
      have hsub : ∏ p ∈ T, p ∣ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset T n.primeFactors (fun p => p) (Finset.mem_powerset.mp hT)
      rwa [Nat.prod_primeFactors_of_squarefree hn] at hsub
  rw [hbij]
  have hprod : ∑ T ∈ n.primeFactors.powerset, (-1 : R) ^ T.card =
      ∏ _p ∈ n.primeFactors, (1 + (-1 : R)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_const]
  rw [hprod, Finset.prod_const]
  have h1neg1 : (1 + (-1 : R)) = 0 := add_neg_cancel 1
  rw [h1neg1]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hpos : 0 < n.primeFactors.card := by
      rw [Finset.card_pos]
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne_zero⟩⟩
    simp [hn1, zero_pow hpos.ne']

/-- Exact formula for `g` on the prime factors of a squarefree integer `d`:
`g z (d.primeFactors.sort (· ≤ ·)) n = μ(d) * (z d - 1 + z (d * n)) - z n * V 2 z d`. -/
theorem g_primeFactors (z : ℕ →* R) {d : ℕ} (hd : Squarefree d) (n : ℕ) :
    g z (d.primeFactors.sort (· ≤ ·)) n =
      (moebius d : R) * (z d - 1 + z (d * n)) - z n * V 2 z d := by
  unfold g
  rw [gIdx_eq]
  set L := d.primeFactors.sort (· ≤ ·)
  have hlen : L.length = d.primeFactors.card := Finset.length_sort _
  have hprod : (∏ i : Fin L.length, L[i]) = d := by
    rw [list_prod_fin_nat L]
    exact sort_primeFactors_prod hd
  have hmob : (-1 : R) ^ (Finset.univ : Finset (Fin L.length)).card = (moebius d : R) := by
    rw [Finset.card_univ, Fintype.card_fin, hlen, moebius_apply_of_squarefree hd,
      cardFactors_eq_card_primeFactors_of_sf hd]
    norm_cast
  have hV : (∏ i : Fin L.length, (1 - 2 * z L[i])) = V 2 z d := by
    unfold V
    rw [list_prod_fin_map (fun a => 1 - 2 * z a) L, ← Multiset.prod_coe]
    have hs : (L : Multiset ℕ) = d.primeFactors.val := Finset.sort_eq _ _
    change (Multiset.map (fun a => 1 - 2 * z a) (L : Multiset ℕ)).prod = _
    rw [hs]
    rfl
  rw [hmob, hprod, hV, mul_comm n d]

/-- **Double-inversion vanishing (case `r ≤ B` and `A < r * p`)**:
for squarefree `t = r * p * q` with primes `p < q`, `1 ≤ B`, `B^2 < A`, `A^2 < t`,
`r ≤ B`, and `A < r * p`, we have `H z A B t = 0`. -/
theorem H_eq_zero_of_r_le (z : ℕ →* R) {A B r p q : ℕ}
    (ht : Squarefree (r * p * q)) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hB1 : 1 ≤ B) (hBA : B ^ 2 < A) (hAt : A ^ 2 < r * p * q)
    (hrB : r ≤ B) (hArp : A < r * p) :
    H z A B (r * p * q) = 0 := by
  have _ : 1 ≤ B := hB1
  have _ : A ^ 2 < r * p * q := hAt
  have hBp : B < p := by
    by_contra hle
    have hpB : p ≤ B := not_lt.mp hle
    have : r * p ≤ B * B := Nat.mul_le_mul hrB hpB
    rw [← sq] at this
    omega
  have hBq : B < q := lt_trans hBp hpq
  have hr_sf : Squarefree r := ht.squarefree_of_dvd ((dvd_mul_right r p).trans (dvd_mul_right _ q))
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sf.ne_zero
  have hcop_rp_q : Nat.Coprime (r * p) q := by
    refine Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr ?_)
    intro hq_rp
    have hq2 : q * q ∣ r * p * q := mul_dvd_mul_right hq_rp q
    exact hq.ne_one (Nat.isUnit_iff.mp (ht q hq2))
  have hcop_r_pq : Nat.Coprime r (p * q) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨s, hs, hsd⟩ := Nat.exists_prime_and_dvd hne
    have hs2 : s * s ∣ r * p * q := by
      rw [mul_assoc]
      exact mul_dvd_mul (hsd.trans (Nat.gcd_dvd_left _ _)) (hsd.trans (Nat.gcd_dvd_right _ _))
    exact hs.ne_one (Nat.isUnit_iff.mp (ht s hs2))
  have hfiltB : (r * p * q).divisors.filter (· ≤ B) = r.divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨he, _⟩, heB⟩
      refine ⟨?_, hr_pos.ne'⟩
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero ht.ne_zero)
      have hcop_e : Nat.Coprime e (p * q) := by
        apply Nat.Coprime.mul_right
        · refine Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)
          intro hpe
          have := Nat.le_of_dvd he_pos hpe
          omega
        · refine Nat.Coprime.symm (hq.coprime_iff_not_dvd.mpr ?_)
          intro hqe
          have := Nat.le_of_dvd he_pos hqe
          omega
      rw [mul_assoc] at he
      exact hcop_e.dvd_of_dvd_mul_right he
    · rintro ⟨he, _⟩
      refine ⟨⟨he.trans ((dvd_mul_right r p).trans (dvd_mul_right _ q)), ht.ne_zero⟩, ?_⟩
      exact le_trans (Nat.le_of_dvd hr_pos he) hrB
  have hpair_bij : ∀ e ∈ r.divisors,
      (∑ ab ∈ ((r * p * q / e).divisors ×ˢ (r * p * q / e).divisors).filter
        (fun x => B < x.1 ∧ x.1 < x.2 ∧ x.1 * x.2 = r * p * q / e), Phi z A e ab.1 ab.2) =
      ∑ U₀ ∈ (r / e).divisors, Phi z A e (p * U₀) (q * ((r / e) / U₀)) := by
    intro e he
    have he_dvd : e ∣ r := Nat.dvd_of_mem_divisors he
    have hre_pos : 0 < r / e := Nat.div_pos (Nat.le_of_dvd hr_pos he_dvd) (Nat.pos_of_mem_divisors he)
    have hquot : r * p * q / e = (r / e) * p * q := by
      have hmul : (r / e) * p * q * e = r * p * q := by
        calc (r / e) * p * q * e = (r / e * e) * p * q := by ring
          _ = r * p * q := by rw [Nat.div_mul_cancel he_dvd]
      exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_mem_divisors he) hmul.symm
    symm
    refine Finset.sum_bij
      (fun U₀ _ =>
        let V₀ := (r / e) / U₀
        if p * U₀ < q * V₀ then (p * U₀, q * V₀) else (q * V₀, p * U₀)) ?_ ?_ ?_ ?_
    · intro U₀ hU₀
      dsimp only
      have hU₀_dvd : U₀ ∣ r / e := Nat.dvd_of_mem_divisors hU₀
      have hU₀_pos : 0 < U₀ := Nat.pos_of_mem_divisors hU₀
      have hV₀_pos : 0 < (r / e) / U₀ := Nat.div_pos (Nat.le_of_dvd hre_pos hU₀_dvd) hU₀_pos
      have hUV_eq : U₀ * ((r / e) / U₀) = r / e := Nat.mul_div_cancel' hU₀_dvd
      have hmul : (p * U₀) * (q * ((r / e) / U₀)) = r * p * q / e := by
        rw [hquot]
        calc p * U₀ * (q * ((r / e) / U₀)) = (U₀ * ((r / e) / U₀)) * p * q := by ring
          _ = (r / e) * p * q := by rw [hUV_eq]
      have hne : p * U₀ ≠ q * ((r / e) / U₀) := by
        intro heq
        have hq_dvd_pU : q ∣ p * U₀ := ⟨(r / e) / U₀, heq⟩
        have hq_dvd_rp : q ∣ r * p := by
          have h1 : p * U₀ ∣ r * p := by
            rw [mul_comm p U₀]
            exact mul_dvd_mul_right (hU₀_dvd.trans (Nat.div_dvd_of_dvd he_dvd)) p
          exact hq_dvd_pU.trans h1
        exact hq.ne_one (Nat.isUnit_iff.mp (ht q (mul_dvd_mul_right hq_dvd_rp q)))
      have hpU_dvd : p * U₀ ∣ r * p * q / e := ⟨q * ((r / e) / U₀), hmul.symm⟩
      have hqV_dvd : q * ((r / e) / U₀) ∣ r * p * q / e := ⟨p * U₀, by rw [← hmul, mul_comm]⟩
      have hdiv0 : r * p * q / e ≠ 0 := by rw [hquot]; exact mul_ne_zero (mul_ne_zero hre_pos.ne' hp.ne_zero) hq.ne_zero
      have hBpU : B < p * U₀ := lt_of_lt_of_le hBp (Nat.le_mul_of_pos_right p hU₀_pos)
      have hBqV : B < q * ((r / e) / U₀) := lt_of_lt_of_le hBq (Nat.le_mul_of_pos_right q hV₀_pos)
      split_ifs with hlt
      · simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨⟨hpU_dvd, hdiv0⟩, ⟨hqV_dvd, hdiv0⟩⟩, hBpU, hlt, hmul⟩
      · have hgt : q * ((r / e) / U₀) < p * U₀ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨⟨hqV_dvd, hdiv0⟩, ⟨hpU_dvd, hdiv0⟩⟩, hBqV, hgt, by rw [mul_comm, hmul]⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      dsimp only at heq
      have hq_not_pU : ∀ U, U ∣ r / e → ¬ q ∣ p * U := by
        intro U hU hq_dvd
        have h1 : p * U ∣ r * p := by
          rw [mul_comm p U]
          exact mul_dvd_mul_right (hU.trans (Nat.div_dvd_of_dvd he_dvd)) p
        exact hq.ne_one (Nat.isUnit_iff.mp (ht q (mul_dvd_mul_right (hq_dvd.trans h1) q)))
      split_ifs at heq with h1 h2 h2
      · have hpeq : p * U₁ = p * U₂ := congrArg Prod.fst heq
        exact Nat.mul_left_cancel hp.pos hpeq
      · exfalso
        have : q ∣ p * U₁ := ⟨(r / e) / U₂, congrArg Prod.fst heq⟩
        exact hq_not_pU U₁ (Nat.dvd_of_mem_divisors hU₁) this
      · exfalso
        have : q ∣ p * U₂ := ⟨(r / e) / U₁, (congrArg Prod.fst heq).symm⟩
        exact hq_not_pU U₂ (Nat.dvd_of_mem_divisors hU₂) this
      · have hpeq : p * U₁ = p * U₂ := congrArg Prod.snd heq
        exact Nat.mul_left_cancel hp.pos hpeq
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hab
      rcases hab with ⟨_, hBa, hab_lt, hab_mul⟩
      rw [hquot] at hab_mul
      have hp_dvd : p ∣ ab.1 * ab.2 := by
        rw [hab_mul]; exact dvd_mul_of_dvd_left (dvd_mul_left p (r / e)) q
      have hq_dvd : q ∣ ab.1 * ab.2 := by
        rw [hab_mul]; exact dvd_mul_left q _
      rcases hp.dvd_mul.mp hp_dvd with hpa | hpb
      · obtain ⟨U₀, hU₀_eq⟩ := hpa
        have hq_not_a : ¬ q ∣ ab.1 := by
          intro hqa
          have hpq_a : p * q ∣ ab.1 :=
            ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd ⟨U₀, hU₀_eq⟩ hqa
          obtain ⟨k, hk⟩ := hpq_a
          have h1 : k * ab.2 * (p * q) = (r / e) * (p * q) := by
            calc k * ab.2 * (p * q) = (p * q * k) * ab.2 := by ring
              _ = ab.1 * ab.2 := by rw [← hk]
              _ = (r / e) * (p * q) := by rw [hab_mul, mul_assoc]
          have hkb : k * ab.2 = r / e := Nat.mul_right_cancel (mul_pos hp.pos hq.pos) h1
          have hb_pos : 0 < ab.2 := by linarith
          have hb_le : ab.2 ≤ r / e := by
            rw [← hkb]; exact Nat.le_mul_of_pos_left ab.2 (Nat.pos_of_ne_zero (by
              intro hk0; rw [hk0, zero_mul] at hkb; exact hre_pos.ne' hkb.symm))
          have hre_le : r / e ≤ r := Nat.div_le_self r e
          omega
        have hqb : q ∣ ab.2 := (hq.dvd_mul.mp hq_dvd).resolve_left hq_not_a
        obtain ⟨V₀, hV₀_eq⟩ := hqb
        have hUV : U₀ * V₀ = r / e := by
          apply Nat.mul_left_cancel (mul_pos hp.pos hq.pos)
          calc (p * q) * (U₀ * V₀) = (p * U₀) * (q * V₀) := by ring
            _ = ab.1 * ab.2 := by rw [← hU₀_eq, ← hV₀_eq]
            _ = (r / e) * p * q := hab_mul
            _ = (p * q) * (r / e) := by ring
        have hU₀_mem : U₀ ∈ (r / e).divisors := Nat.mem_divisors.mpr ⟨⟨V₀, hUV.symm⟩, hre_pos.ne'⟩
        have hV₀_val : (r / e) / U₀ = V₀ := by
          rw [← hUV, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hU₀_mem)]
        refine ⟨U₀, hU₀_mem, ?_⟩
        dsimp only
        rw [hV₀_val, ← hU₀_eq, ← hV₀_eq]
        simp [hab_lt]
      · obtain ⟨U₀, hU₀_eq⟩ := hpb
        have hq_not_b : ¬ q ∣ ab.2 := by
          intro hqb
          have hpq_b : p * q ∣ ab.2 := (Nat.coprime_primes hp hq).mpr hpq.ne |>.mul_dvd_of_dvd_of_dvd ⟨U₀, hU₀_eq⟩ hqb
          obtain ⟨k, hk⟩ := hpq_b
          have h1 : ab.1 * k * (p * q) = (r / e) * (p * q) := by
            calc ab.1 * k * (p * q) = ab.1 * (p * q * k) := by ring
              _ = ab.1 * ab.2 := by rw [← hk]
              _ = (r / e) * (p * q) := by rw [hab_mul, mul_assoc]
          have hak : ab.1 * k = r / e := Nat.mul_right_cancel (mul_pos hp.pos hq.pos) h1
          have ha_le : ab.1 ≤ r / e := by
            rw [← hak]; exact Nat.le_mul_of_pos_right ab.1 (Nat.pos_of_ne_zero (by
              intro hk0; rw [hk0, mul_zero] at hak; exact hre_pos.ne' hak.symm))
          have hre_le : r / e ≤ r := Nat.div_le_self r e
          omega
        have hqa : q ∣ ab.1 := (hq.dvd_mul.mp hq_dvd).resolve_right hq_not_b
        obtain ⟨V₀, hV₀_eq⟩ := hqa
        have hUV : U₀ * V₀ = r / e := by
          apply Nat.mul_left_cancel (mul_pos hp.pos hq.pos)
          calc (p * q) * (U₀ * V₀) = (q * V₀) * (p * U₀) := by ring
            _ = ab.1 * ab.2 := by rw [← hV₀_eq, ← hU₀_eq]
            _ = (r / e) * p * q := hab_mul
            _ = (p * q) * (r / e) := by ring
        have hU₀_mem : U₀ ∈ (r / e).divisors := Nat.mem_divisors.mpr ⟨⟨V₀, hUV.symm⟩, hre_pos.ne'⟩
        have hV₀_val : (r / e) / U₀ = V₀ := by
          rw [← hUV, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hU₀_mem)]
        refine ⟨U₀, hU₀_mem, ?_⟩
        dsimp only
        rw [hV₀_val, ← hU₀_eq, ← hV₀_eq]
        have hnot : ¬ ab.2 < ab.1 := not_lt.mpr (le_of_lt hab_lt)
        simp [hnot]
    · intro U₀ _
      dsimp only
      split_ifs
      · rfl
      · exact Phi_comm z A e _ _
  have hsum_main :
      (∑ e ∈ r.divisors, ∑ U₀ ∈ (r / e).divisors, Phi z A e (p * U₀) (q * ((r / e) / U₀))) =
      G z A (r.primeFactors.sort (· ≤ ·) ++ [p, q]) := by
    -- Reindex `(e, U₀, f, u)` over `r.divisors^4` to `(f, U, u, v)`
    set R4 := r.divisors ×ˢ r.divisors ×ˢ r.divisors ×ˢ r.divisors
    set S_eUfu := R4.filter (fun x => x.2.1 ∣ r / x.1 ∧ x.2.2.1 ∣ x.1 ∧ x.2.2.2 ∣ x.1 / x.2.2.1)
    set T_fUuv := R4.filter (fun y => y.2.1 ∣ r / y.1 ∧ y.2.2.1 ∣ y.2.1 ∧ y.2.2.2 ∣ (r / y.1) / y.2.1)
    have hL_eq :
        (∑ e ∈ r.divisors, ∑ U₀ ∈ (r / e).divisors, Phi z A e (p * U₀) (q * ((r / e) / U₀))) =
        ∑ x ∈ S_eUfu, (moebius x.2.2.2 : R) * (moebius (x.1 / (x.2.2.1 * x.2.2.2)) : R) *
          G z A (x.2.2.1.primeFactors.sort (· ≤ ·) ++
            [x.2.2.2 * (p * x.2.1), (x.1 / (x.2.2.1 * x.2.2.2)) * (q * ((r / x.1) / x.2.1))]) := by
      unfold Phi S_eUfu R4
      simp only [Finset.sum_filter, Finset.sum_product, ite_and]
      refine Finset.sum_congr rfl fun e he => ?_
      have he_dvd : e ∣ r := Nat.dvd_of_mem_divisors he
      have hU_filt : r.divisors.filter (· ∣ r / e) = (r / e).divisors := by
        ext U₀
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, h⟩
          exact ⟨h, (Nat.div_pos (Nat.le_of_dvd hr_pos he_dvd) (Nat.pos_of_mem_divisors he)).ne'⟩
        · rintro ⟨h, _⟩
          exact ⟨⟨h.trans (Nat.div_dvd_of_dvd he_dvd), hr_pos.ne'⟩, h⟩
      rw [← hU_filt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun U₀ _ => ?_
      by_cases hU₀ : U₀ ∣ r / e
      · simp only [hU₀, ↓reduceIte]
        have hf_filt : r.divisors.filter (· ∣ e) = e.divisors := by
          ext f
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨_, _⟩, h⟩; exact ⟨h, (Nat.pos_of_mem_divisors he).ne'⟩
          · rintro ⟨h, _⟩; exact ⟨⟨h.trans he_dvd, hr_pos.ne'⟩, h⟩
        rw [← hf_filt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => ?_
        by_cases hf_dvd : f ∣ e
        · have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd (Nat.pos_of_mem_divisors he)
          have hef_pos : 0 < e / f := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_mem_divisors he) hf_dvd) hf_pos
          have hu_filt : r.divisors.filter (· ∣ e / f) = (e / f).divisors := by
            ext u
            simp only [Finset.mem_filter, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨_, _⟩, h⟩; exact ⟨h, hef_pos.ne'⟩
            · rintro ⟨h, _⟩; exact ⟨⟨h.trans ((Nat.div_dvd_of_dvd hf_dvd).trans he_dvd), hr_pos.ne'⟩, h⟩
          simp only [hf_dvd, ↓reduceIte, ← hu_filt, Finset.sum_filter]
        · simp [hf_dvd]
      · simp [hU₀]
    have hR_eq :
        (∑ y ∈ T_fUuv, (moebius y.2.2.1 : R) * (moebius y.2.2.2 : R) *
          G z A (y.1.primeFactors.sort (· ≤ ·) ++ [p * y.2.1, q * ((r / y.1) / y.2.1)])) =
        ∑ f ∈ r.divisors, ∑ U ∈ (r / f).divisors,
          (∑ u ∈ U.divisors, (moebius u : R)) * (∑ v ∈ ((r / f) / U).divisors, (moebius v : R)) *
            G z A (f.primeFactors.sort (· ≤ ·) ++ [p * U, q * ((r / f) / U)]) := by
      unfold T_fUuv R4
      simp only [Finset.sum_filter, Finset.sum_product, ite_and]
      refine Finset.sum_congr rfl fun f hf => ?_
      have hf_dvd : f ∣ r := Nat.dvd_of_mem_divisors hf
      have hrf_pos : 0 < r / f := Nat.div_pos (Nat.le_of_dvd hr_pos hf_dvd) (Nat.pos_of_mem_divisors hf)
      have hU_filt : r.divisors.filter (· ∣ r / f) = (r / f).divisors := by
        ext U
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h⟩; exact ⟨h, hrf_pos.ne'⟩
        · rintro ⟨h, _⟩; exact ⟨⟨h.trans (Nat.div_dvd_of_dvd hf_dvd), hr_pos.ne'⟩, h⟩
      rw [← hU_filt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU_dvd : U ∣ r / f
      · have hU_pos : 0 < U := Nat.pos_of_dvd_of_pos hU_dvd hrf_pos
        have hV_pos : 0 < (r / f) / U := Nat.div_pos (Nat.le_of_dvd hrf_pos hU_dvd) hU_pos
        have hu_filt : r.divisors.filter (· ∣ U) = U.divisors := by
          ext u
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨_, h⟩; exact ⟨h, hU_pos.ne'⟩
          · rintro ⟨h, _⟩; exact ⟨⟨h.trans (hU_dvd.trans (Nat.div_dvd_of_dvd hf_dvd)), hr_pos.ne'⟩, h⟩
        have hv_filt : r.divisors.filter (· ∣ (r / f) / U) = ((r / f) / U).divisors := by
          ext v
          simp only [Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨_, h⟩; exact ⟨h, hV_pos.ne'⟩
          · rintro ⟨h, _⟩
            exact ⟨⟨h.trans ((Nat.div_dvd_of_dvd hU_dvd).trans (Nat.div_dvd_of_dvd hf_dvd)), hr_pos.ne'⟩, h⟩
        simp only [hU_dvd, ↓reduceIte, ← hu_filt, ← hv_filt, Finset.sum_filter]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by
          by_cases hu : u ∣ U <;> by_cases hv : v ∣ (r / f) / U <;> simp [hu, hv]
      · simp [hU_dvd]
    have hbij_ST :
        (∑ x ∈ S_eUfu, (moebius x.2.2.2 : R) * (moebius (x.1 / (x.2.2.1 * x.2.2.2)) : R) *
          G z A (x.2.2.1.primeFactors.sort (· ≤ ·) ++
            [x.2.2.2 * (p * x.2.1), (x.1 / (x.2.2.1 * x.2.2.2)) * (q * ((r / x.1) / x.2.1))])) =
        ∑ y ∈ T_fUuv, (moebius y.2.2.1 : R) * (moebius y.2.2.2 : R) *
          G z A (y.1.primeFactors.sort (· ≤ ·) ++ [p * y.2.1, q * ((r / y.1) / y.2.1)]) := by
      refine Finset.sum_bij (fun x _ => (x.2.2.1, x.2.2.2 * x.2.1, x.2.2.2, x.1 / (x.2.2.1 * x.2.2.2)))
        ?_ ?_ ?_ ?_
      · intro x hx
        simp only [S_eUfu, T_fUuv, R4, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hx ⊢
        rcases hx with ⟨⟨⟨he_d, _⟩, ⟨_, _⟩, ⟨hf_d, _⟩, ⟨hu_d, _⟩⟩, hU₀_d, hfe_d, huef_d⟩
        have hf_pos : 0 < x.2.2.1 := Nat.pos_of_dvd_of_pos hf_d hr_pos
        have he_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos he_d hr_pos
        have hu_pos : 0 < x.2.2.2 := Nat.pos_of_dvd_of_pos hu_d hr_pos
        have hfu_dvd : x.2.2.1 * x.2.2.2 ∣ x.1 := by
          rw [← Nat.mul_div_cancel' hfe_d]
          exact mul_dvd_mul_left _ huef_d
        have hv_eq : x.1 / (x.2.2.1 * x.2.2.2) * (x.2.2.1 * x.2.2.2) = x.1 :=
          Nat.div_mul_cancel hfu_dvd
        have hU_dvd_rf : x.2.2.2 * x.2.1 ∣ r / x.2.2.1 := by
          have h1 : x.2.2.1 * (x.2.2.2 * x.2.1) ∣ r := by
            have h2 : x.2.2.1 * x.2.2.2 * x.2.1 ∣ x.1 * (r / x.1) :=
              mul_dvd_mul hfu_dvd hU₀_d
            rw [Nat.mul_div_cancel' he_d, mul_assoc] at h2
            exact h2
          have h3 : x.2.2.1 * (x.2.2.2 * x.2.1) ∣ x.2.2.1 * (r / x.2.2.1) := by
            rwa [Nat.mul_div_cancel' (hfe_d.trans he_d)]
          exact (Nat.mul_dvd_mul_iff_left hf_pos).mp h3
        have hv_dvd_V : x.1 / (x.2.2.1 * x.2.2.2) ∣ (r / x.2.2.1) / (x.2.2.2 * x.2.1) := by
          have hU_pos : 0 < x.2.2.2 * x.2.1 := Nat.mul_pos hu_pos
            (Nat.pos_of_dvd_of_pos hU₀_d (Nat.div_pos (Nat.le_of_dvd hr_pos he_d) he_pos))
          apply (Nat.mul_dvd_mul_iff_left (Nat.mul_pos hf_pos hU_pos)).mp
          rw [show x.2.2.1 * (x.2.2.2 * x.2.1) * ((r / x.2.2.1) / (x.2.2.2 * x.2.1)) =
              x.2.2.1 * ((x.2.2.2 * x.2.1) * ((r / x.2.2.1) / (x.2.2.2 * x.2.1))) from by ring,
            Nat.mul_div_cancel' hU_dvd_rf, Nat.mul_div_cancel' (hfe_d.trans he_d)]
          calc x.2.2.1 * (x.2.2.2 * x.2.1) * (x.1 / (x.2.2.1 * x.2.2.2))
              = (x.1 / (x.2.2.1 * x.2.2.2) * (x.2.2.1 * x.2.2.2)) * x.2.1 := by ring
            _ = x.1 * x.2.1 := by rw [hv_eq]
            _ ∣ x.1 * (r / x.1) := mul_dvd_mul_left x.1 hU₀_d
            _ = r := Nat.mul_div_cancel' he_d
        have hU_dvd_r : x.2.2.2 * x.2.1 ∣ r := hU_dvd_rf.trans (Nat.div_dvd_of_dvd (hfe_d.trans he_d))
        have hv_dvd_r : x.1 / (x.2.2.1 * x.2.2.2) ∣ r :=
          (Nat.div_dvd_of_dvd hfu_dvd).trans he_d
        exact ⟨⟨⟨hf_d, hr_pos.ne'⟩, ⟨hU_dvd_r, hr_pos.ne'⟩, ⟨hu_d, hr_pos.ne'⟩, ⟨hv_dvd_r, hr_pos.ne'⟩⟩,
          hU_dvd_rf, dvd_mul_right _ _, hv_dvd_V⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [S_eUfu, R4, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hx₁ hx₂
        rcases Prod.ext_iff.mp heq with ⟨hf_eq, heq2⟩
        rcases Prod.ext_iff.mp heq2 with ⟨hU_eq, heq3⟩
        rcases Prod.ext_iff.mp heq3 with ⟨hu_eq, hv_eq⟩
        dsimp only at hf_eq hU_eq hu_eq hv_eq
        have hu1_pos : 0 < x₁.2.2.2 := Nat.pos_of_dvd_of_pos hx₁.1.2.2.2.1 hr_pos
        have hU₀_eq : x₁.2.1 = x₂.2.1 := Nat.mul_left_cancel hu1_pos (by rw [← hu_eq] at hU_eq; exact hU_eq)
        have hfu1 : x₁.2.2.1 * x₁.2.2.2 ∣ x₁.1 := by
          rw [← Nat.mul_div_cancel' hx₁.2.2.1]
          exact mul_dvd_mul_left _ hx₁.2.2.2
        have hfu2 : x₂.2.2.1 * x₂.2.2.2 ∣ x₂.1 := by
          rw [← Nat.mul_div_cancel' hx₂.2.2.1]
          exact mul_dvd_mul_left _ hx₂.2.2.2
        have he_eq : x₁.1 = x₂.1 := by
          calc x₁.1 = (x₁.2.2.1 * x₁.2.2.2) * (x₁.1 / (x₁.2.2.1 * x₁.2.2.2)) := (Nat.mul_div_cancel' hfu1).symm
            _ = (x₁.2.2.1 * x₁.2.2.2) * (x₂.1 / (x₂.2.2.1 * x₂.2.2.2)) := by rw [hv_eq]
            _ = (x₂.2.2.1 * x₂.2.2.2) * (x₂.1 / (x₂.2.2.1 * x₂.2.2.2)) := by rw [hf_eq, hu_eq]
            _ = x₂.1 := Nat.mul_div_cancel' hfu2
        exact Prod.ext he_eq (Prod.ext hU₀_eq (Prod.ext hf_eq hu_eq))
      · intro y hy
        simp only [T_fUuv, S_eUfu, R4, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hy ⊢
        rcases hy with ⟨⟨⟨hf_d, _⟩, ⟨hU_d, _⟩, ⟨hu_d, _⟩, ⟨hv_d, _⟩⟩, hU_rf, hu_U, hv_V⟩
        have hf_pos : 0 < y.1 := Nat.pos_of_dvd_of_pos hf_d hr_pos
        have hU_pos : 0 < y.2.1 := Nat.pos_of_dvd_of_pos hU_d hr_pos
        have hu_pos : 0 < y.2.2.1 := Nat.pos_of_dvd_of_pos hu_d hr_pos
        have hv_pos : 0 < y.2.2.2 := Nat.pos_of_dvd_of_pos hv_d hr_pos
        set e := y.1 * y.2.2.1 * y.2.2.2
        have he_d : e ∣ r := by
          have h1 : y.2.2.1 * y.2.2.2 ∣ r / y.1 := by
            calc y.2.2.1 * y.2.2.2 ∣ y.2.1 * ((r / y.1) / y.2.1) := mul_dvd_mul hu_U hv_V
              _ = r / y.1 := Nat.mul_div_cancel' hU_rf
          calc e = y.1 * (y.2.2.1 * y.2.2.2) := mul_assoc _ _ _
            _ ∣ y.1 * (r / y.1) := mul_dvd_mul_left y.1 h1
            _ = r := Nat.mul_div_cancel' hf_d
        have hU₀_d : y.2.1 / y.2.2.1 ∣ r / e := by
          apply (Nat.mul_dvd_mul_iff_left (Nat.mul_pos (Nat.mul_pos hf_pos hu_pos) hv_pos)).mp
          rw [show y.1 * y.2.2.1 * y.2.2.2 = y.1 * (y.2.2.1 * y.2.2.2) from mul_assoc _ _ _,
            show y.1 * (y.2.2.1 * y.2.2.2) = e from (mul_assoc _ _ _).symm, Nat.mul_div_cancel' he_d]
          calc e * (y.2.1 / y.2.2.1)
              = y.1 * (y.2.2.1 * (y.2.1 / y.2.2.1)) * y.2.2.2 := by ring
            _ = y.1 * y.2.1 * y.2.2.2 := by rw [Nat.mul_div_cancel' hu_U]
            _ ∣ y.1 * (y.2.1 * ((r / y.1) / y.2.1)) := by
              rw [mul_assoc]; exact mul_dvd_mul_left y.1 (mul_dvd_mul_left y.2.1 hv_V)
            _ = y.1 * (r / y.1) := by rw [Nat.mul_div_cancel' hU_rf]
            _ = r := Nat.mul_div_cancel' hf_d
        have hU₀_r : y.2.1 / y.2.2.1 ∣ r := (Nat.div_dvd_of_dvd hu_U).trans hU_d
        have hfe_d : y.1 ∣ e := dvd_mul_of_dvd_left (dvd_mul_right y.1 y.2.2.1) y.2.2.2
        have huef_d : y.2.2.1 ∣ e / y.1 := by
          rw [show e = y.1 * (y.2.2.1 * y.2.2.2) from mul_assoc _ _ _,
            Nat.mul_div_cancel_left _ hf_pos]
          exact dvd_mul_right y.2.2.1 y.2.2.2
        refine ⟨(e, y.2.1 / y.2.2.1, y.1, y.2.2.1),
          ⟨⟨⟨he_d, hr_pos.ne'⟩, ⟨hU₀_r, hr_pos.ne'⟩, ⟨hf_d, hr_pos.ne'⟩, ⟨hu_d, hr_pos.ne'⟩⟩,
            hU₀_d, hfe_d, huef_d⟩, ?_⟩
        have h1 : y.2.2.1 * (y.2.1 / y.2.2.1) = y.2.1 := Nat.mul_div_cancel' hu_U
        have h2 : e / (y.1 * y.2.2.1) = y.2.2.2 := by
          dsimp only [e]; exact Nat.mul_div_cancel_left _ (Nat.mul_pos hf_pos hu_pos)
        simp [h1, h2]
      · intro x hx
        simp only [S_eUfu, R4, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hx
        rcases hx with ⟨⟨⟨he_d, _⟩, _, ⟨hf_d, _⟩, ⟨hu_d, _⟩⟩, hU₀_d, hfe_d, huef_d⟩
        have hf_pos : 0 < x.2.2.1 := Nat.pos_of_dvd_of_pos hf_d hr_pos
        have he_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos he_d hr_pos
        have hU₀_pos : 0 < x.2.1 := Nat.pos_of_dvd_of_pos hU₀_d (Nat.div_pos (Nat.le_of_dvd hr_pos he_d) he_pos)
        have hu_pos : 0 < x.2.2.2 := Nat.pos_of_dvd_of_pos hu_d hr_pos
        have hfu_dvd : x.2.2.1 * x.2.2.2 ∣ x.1 := by
          rw [← Nat.mul_div_cancel' hfe_d]
          exact mul_dvd_mul_left _ huef_d
        have hv_pos : 0 < x.1 / (x.2.2.1 * x.2.2.2) :=
          Nat.div_pos (Nat.le_of_dvd he_pos hfu_dvd) (Nat.mul_pos hf_pos hu_pos)
        have h1 : x.2.2.2 * (p * x.2.1) = p * (x.2.2.2 * x.2.1) := by ring
        have h2 : (x.1 / (x.2.2.1 * x.2.2.2)) * (q * ((r / x.1) / x.2.1)) =
            q * ((r / x.2.2.1) / (x.2.2.2 * x.2.1)) := by
          have hdiv_eq : (x.1 / (x.2.2.1 * x.2.2.2)) * ((r / x.1) / x.2.1) =
              (r / x.2.2.1) / (x.2.2.2 * x.2.1) := by
            have hfu_U_pos : 0 < x.2.2.1 * (x.2.2.2 * x.2.1) :=
              Nat.mul_pos hf_pos (Nat.mul_pos hu_pos hU₀_pos)
            have hU_dvd_rf : x.2.2.2 * x.2.1 ∣ r / x.2.2.1 := by
              have h1' : x.2.2.1 * (x.2.2.2 * x.2.1) ∣ r := by
                have h2' : x.2.2.1 * x.2.2.2 * x.2.1 ∣ x.1 * (r / x.1) :=
                  mul_dvd_mul hfu_dvd hU₀_d
                rw [Nat.mul_div_cancel' he_d, mul_assoc] at h2'
                exact h2'
              have h3 : x.2.2.1 * (x.2.2.2 * x.2.1) ∣ x.2.2.1 * (r / x.2.2.1) := by
                rwa [Nat.mul_div_cancel' (hfe_d.trans he_d)]
              exact (Nat.mul_dvd_mul_iff_left hf_pos).mp h3
            apply Nat.mul_left_cancel hfu_U_pos
            calc (x.2.2.1 * (x.2.2.2 * x.2.1)) *
                  ((x.1 / (x.2.2.1 * x.2.2.2)) * ((r / x.1) / x.2.1))
                = ((x.2.2.1 * x.2.2.2) * (x.1 / (x.2.2.1 * x.2.2.2))) *
                    (x.2.1 * ((r / x.1) / x.2.1)) := by ring
              _ = x.1 * (r / x.1) := by
                  rw [Nat.mul_div_cancel' hfu_dvd, Nat.mul_div_cancel' hU₀_d]
              _ = r := Nat.mul_div_cancel' he_d
              _ = x.2.2.1 * (r / x.2.2.1) := (Nat.mul_div_cancel' (hfe_d.trans he_d)).symm
              _ = x.2.2.1 * ((x.2.2.2 * x.2.1) * ((r / x.2.2.1) / (x.2.2.2 * x.2.1))) := by
                  rw [Nat.mul_div_cancel' hU_dvd_rf]
              _ = (x.2.2.1 * (x.2.2.2 * x.2.1)) * ((r / x.2.2.1) / (x.2.2.2 * x.2.1)) := by ring
          calc (x.1 / (x.2.2.1 * x.2.2.2)) * (q * ((r / x.1) / x.2.1))
              = q * ((x.1 / (x.2.2.1 * x.2.2.2)) * ((r / x.1) / x.2.1)) := by ring
            _ = q * ((r / x.2.2.1) / (x.2.2.2 * x.2.1)) := by rw [hdiv_eq]
        rw [h1, h2]
    rw [hL_eq, hbij_ST, hR_eq]
    -- Collapse `U` and `V` via Möbius divisor sum
    have hf_term : ∀ f ∈ r.divisors,
        (∑ U ∈ (r / f).divisors,
          (∑ u ∈ U.divisors, (moebius u : R)) * (∑ v ∈ ((r / f) / U).divisors, (moebius v : R)) *
            G z A (f.primeFactors.sort (· ≤ ·) ++ [p * U, q * ((r / f) / U)])) =
        if f = r then G z A (r.primeFactors.sort (· ≤ ·) ++ [p, q]) else 0 := by
      intro f hf
      have hf_dvd : f ∣ r := Nat.dvd_of_mem_divisors hf
      have hrf_sf : Squarefree (r / f) := hr_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hf_dvd)
      have hrf_pos : 0 < r / f := Nat.div_pos (Nat.le_of_dvd hr_pos hf_dvd) (Nat.pos_of_mem_divisors hf)
      have hU_term : ∀ U ∈ (r / f).divisors,
          (∑ u ∈ U.divisors, (moebius u : R)) * (∑ v ∈ ((r / f) / U).divisors, (moebius v : R)) *
            G z A (f.primeFactors.sort (· ≤ ·) ++ [p * U, q * ((r / f) / U)]) =
          if U = 1 ∧ (r / f) / U = 1 then
            G z A (f.primeFactors.sort (· ≤ ·) ++ [p, q])
          else 0 := by
        intro U hU
        have hU_dvd : U ∣ r / f := Nat.dvd_of_mem_divisors hU
        have hU_sf : Squarefree U := hrf_sf.squarefree_of_dvd hU_dvd
        have hV_sf : Squarefree ((r / f) / U) := hrf_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hU_dvd)
        rw [sum_moebius_divisors_ring_of_sf hU_sf, sum_moebius_divisors_ring_of_sf hV_sf]
        by_cases hU1 : U = 1
        · by_cases hV1 : (r / f) / U = 1
          · have hrf1 : r / f = 1 := by simpa [hU1] using hV1
            simp [hU1, hrf1]
          · have hrf_ne1 : r / f ≠ 1 := by simpa [hU1] using hV1
            simp [hU1, hrf_ne1]
        · simp [hU1]
      rw [Finset.sum_congr rfl hU_term]
      by_cases hfr : f = r
      · rw [hfr]
        have hrf1 : r / r = 1 := Nat.div_self hr_pos
        simp [hrf1]
      · have hrf_ne1 : r / f ≠ 1 := by
          intro h1
          have := Nat.mul_div_cancel' hf_dvd
          rw [h1, mul_one] at this
          exact hfr this
        have hsum0 : (∑ U ∈ (r / f).divisors,
            if U = 1 ∧ (r / f) / U = 1 then
              G z A (f.primeFactors.sort (· ≤ ·) ++ [p, q])
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun U _ => ?_
          split_ifs with h
          · exfalso; rw [h.1, Nat.div_one] at h; exact hrf_ne1 h.2
          · rfl
        rw [hsum0]
        simp [hfr]
    rw [Finset.sum_congr rfl hf_term]
    simp [hr_pos.ne']
  have hperm_rpq :
      (r.primeFactors.sort (· ≤ ·) ++ [p, q]).Perm ((r * p * q).primeFactors.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe]
    have hsort_r : (r.primeFactors.sort (· ≤ ·) : Multiset ℕ) = r.primeFactors.val :=
      Finset.sort_eq _ _
    have hsort_t : ((r * p * q).primeFactors.sort (· ≤ ·) : Multiset ℕ) =
        (r * p * q).primeFactors.val := Finset.sort_eq _ _
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq.ne
    have hpf : (r * p * q).primeFactors = insert p (insert q r.primeFactors) := by
      rw [mul_assoc, hcop_r_pq.primeFactors_mul, hcop_pq.primeFactors_mul,
        hp.primeFactors, hq.primeFactors]
      ext s
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      tauto
    have hp_not_r : p ∉ r.primeFactors := by
      intro hpr
      have hpr_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hpr
      have hp2 : p * p ∣ r * p * q :=
        (mul_dvd_mul_right hpr_dvd p).trans (dvd_mul_right (r * p) q)
      exact hp.ne_one (Nat.isUnit_iff.mp (ht p hp2))
    have hq_not_r : q ∉ r.primeFactors := by
      intro hqr
      have hqr_dvd : q ∣ r := Nat.dvd_of_mem_primeFactors hqr
      have hq2 : q * q ∣ r * p * q :=
        mul_dvd_mul (hqr_dvd.trans (dvd_mul_right r p)) (dvd_refl q)
      exact hq.ne_one (Nat.isUnit_iff.mp (ht q hq2))
    have hq_not_ir : p ∉ insert q r.primeFactors := by
      simp [hpq.ne, hp_not_r]
    rw [← Multiset.coe_add, hsort_r, hsort_t, hpf,
      Finset.insert_val_of_notMem hq_not_ir, Finset.insert_val_of_notMem hq_not_r]
    change r.primeFactors.val + (p ::ₘ q ::ₘ 0) = p ::ₘ (q ::ₘ r.primeFactors.val)
    rw [add_comm]
    rfl
  unfold H
  rw [hfiltB]
  have hsum_sub :
      (∑ e ∈ r.divisors, ∑ ab ∈ ((r * p * q / e).divisors ×ˢ (r * p * q / e).divisors).filter
        (fun x => B < x.1 ∧ x.1 < x.2 ∧ x.1 * x.2 = r * p * q / e), Phi z A e ab.1 ab.2) =
      G z A (r.primeFactors.sort (· ≤ ·) ++ [p, q]) := by
    rw [Finset.sum_congr rfl hpair_bij, hsum_main]
  rw [hsum_sub, G_perm z A hperm_rpq, sub_self]

#print axioms gIdx_eq
#print axioms GIdx_eq_zero_of_complement_le
#print axioms G_eq_zero_of_complement_le
#print axioms H_eq_zero_of_rp_le
#print axioms g_primeFactors
#print axioms H_eq_zero_of_r_le

end PhaseOperators

end TwinPrimes.BoundedGapSieve.K11DoubleInversion
