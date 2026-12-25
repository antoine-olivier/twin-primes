import TwinPrimes.ParityBarriers.MobiusDegreeObstruction
import TwinPrimes.ParityBarriers.MobiusSelbergThreshold
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact Selberg `Λ²` Bilinear Kernel Factorization and Phase Transition on `Π_K`

Formalizes the exact combinatorial structure of the Selberg `Λ²` quadratic form on the
partition lattice `Π_K := Setoid (Fin K)` against its Möbius function `μ_{Π_K}(⊥, ·)`:

1. **Fundamental Selberg Sign Identity on an Atom (`selberg_atom_sign_identity`,
   `selberg_atom_sign_identity_fin`)**:
   For every finite set `A`,
   `∑_{ρ ∈ Π(A)} μ(⊥, ρ) · (-1)^{|ρ|} = (-1)^{|A|} · |A|!`.
   Proved via the falling-factorial polynomial identity
   `∑_{ρ ∈ Π(A)} μ(⊥, ρ) · X^{|ρ|} = ∏_{j=0}^{|A|-1} (X - j)`
   (verified at all `X = m : ℕ` by counting injective colorings) evaluated at `X = -1`.

2. **Exact Bilinear Selberg Kernel Factorization (`selbergKernel`, `selbergForm`,
   `selberg_kernel_entry`, `selberg_bilinear_kernel_factorization`, `mobiusBot_top_eq`)**:
   With `mobiusDivisorRow S π = 1_{isBlockUnion π S} (-1)^{|blocksIn π S|}` and
   `Q_Sel(μ_{Π_K}; λ) = ∑_{π ∈ Π_K} μ(⊥, π) · (∑_S mobiusDivisorRow S π · λ_S)²`,
   we prove:
   - `C_K(S₁, S₂) = 1_{|S₁ ∩ S₂| ≤ 1} · 1_{|[K] \ (S₁ ∪ S₂)| ≤ 1} · (-1)^{|S₁ ∆ S₂|} · |S₁ \ S₂|! · |S₂ \ S₁|!`
   - `Q_Sel(μ_{Π_K}; λ) = ∑_{S₁, S₂} λ_{S₁} λ_{S₂} C_K(S₁, S₂)`
   - Corollary (`mobiusBot_top_eq`): `μ_{Π_K}(⊥, ⊤) = (-1)^{K - 1} (K - 1)!` for all `K ≥ 1`.

3. **Balanced Vanishing for `θ < 1/2` (`selberg_balanced_vanishing_below_half`)**:
   If `x : Fin K → ℚ` has `x_i ≥ 0`, `∑ x_i = 1`, `∀ i, x_i ≤ x_max < 1 - 2θ`, then for any
   weight `λ` supported on `{S : x(S) ≤ θ}`, every active pair `(S₁, S₂)` satisfies
   `|[K] \ (S₁ ∪ S₂)| ≥ 2`, hence `C_K(S₁, S₂) = 0` and `Q_Sel(μ_{Π_K}; λ) = 0` identically.

4. **Balanced Closed Form for `θ > 1/2` & Explicit Non-Vanishing at `K = 3, 4, 5`
   (`selberg_affine_balanced_closed_form`, `selberg_balanced_nonzero`,
   `selberg_rank3_balanced_nonzero`, `selberg_rank4_balanced_nonzero`,
   `selberg_rank5_balanced_nonzero`, `selberg_b5_balanced_nonzero`)**:
   Whenever `0 < θ < 1` and `∀ i, 0 ≤ x_i ≤ 2θ - 1`, for `λ_S = 1_{x(S) ≤ θ} (1 - c · x(S)/θ)`,
   `Q_Sel(μ_{Π_K}; λ) = (-1)^{K - 1} (K - 1)! · (1 - (c/θ - 1)²)`.
   In particular, at `K = 5`, `θ = 5/8`, `c = 1` (both symmetric `x_i = 1/5` and `B₅(5/8)`),
   `Q_Sel = 384 / 25 ≠ 0`.

Scope: 100% finite combinatorics, polynomial algebra, and exact rational arithmetic;
zero analytic assumptions, `0 sorry`, `0 native_decide`, standard axioms only.

@domain ParityBarriers
@role obstruction
@status verified
@requires TwinPrimes.ParityBarriers.MobiusDegreeObstruction, TwinPrimes.ParityBarriers.MobiusSelbergThreshold, Mathlib.Data.Fintype.CardEmbedding, Mathlib.Data.Nat.Factorial.Basic, Mathlib.Algebra.Polynomial.Roots, Mathlib.Algebra.Polynomial.Eval.Defs, Mathlib.Data.Finset.SymmDiff, Mathlib.Tactic.Ring, Mathlib.Tactic.Linarith, Mathlib.Tactic.NormNum
@provides selberg_atom_sign_identity, selberg_atom_sign_identity_fin, selbergKernel, selbergForm, selberg_kernel_entry, selberg_bilinear_kernel_factorization, mobiusBot_top_eq, selberg_balanced_vanishing_below_half, selbergLinearWeight, selberg_affine_balanced_closed_form, selberg_balanced_nonzero, selberg_rank3_balanced_nonzero, selberg_rank4_balanced_nonzero, selberg_rank5_balanced_nonzero, selberg_b5_balanced_nonzero
@combines-with TwinPrimes.ParityBarriers.MobiusDegreeObstruction, TwinPrimes.ParityBarriers.MobiusSelbergThreshold, TwinPrimes.ParityBarriers.RankKPeelingBound, TwinPrimes.ParityBarriers.Rank5LowerBound
-/

namespace TwinPrimes.ParityBarriers.SelbergPiKObstruction

open scoped BigOperators Nat symmDiff
open Classical
open TwinPrimes.ParityBarriers.MobiusDegreeObstruction
open TwinPrimes.ParityBarriers.MobiusSelbergThreshold

noncomputable section

/-! ### 1. Fundamental Selberg Sign Identity on an Atom -/

private lemma card_quotient_fun_eq_filter_le {α : Type*} [Fintype α]
    (ρ : Setoid α) (m : ℕ) :
    Fintype.card (Quotient ρ → Fin m) =
      (Finset.univ.filter fun f : α → Fin m => ρ ≤ Setoid.ker f).card := by
  have e : (Quotient ρ → Fin m) ≃ {f : α → Fin m // ρ ≤ Setoid.ker f} :=
    { toFun := fun g =>
        ⟨fun a => g (Quotient.mk ρ a),
          fun {a b} hab => congrArg g (Quotient.sound hab)⟩
      invFun := fun f => Quotient.lift f.1 (fun _ _ hab => f.2 hab)
      left_inv := fun g => funext fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]

private lemma setoid_ker_eq_bot_iff_injective {α β : Type*} (f : α → β) :
    Setoid.ker f = ⊥ ↔ Function.Injective f := by
  constructor
  · intro h a b hab
    have hrel : (Setoid.ker f) a b := hab
    rw [h] at hrel
    exact hrel
  · intro hinj
    apply Setoid.ext
    intro a b
    exact ⟨fun hab => hinj hab, fun hab => by rw [hab]⟩

private lemma sum_mobiusBot_mul_pow_nat {α : Type*} [Fintype α] [Fintype (Setoid α)] (m : ℕ) :
    ∑ ρ : Setoid α, mobiusBot ρ * (m : ℤ) ^ Fintype.card (Quotient ρ) =
      (m.descFactorial (Fintype.card α) : ℤ) := by
  have hpow : ∀ ρ : Setoid α,
      (m : ℤ) ^ Fintype.card (Quotient ρ) =
        ∑ f : α → Fin m, if ρ ≤ Setoid.ker f then (1 : ℤ) else 0 := by
    intro ρ
    have hc : (m : ℕ) ^ Fintype.card (Quotient ρ) = Fintype.card (Quotient ρ → Fin m) := by
      rw [Fintype.card_fun, Fintype.card_fin]
    have hcast : (m : ℤ) ^ Fintype.card (Quotient ρ) =
        ((m ^ Fintype.card (Quotient ρ) : ℕ) : ℤ) := by norm_cast
    rw [hcast, hc, card_quotient_fun_eq_filter_le, Finset.card_filter]
    push_cast
    rfl
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : α → Fin m,
      (∑ ρ : Setoid α, mobiusBot ρ * if ρ ≤ Setoid.ker f then (1 : ℤ) else 0) =
        if Function.Injective f then (1 : ℤ) else 0 := by
    intro f
    have hfilt :
        (∑ ρ : Setoid α, mobiusBot ρ * if ρ ≤ Setoid.ker f then (1 : ℤ) else 0) =
          ∑ ρ ∈ lowerSet (Setoid.ker f), mobiusBot ρ := by
      rw [lowerSet, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hle : ρ ≤ Setoid.ker f <;> simp [hle]
    rw [hfilt, sum_mobiusBot_lowerSet]
    by_cases hinj : Function.Injective f
    · have hbot : Setoid.ker f = ⊥ := (setoid_ker_eq_bot_iff_injective f).mpr hinj
      simp [hbot, hinj]
    · have hnbot : Setoid.ker f ≠ ⊥ := fun h => hinj ((setoid_ker_eq_bot_iff_injective f).mp h)
      simp [hnbot, hinj]
  simp_rw [hinner]
  have hemb :
      (Finset.univ.filter fun f : α → Fin m => Function.Injective f).card =
        Fintype.card (α ↪ Fin m) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun f => ⟨f.1, f.2⟩
        invFun := fun f => ⟨f.1, f.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => DFunLike.ext _ _ fun _ => rfl }
  have hcard_int :
      (∑ f : α → Fin m, if Function.Injective f then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun f : α → Fin m => Function.Injective f).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard_int, hemb, Fintype.card_embedding_eq, Fintype.card_fin]

private lemma prod_range_sub_nat (m : ℕ) : ∀ n : ℕ,
    ∏ j ∈ Finset.range n, ((m : ℤ) - (j : ℤ)) = (m.descFactorial n : ℤ)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_range_sub_nat m n, Nat.descFactorial_succ]
    by_cases h : n ≤ m
    · have hsub : (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ) := by omega
      rw [hsub]
      push_cast
      ring
    · have hlt : m < n := Nat.lt_of_not_le h
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
      simp

private lemma prod_range_neg_one_sub : ∀ n : ℕ,
    ∏ j ∈ Finset.range n, ((-1 : ℤ) - (j : ℤ)) = (-1 : ℤ) ^ n * (n ! : ℤ)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_range_neg_one_sub n, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- **Fundamental Selberg Sign Identity on an Atom**:
For any finite type `α`, summing `μ_{Π(α)}(⊥, ρ) · (-1)^{|ρ|}` over all partitions `ρ ∈ Π(α)`
equals `(-1)^{|α|} · |α|!`. -/
theorem selberg_atom_sign_identity (α : Type*) [Fintype α] [Fintype (Setoid α)] :
    ∑ ρ : Setoid α, mobiusBot ρ * (-1 : ℤ) ^ Fintype.card (Quotient ρ) =
      (-1 : ℤ) ^ Fintype.card α * ((Fintype.card α)! : ℤ) := by
  let P : Polynomial ℤ :=
    ∑ ρ : Setoid α, Polynomial.C (mobiusBot ρ) * Polynomial.X ^ Fintype.card (Quotient ρ)
  let Q : Polynomial ℤ :=
    ∏ j ∈ Finset.range (Fintype.card α), (Polynomial.X - Polynomial.C (j : ℤ))
  have heval_nat : ∀ m : ℕ, P.eval (m : ℤ) = Q.eval (m : ℤ) := by
    intro m
    simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sum_mobiusBot_mul_pow_nat (α := α) m, prod_range_sub_nat m (Fintype.card α)]
  have hinf : Set.Infinite {x : ℤ | P.eval x = Q.eval x} := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Nat.cast_injective)
    rintro x ⟨m, rfl⟩
    exact heval_nat m
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q hinf
  have hneg1 := congrArg (fun p : Polynomial ℤ => p.eval (-1)) hPQ
  simp only [P, Q, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hneg1
  rw [hneg1, prod_range_neg_one_sub (Fintype.card α)]

/-- Specialization of `selberg_atom_sign_identity` to `Fin n`. -/
theorem selberg_atom_sign_identity_fin (n : ℕ) :
    ∑ ρ : Setoid (Fin n), mobiusBot ρ * (-1 : ℤ) ^ Fintype.card (Quotient ρ) =
      (-1 : ℤ) ^ n * (n ! : ℤ) := by
  simpa [Fintype.card_fin] using selberg_atom_sign_identity (Fin n)

/-! ### 2. Poset Möbius Invariance and Bilinear Selberg Kernel Factorization -/

private lemma mobiusBot_orderIso {P Q : Type*}
    [Fintype P] [PartialOrder P] [OrderBot P]
    [Fintype Q] [PartialOrder Q] [OrderBot Q]
    (e : P ≃o Q) (p : P) :
    mobiusBot (e p) = mobiusBot p := by
  have hfun : (fun x : P => mobiusBot (e x)) = mobiusBot := by
    refine mobiusBot_unique (fun x : P => mobiusBot (e x)) fun σ => ?_
    have hbij :
        (∑ π ∈ lowerSet σ, mobiusBot (e π)) = ∑ τ ∈ lowerSet (e σ), mobiusBot τ := by
      refine Finset.sum_bij (fun π _ => e π) ?_ ?_ ?_ ?_
      · intro π hπ
        rw [lowerSet, Finset.mem_filter] at hπ ⊢
        exact ⟨Finset.mem_univ _, e.map_rel_iff.mpr hπ.2⟩
      · intro _ _ _ _ h
        exact e.injective h
      · intro τ hτ
        rw [lowerSet, Finset.mem_filter] at hτ
        refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
        rw [lowerSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, e.symm_apply_le.mpr hτ.2⟩
      · intro _ _
        rfl
    rw [hbij, sum_mobiusBot_lowerSet]
    have hbot : e σ = ⊥ ↔ σ = ⊥ := by
      rw [← OrderIso.map_bot e]
      exact e.injective.eq_iff
    by_cases hσ : σ = ⊥
    · have hσ' : e σ = ⊥ := hbot.mpr hσ
      simp [hσ]
    · have hσ' : e σ ≠ ⊥ := fun h => hσ (hbot.mp h)
      simp [hσ, hσ']
  exact congrFun hfun p

private lemma mobiusBot_prod {P Q : Type*}
    [Fintype P] [PartialOrder P] [OrderBot P]
    [Fintype Q] [PartialOrder Q] [OrderBot Q]
    (p : P) (q : Q) :
    mobiusBot (p, q) = mobiusBot p * mobiusBot q := by
  have hfun : (fun x : P × Q => mobiusBot x.1 * mobiusBot x.2) = mobiusBot := by
    refine mobiusBot_unique (fun x : P × Q => mobiusBot x.1 * mobiusBot x.2) fun σ => ?_
    have hset : lowerSet σ = lowerSet σ.1 ×ˢ lowerSet σ.2 := by
      ext ⟨a, b⟩
      simp [lowerSet, Prod.le_def]
    rw [hset, Finset.sum_product, ← Finset.sum_mul_sum, sum_mobiusBot_lowerSet,
      sum_mobiusBot_lowerSet]
    by_cases h1 : σ.1 = ⊥ <;> by_cases h2 : σ.2 = ⊥
    · have hbot : σ = ⊥ := Prod.ext h1 h2
      simp [hbot]
    · have hnbot : σ ≠ ⊥ := fun h => h2 (congrArg Prod.snd h)
      simp [h1, h2, hnbot]
    · have hnbot : σ ≠ ⊥ := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hnbot]
    · have hnbot : σ ≠ ⊥ := fun h => h1 (congrArg Prod.fst h)
      simp [h1, h2, hnbot]
  exact (congrFun hfun (p, q)).symm

private local instance lowerSubtypeOrderBot {P : Type*} [PartialOrder P] [OrderBot P] (τ : P) :
    OrderBot {p : P // p ≤ τ} where
  bot := ⟨⊥, bot_le⟩
  bot_le _ := bot_le

private lemma mobiusBot_subtype_le {P : Type*} [Fintype P] [PartialOrder P] [OrderBot P]
    (τ : P) (π : {p : P // p ≤ τ}) :
    mobiusBot π = mobiusBot π.1 := by
  have hfun : (fun x : {p : P // p ≤ τ} => mobiusBot x.1) = mobiusBot := by
    refine mobiusBot_unique (fun x : {p : P // p ≤ τ} => mobiusBot x.1) fun σ => ?_
    have hbij :
        (∑ x ∈ lowerSet σ, mobiusBot x.1) = ∑ y ∈ lowerSet σ.1, mobiusBot y := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        rw [lowerSet, Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2⟩
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro y hy
        rw [lowerSet, Finset.mem_filter] at hy
        refine ⟨⟨y, le_trans hy.2 σ.2⟩, ?_, rfl⟩
        rw [lowerSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hy.2⟩
      · intro _ _
        rfl
    rw [hbij, sum_mobiusBot_lowerSet]
    have hbot : σ = ⊥ ↔ σ.1 = ⊥ := Subtype.ext_iff
    by_cases hσ : σ = ⊥
    · have hσ' : σ.1 = ⊥ := hbot.mp hσ
      simp [hσ]
    · have hσ' : σ.1 ≠ ⊥ := fun h => hσ (hbot.mpr h)
      simp [hσ, hσ']
  exact (congrFun hfun π).symm

private lemma sum_mobiusBot_univ_setoid (β : Type*) [Fintype β] [Fintype (Setoid β)] :
    ∑ ρ : Setoid β, mobiusBot ρ = if Fintype.card β ≤ 1 then 1 else 0 := by
  have htop : (∑ ρ : Setoid β, mobiusBot ρ) = ∑ ρ ∈ lowerSet (⊤ : Setoid β), mobiusBot ρ := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ρ
    simp [lowerSet]
  rw [htop, sum_mobiusBot_lowerSet]
  have hiff : (⊤ : Setoid β) = ⊥ ↔ Fintype.card β ≤ 1 := by
    rw [Fintype.card_le_one_iff_subsingleton]
    constructor
    · intro h
      refine ⟨fun a b => ?_⟩
      have hrel : (⊤ : Setoid β) a b := trivial
      rw [h] at hrel
      exact hrel
    · intro _
      apply Setoid.ext
      intro a b
      simp [Subsingleton.elim a b]
  by_cases hcard : Fintype.card β ≤ 1
  · have hbot : (⊤ : Setoid β) = ⊥ := hiff.mpr hcard
    simp [hcard, hbot]
  · have hnbot : (⊤ : Setoid β) ≠ ⊥ := fun h => hcard (hiff.mp h)
    simp [hcard, hnbot]

/-- The four disjoint Venn regions of `(S₁, S₂)` on `Fin K`:
`0 ↦ S₁ ∩ S₂`, `1 ↦ S₁ \ S₂`, `2 ↦ S₂ \ S₁`, `3 ↦ [K] \ (S₁ ∪ S₂)`. -/
def vennRegion {K : ℕ} (S₁ S₂ : Finset (Fin K)) : Fin 4 → Finset (Fin K)
  | ⟨0, _⟩ => S₁ ∩ S₂
  | ⟨1, _⟩ => S₁ \ S₂
  | ⟨2, _⟩ => S₂ \ S₁
  | ⟨3, _⟩ => Finset.univ \ (S₁ ∪ S₂)

private lemma vennRegion_cover {K : ℕ} (S₁ S₂ : Finset (Fin K)) (i : Fin K) :
    ∃ a : Fin 4, i ∈ vennRegion S₁ S₂ a := by
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
  · exact ⟨0, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
  · exact ⟨1, Finset.mem_sdiff.mpr ⟨h1, h2⟩⟩
  · exact ⟨2, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
  · exact ⟨3, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim h1 h2⟩⟩

private lemma vennRegion_disjoint {K : ℕ} (S₁ S₂ : Finset (Fin K)) {a b : Fin 4}
    (hab : a ≠ b) {i : Fin K} (ha : i ∈ vennRegion S₁ S₂ a) (hb : i ∈ vennRegion S₁ S₂ b) :
    False := by
  fin_cases a <;> fin_cases b <;>
    simp only [vennRegion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_univ, true_and, not_or] at ha hb
  all_goals first | exact hab rfl | tauto

private lemma sigPartition_pair_iff_vennRegion {K : ℕ} (S₁ S₂ : Finset (Fin K)) (i j : Fin K) :
    sigPartition (pairFamily S₁ S₂) i j ↔
      ∃ a : Fin 4, i ∈ vennRegion S₁ S₂ a ∧ j ∈ vennRegion S₁ S₂ a := by
  rw [sigPartition_rel_iff]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := vennRegion_cover S₁ S₂ i
    refine ⟨a, ha, ?_⟩
    have h0 : i ∈ S₁ ↔ j ∈ S₁ := by simpa [pairFamily] using h ⟨0, by decide⟩
    have h1 : i ∈ S₂ ↔ j ∈ S₂ := by simpa [pairFamily] using h ⟨1, by decide⟩
    fin_cases a <;>
      simp only [vennRegion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_univ, true_and, not_or] at ha ⊢ <;> tauto
  · rintro ⟨a, ha, hb⟩ ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      fin_cases a <;>
        simp only [vennRegion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_univ, true_and, not_or] at ha hb <;>
        simp [pairFamily] <;> tauto
    | 1, _ =>
      fin_cases a <;>
        simp only [vennRegion, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_univ, true_and, not_or] at ha hb <;>
        simp [pairFamily] <;> tauto
    | _ + 2, hk => exact False.elim (by omega)

private def lowerSetIsoVenn {K : ℕ} (S₁ S₂ : Finset (Fin K)) :
    {π : Setoid (Fin K) // π ≤ sigPartition (pairFamily S₁ S₂)} ≃o
      (Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 0} ×
       Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 1} ×
       Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 2} ×
       Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 3}) where
  toFun π :=
    (restrictU (vennRegion S₁ S₂ 0) π.1,
     restrictU (vennRegion S₁ S₂ 1) π.1,
     restrictU (vennRegion S₁ S₂ 2) π.1,
     restrictU (vennRegion S₁ S₂ 3) π.1)
  invFun ρ :=
    let getρ : (a : Fin 4) → Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ a}
      | ⟨0, _⟩ => ρ.1
      | ⟨1, _⟩ => ρ.2.1
      | ⟨2, _⟩ => ρ.2.2.1
      | ⟨3, _⟩ => ρ.2.2.2
    ⟨{ r := fun i j =>
        ∃ (a : Fin 4) (hi : i ∈ vennRegion S₁ S₂ a) (hj : j ∈ vennRegion S₁ S₂ a),
          getρ a ⟨i, hi⟩ ⟨j, hj⟩
       iseqv := by
         refine ⟨?_, ?_, ?_⟩
         · intro i
           obtain ⟨a, hi⟩ := vennRegion_cover S₁ S₂ i
           exact ⟨a, hi, hi, (getρ a).iseqv.refl ⟨i, hi⟩⟩
         · rintro i j ⟨a, hi, hj, hij⟩
           exact ⟨a, hj, hi, (getρ a).iseqv.symm hij⟩
         · rintro i j k ⟨a, hi, hj1, hij⟩ ⟨b, hj2, hk, hjk⟩
           by_cases hab : a = b
           · subst hab
             exact ⟨a, hi, hk, (getρ a).iseqv.trans hij hjk⟩
           · exact False.elim (vennRegion_disjoint S₁ S₂ hab hj1 hj2) },
      fun {i j} ⟨a, hi, hj, _⟩ => (sigPartition_pair_iff_vennRegion S₁ S₂ i j).mpr ⟨a, hi, hj⟩⟩
  left_inv π := by
    ext i j
    constructor
    · rintro ⟨a, hi, hj, hij⟩
      fin_cases a <;> exact hij
    · intro hij
      obtain ⟨a, hi, hj⟩ := (sigPartition_pair_iff_vennRegion S₁ S₂ i j).mp (π.2 hij)
      fin_cases a
      · exact ⟨0, hi, hj, hij⟩
      · exact ⟨1, hi, hj, hij⟩
      · exact ⟨2, hi, hj, hij⟩
      · exact ⟨3, hi, hj, hij⟩
  right_inv ρ := by
    rcases ρ with ⟨ρ₀, ρ₁, ρ₂, ρ₃⟩
    ext ⟨i, hi⟩ ⟨j, hj⟩
    · constructor
      · rintro ⟨b, hi', hj', hij⟩
        by_cases hab : (0 : Fin 4) = b
        · subst hab; exact hij
        · exact False.elim (vennRegion_disjoint S₁ S₂ hab hi hi')
      · intro hij; exact ⟨0, hi, hj, hij⟩
    · constructor
      · rintro ⟨b, hi', hj', hij⟩
        by_cases hab : (1 : Fin 4) = b
        · subst hab; exact hij
        · exact False.elim (vennRegion_disjoint S₁ S₂ hab hi hi')
      · intro hij; exact ⟨1, hi, hj, hij⟩
    · constructor
      · rintro ⟨b, hi', hj', hij⟩
        by_cases hab : (2 : Fin 4) = b
        · subst hab; exact hij
        · exact False.elim (vennRegion_disjoint S₁ S₂ hab hi hi')
      · intro hij; exact ⟨2, hi, hj, hij⟩
    · constructor
      · rintro ⟨b, hi', hj', hij⟩
        by_cases hab : (3 : Fin 4) = b
        · subst hab; exact hij
        · exact False.elim (vennRegion_disjoint S₁ S₂ hab hi hi')
      · intro hij; exact ⟨3, hi, hj, hij⟩
  map_rel_iff' := by
    intro π₁ π₂
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ i j hij
      obtain ⟨a, hi, hj⟩ := (sigPartition_pair_iff_vennRegion S₁ S₂ i j).mp (π₁.2 hij)
      fin_cases a
      · exact h0 (x := ⟨i, hi⟩) (y := ⟨j, hj⟩) hij
      · exact h1 (x := ⟨i, hi⟩) (y := ⟨j, hj⟩) hij
      · exact h2 (x := ⟨i, hi⟩) (y := ⟨j, hj⟩) hij
      · exact h3 (x := ⟨i, hi⟩) (y := ⟨j, hj⟩) hij
    · intro h
      exact ⟨fun x y hxy => h hxy, fun x y hxy => h hxy,
        fun x y hxy => h hxy, fun x y hxy => h hxy⟩

private lemma blocksIn_card_eq_card_quotient_restrictU {K : ℕ} (π : Setoid (Fin K))
    (U : Finset (Fin K)) :
    (blocksIn π U).card = Fintype.card (Quotient (restrictU U π)) := by
  rw [← Fintype.card_coe (blocksIn π U)]
  let e : Quotient (restrictU U π) ≃ {q : Quotient π // q ∈ blocksIn π U} :=
    { toFun := Quotient.lift
        (fun x : {i : Fin K // i ∈ U} =>
          (⟨Quotient.mk π x.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, x.2, rfl⟩⟩ :
            {q : Quotient π // q ∈ blocksIn π U}))
        (fun _ _ hxy => Subtype.ext (Quotient.sound hxy))
      invFun := fun q =>
        let a := Classical.choose (Finset.mem_filter.mp q.2).2
        let ha := (Classical.choose_spec (Finset.mem_filter.mp q.2).2).1
        Quotient.mk (restrictU U π) ⟨a, ha⟩
      left_inv := fun q => Quotient.inductionOn q fun x => by
        dsimp
        have hmem : Quotient.mk π x.1 ∈ blocksIn π U :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, x.2, rfl⟩
        have hspec := Classical.choose_spec (Finset.mem_filter.mp hmem).2
        exact @Quotient.sound _ (restrictU U π) _ _ (@Quotient.exact _ π _ _ hspec.2)
      right_inv := fun q => by
        dsimp
        have hspec := Classical.choose_spec (Finset.mem_filter.mp q.2).2
        exact Subtype.ext hspec.2 }
  exact Fintype.card_congr e.symm

private lemma blocksIn_union {K : ℕ} (π : Setoid (Fin K)) (U V : Finset (Fin K)) :
    blocksIn π (U ∪ V) = blocksIn π U ∪ blocksIn π V := by
  ext q
  simp only [blocksIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨a, haU | haV, rfl⟩
    · exact Or.inl ⟨a, haU, rfl⟩
    · exact Or.inr ⟨a, haV, rfl⟩
  · rintro (⟨a, haU, rfl⟩ | ⟨a, haV, rfl⟩)
    · exact ⟨a, Or.inl haU, rfl⟩
    · exact ⟨a, Or.inr haV, rfl⟩

private lemma isBlockUnion_vennRegion {K : ℕ} (S₁ S₂ : Finset (Fin K))
    (π : Setoid (Fin K)) (hπ : π ≤ sigPartition (pairFamily S₁ S₂)) (a : Fin 4) :
    isBlockUnion π (vennRegion S₁ S₂ a) := by
  intro i j hij
  obtain ⟨b, hi, hj⟩ := (sigPartition_pair_iff_vennRegion S₁ S₂ i j).mp (hπ hij)
  constructor
  · intro ha
    by_cases hab : a = b
    · subst hab; exact hj
    · exact False.elim (vennRegion_disjoint S₁ S₂ hab ha hi)
  · intro ha
    by_cases hab : a = b
    · subst hab; exact hi
    · exact False.elim (vennRegion_disjoint S₁ S₂ hab ha hj)

private lemma blocksIn_disjoint_of_le_sig {K : ℕ} (S₁ S₂ : Finset (Fin K))
    (π : Setoid (Fin K)) (hπ : π ≤ sigPartition (pairFamily S₁ S₂))
    {a b : Fin 4} (hab : a ≠ b) :
    Disjoint (blocksIn π (vennRegion S₁ S₂ a)) (blocksIn π (vennRegion S₁ S₂ b)) := by
  rw [Finset.disjoint_left]
  intro q hqa hqb
  rcases (Finset.mem_filter.mp hqa).2 with ⟨i, hi, rfl⟩
  rcases (Finset.mem_filter.mp hqb).2 with ⟨j, hj, hq⟩
  have hij : π i j := Quotient.exact hq.symm
  obtain ⟨c, hic, hjc⟩ := (sigPartition_pair_iff_vennRegion S₁ S₂ i j).mp (hπ hij)
  by_cases hac : a = c
  · subst hac
    exact vennRegion_disjoint S₁ S₂ hab hjc hj
  · exact vennRegion_disjoint S₁ S₂ hac hi hic

private lemma blocksIn_card_S1 {K : ℕ} (S₁ S₂ : Finset (Fin K))
    (π : Setoid (Fin K)) (hπ : π ≤ sigPartition (pairFamily S₁ S₂)) :
    (blocksIn π S₁).card =
      Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 0) π)) +
        Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 1) π)) := by
  have hS1 : S₁ = vennRegion S₁ S₂ 0 ∪ vennRegion S₁ S₂ 1 := by
    ext i
    simp only [vennRegion, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  nth_rw 1 [hS1]
  rw [blocksIn_union, Finset.card_union_of_disjoint
    (blocksIn_disjoint_of_le_sig S₁ S₂ π hπ (by decide))]
  rw [blocksIn_card_eq_card_quotient_restrictU π (vennRegion S₁ S₂ 0),
    blocksIn_card_eq_card_quotient_restrictU π (vennRegion S₁ S₂ 1)]

private lemma blocksIn_card_S2 {K : ℕ} (S₁ S₂ : Finset (Fin K))
    (π : Setoid (Fin K)) (hπ : π ≤ sigPartition (pairFamily S₁ S₂)) :
    (blocksIn π S₂).card =
      Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 0) π)) +
        Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 2) π)) := by
  have hS2 : S₂ = vennRegion S₁ S₂ 0 ∪ vennRegion S₁ S₂ 2 := by
    ext i
    simp only [vennRegion, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  nth_rw 1 [hS2]
  rw [blocksIn_union, Finset.card_union_of_disjoint
    (blocksIn_disjoint_of_le_sig S₁ S₂ π hπ (by decide))]
  rw [blocksIn_card_eq_card_quotient_restrictU π (vennRegion S₁ S₂ 0),
    blocksIn_card_eq_card_quotient_restrictU π (vennRegion S₁ S₂ 2)]

/-- Explicit closed-form entry `C_K(S₁, S₂)` of the bilinear Selberg `Λ²` kernel on `Π_K`:
`C_K(S₁, S₂) = 1_{|S₁ ∩ S₂| ≤ 1} · 1_{|[K] \ (S₁ ∪ S₂)| ≤ 1} · (-1)^{|S₁ ∆ S₂|} · |S₁ \ S₂|! · |S₂ \ S₁|!`. -/
def selbergKernel (K : ℕ) (S₁ S₂ : Finset (Fin K)) : ℤ :=
  if (S₁ ∩ S₂).card ≤ 1 ∧ (Finset.univ \ (S₁ ∪ S₂)).card ≤ 1 then
    (-1 : ℤ) ^ (S₁ ∆ S₂).card * ((S₁ \ S₂).card ! : ℤ) * ((S₂ \ S₁).card ! : ℤ)
  else 0

/-- Genuine Selberg `Λ²` quadratic form paired with `μ_{Π_K}(⊥, ·)`:
`Q_Sel(μ_{Π_K}; λ) = ∑_{π ∈ Π_K} μ_{Π_K}(⊥, π) · (∑_S mobiusDivisorRow S π · λ_S)²`. -/
def selbergForm {K : ℕ} {R : Type*} [CommRing R] (lam : Finset (Fin K) → R) : R :=
  ∑ π : Setoid (Fin K), (mobiusBot π : R) *
    (∑ S : Finset (Fin K), (mobiusDivisorRow S π : R) * lam S) ^ 2

/-- **Exact Bilinear Selberg Kernel Entry Theorem**:
For all `S₁, S₂ ⊆ Fin K`,
`∑_{π ∈ Π_K} μ_{Π_K}(⊥, π) · mobiusDivisorRow S₁ π · mobiusDivisorRow S₂ π = C_K(S₁, S₂)`. -/
theorem selberg_kernel_entry (K : ℕ) (S₁ S₂ : Finset (Fin K)) :
    ∑ π : Setoid (Fin K), mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π =
      selbergKernel K S₁ S₂ := by
  let τ := sigPartition (pairFamily S₁ S₂)
  have hiff_bu : ∀ π : Setoid (Fin K),
      (isBlockUnion π S₁ ∧ isBlockUnion π S₂) ↔ π ≤ τ := by
    intro π
    rw [← all_isBlockUnion_iff_le_sigPartition π (pairFamily S₁ S₂)]
    constructor
    · rintro ⟨h1, h2⟩ ⟨k, hk⟩
      match k, hk with
      | 0, _ => exact h1
      | 1, _ => exact h2
      | _ + 2, hk => exact False.elim (by omega)
    · intro hall
      exact ⟨by simpa [pairFamily] using hall ⟨0, by decide⟩,
             by simpa [pairFamily] using hall ⟨1, by decide⟩⟩
  have hrestrict :
      (∑ π : Setoid (Fin K), mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π) =
        ∑ π : {p : Setoid (Fin K) // p ≤ τ},
          mobiusBot π.1 *
            (-1 : ℤ) ^ Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 1) π.1)) *
            (-1 : ℤ) ^ Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 2) π.1)) := by
    have h1 :
        (∑ π : Setoid (Fin K), mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π) =
          ∑ π ∈ lowerSet τ, mobiusBot π *
            ((-1 : ℤ) ^ (blocksIn π S₁).card * (-1 : ℤ) ^ (blocksIn π S₂).card) := by
      rw [lowerSet, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases hle : π ≤ τ
      · obtain ⟨hb1, hb2⟩ := (hiff_bu π).mpr hle
        simp [mobiusDivisorRow, hb1, hb2, hle, mul_assoc]
      · have hnot : ¬ (isBlockUnion π S₁ ∧ isBlockUnion π S₂) :=
          fun h => hle ((hiff_bu π).mp h)
        by_cases hb1 : isBlockUnion π S₁
        · have hb2 : ¬ isBlockUnion π S₂ := fun h2 => hnot ⟨hb1, h2⟩
          simp [mobiusDivisorRow, hb1, hb2, hle]
        · simp [mobiusDivisorRow, hb1, hle]
    have hcoe_sum :
        (∑ π ∈ lowerSet τ, mobiusBot π *
          ((-1 : ℤ) ^ (blocksIn π S₁).card * (-1 : ℤ) ^ (blocksIn π S₂).card)) =
          ∑ π : {p : Setoid (Fin K) // p ≤ τ},
            mobiusBot π.1 *
              ((-1 : ℤ) ^ (blocksIn π.1 S₁).card * (-1 : ℤ) ^ (blocksIn π.1 S₂).card) := by
      refine Finset.sum_bij (fun π hπ => ⟨π, (Finset.mem_filter.mp hπ).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro ⟨π, hπ⟩ _; exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩, rfl⟩
      · intro _ _; rfl
    rw [h1, hcoe_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [blocksIn_card_S1 S₁ S₂ π.1 π.2, blocksIn_card_S2 S₁ S₂ π.1 π.2]
    set n0 := Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 0) π.1))
    set n1 := Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 1) π.1))
    set n2 := Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 2) π.1))
    have htwo : (-1 : ℤ) ^ (n0 + n1) * (-1 : ℤ) ^ (n0 + n2) = (-1 : ℤ) ^ n1 * (-1 : ℤ) ^ n2 := by
      rw [pow_add, pow_add]
      calc ((-1 : ℤ) ^ n0 * (-1 : ℤ) ^ n1) * ((-1 : ℤ) ^ n0 * (-1 : ℤ) ^ n2)
          = ((-1 : ℤ) ^ n0 * (-1 : ℤ) ^ n0) * ((-1 : ℤ) ^ n1 * (-1 : ℤ) ^ n2) := by ring
        _ = (-1 : ℤ) ^ (n0 + n0) * ((-1 : ℤ) ^ n1 * (-1 : ℤ) ^ n2) := by rw [pow_add]
        _ = (-1 : ℤ) ^ (2 * n0) * ((-1 : ℤ) ^ n1 * (-1 : ℤ) ^ n2) := by ring_nf
        _ = 1 * ((-1 : ℤ) ^ n1 * (-1 : ℤ) ^ n2) := by simp [pow_mul]
        _ = (-1 : ℤ) ^ n1 * (-1 : ℤ) ^ n2 := one_mul _
    rw [htwo, mul_assoc]
  rw [hrestrict]
  let e := lowerSetIsoVenn S₁ S₂
  have hreidx :
      (∑ π : {p : Setoid (Fin K) // p ≤ τ},
        mobiusBot π.1 *
          (-1 : ℤ) ^ Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 1) π.1)) *
          (-1 : ℤ) ^ Fintype.card (Quotient (restrictU (vennRegion S₁ S₂ 2) π.1))) =
        ∑ ρ : (Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 0} ×
                Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 1} ×
                Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 2} ×
                Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 3}),
          (mobiusBot ρ.1 * mobiusBot ρ.2.1 * mobiusBot ρ.2.2.1 * mobiusBot ρ.2.2.2) *
            (-1 : ℤ) ^ Fintype.card (Quotient ρ.2.1) *
            (-1 : ℤ) ^ Fintype.card (Quotient ρ.2.2.1) := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun π => ?_
    have hmob : mobiusBot π.1 =
        mobiusBot (e π).1 * mobiusBot (e π).2.1 * mobiusBot (e π).2.2.1 * mobiusBot (e π).2.2.2 := by
      rw [← mobiusBot_subtype_le τ π, ← mobiusBot_orderIso e π,
        mobiusBot_prod, mobiusBot_prod, mobiusBot_prod]
      ring
    rw [hmob]
    rfl
  rw [hreidx]
  have hfactor :
      (∑ ρ : (Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 0} ×
              Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 1} ×
              Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 2} ×
              Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 3}),
        (mobiusBot ρ.1 * mobiusBot ρ.2.1 * mobiusBot ρ.2.2.1 * mobiusBot ρ.2.2.2) *
          (-1 : ℤ) ^ Fintype.card (Quotient ρ.2.1) *
          (-1 : ℤ) ^ Fintype.card (Quotient ρ.2.2.1)) =
        (∑ ρ₀ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 0}, mobiusBot ρ₀) *
          (∑ ρ₁ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 1},
            mobiusBot ρ₁ * (-1 : ℤ) ^ Fintype.card (Quotient ρ₁)) *
          (∑ ρ₂ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 2},
            mobiusBot ρ₂ * (-1 : ℤ) ^ Fintype.card (Quotient ρ₂)) *
          (∑ ρ₃ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 3}, mobiusBot ρ₃) := by
    have hrearr : ∀
        (ρ₀ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 0})
        (ρ₁ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 1})
        (ρ₂ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 2})
        (ρ₃ : Setoid {i : Fin K // i ∈ vennRegion S₁ S₂ 3}),
        (mobiusBot ρ₀ * mobiusBot ρ₁ * mobiusBot ρ₂ * mobiusBot ρ₃) *
          (-1 : ℤ) ^ Fintype.card (Quotient ρ₁) *
          (-1 : ℤ) ^ Fintype.card (Quotient ρ₂) =
          mobiusBot ρ₀ *
            ((mobiusBot ρ₁ * (-1 : ℤ) ^ Fintype.card (Quotient ρ₁)) *
              ((mobiusBot ρ₂ * (-1 : ℤ) ^ Fintype.card (Quotient ρ₂)) *
                mobiusBot ρ₃)) := fun _ _ _ _ => by ring
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hrearr, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hfactor, sum_mobiusBot_univ_setoid, sum_mobiusBot_univ_setoid,
    selberg_atom_sign_identity, selberg_atom_sign_identity]
  simp only [Fintype.card_coe]
  dsimp [vennRegion, selbergKernel]
  have hsymm : (S₁ ∆ S₂).card = (S₁ \ S₂).card + (S₂ \ S₁).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [hsymm, pow_add]
  by_cases h11 : (S₁ ∩ S₂).card ≤ 1 <;> by_cases h00 : (Finset.univ \ (S₁ ∪ S₂)).card ≤ 1
  · simp [h11, h00]; ring
  · simp [h11, h00]
  · simp [h11, h00]
  · simp [h11, h00]

/-- **Exact Bilinear Selberg Kernel Factorization**:
For any commutative ring `R` and any weight `λ : Finset (Fin K) → R`,
`Q_Sel(μ_{Π_K}; λ) = ∑_{S₁, S₂} λ_{S₁} λ_{S₂} C_K(S₁, S₂)`. -/
theorem selberg_bilinear_kernel_factorization {K : ℕ} {R : Type*} [CommRing R]
    (lam : Finset (Fin K) → R) :
    selbergForm lam =
      ∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
        lam S₁ * lam S₂ * (selbergKernel K S₁ S₂ : R) := by
  unfold selbergForm
  have hsq : ∀ π : Setoid (Fin K),
      (mobiusBot π : R) * (∑ S : Finset (Fin K), (mobiusDivisorRow S π : R) * lam S) ^ 2 =
        ∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
          lam S₁ * lam S₂ *
            ((mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π : ℤ) : R) := by
    intro π
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    push_cast
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap2 :
      (∑ S₁ : Finset (Fin K), ∑ π : Setoid (Fin K), ∑ S₂ : Finset (Fin K),
        lam S₁ * lam S₂ *
          ((mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π : ℤ) : R)) =
        ∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K), ∑ π : Setoid (Fin K),
          lam S₁ * lam S₂ *
            ((mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π : ℤ) : R) := by
    refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
  rw [← Finset.mul_sum, ← Int.cast_sum, selberg_kernel_entry]

private lemma erase_mk_eq_empty_iff {K : ℕ} (i₀ : Fin K) (π : Setoid (Fin K)) :
    (Finset.univ : Finset (Quotient π)).erase (Quotient.mk π i₀) = ∅ ↔ π = ⊤ := by
  constructor
  · intro hQ
    apply Setoid.ext
    intro a b
    have hmem : ∀ x : Fin K, Quotient.mk π x = Quotient.mk π i₀ := by
      intro x
      by_contra hne
      have hx : Quotient.mk π x ∈ (Finset.univ : Finset (Quotient π)).erase (Quotient.mk π i₀) :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [hQ] at hx
      exact Finset.notMem_empty _ hx
    have hab : π a b := Quotient.exact ((hmem a).trans (hmem b).symm)
    simp [hab]
  · intro htop
    ext q
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
      not_not]
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    apply Quotient.sound
    rw [htop]
    trivial

private lemma sum_mobiusDivisorRow_containing {K : ℕ} (i₀ : Fin K) (π : Setoid (Fin K)) :
    (∑ S : Finset (Fin K), if i₀ ∈ S then mobiusDivisorRow S π else 0) =
      if π = ⊤ then -1 else 0 := by
  let Q' : Finset (Quotient π) := (Finset.univ : Finset (Quotient π)).erase (Quotient.mk π i₀)
  have hfilt :
      (∑ S : Finset (Fin K), if i₀ ∈ S then mobiusDivisorRow S π else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => i₀ ∈ S ∧ isBlockUnion π S),
          (-1 : ℤ) ^ (blocksIn π S).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i₀ ∈ S <;> by_cases hbu : isBlockUnion π S <;> simp [mobiusDivisorRow, hi, hbu]
  rw [hfilt]
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => i₀ ∈ S ∧ isBlockUnion π S),
        (-1 : ℤ) ^ (blocksIn π S).card) =
        ∑ C' ∈ Q'.powerset, (-1 : ℤ) ^ (C'.card + 1) := by
    refine Finset.sum_bij (fun S _ => (blocksIn π S).erase (Quotient.mk π i₀)) ?_ ?_ ?_ ?_
    · intro S hS
      rcases (Finset.mem_filter.mp hS).2 with ⟨hi₀, _⟩
      rw [Finset.mem_powerset]
      intro q hq
      have hne : q ≠ Quotient.mk π i₀ := (Finset.mem_erase.mp hq).1
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rcases (Finset.mem_filter.mp hS₁).2 with ⟨hi1, hbu1⟩
      rcases (Finset.mem_filter.mp hS₂).2 with ⟨hi2, hbu2⟩
      have hm1 : Quotient.mk π i₀ ∈ blocksIn π S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, hi1, rfl⟩
      have hm2 : Quotient.mk π i₀ ∈ blocksIn π S₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, hi2, rfl⟩
      have heq' : blocksIn π S₁ = blocksIn π S₂ := by
        rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq]
      rw [← unionOfBlocks_blocksIn π hbu1, ← unionOfBlocks_blocksIn π hbu2, heq']
    · intro C' hC'
      refine ⟨unionOfBlocks π (insert (Quotient.mk π i₀) C'), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, isBlockUnion_unionOfBlocks π _⟩
        simp only [unionOfBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, true_or]
      · rw [blocksIn_unionOfBlocks]
        have hnot : Quotient.mk π i₀ ∉ C' := fun h =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hC' h)).1 rfl
        exact Finset.erase_insert hnot
    · intro S hS
      rcases (Finset.mem_filter.mp hS).2 with ⟨hi₀, _⟩
      have hm : Quotient.mk π i₀ ∈ blocksIn π S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, hi₀, rfl⟩
      rw [Finset.card_erase_add_one hm]
  rw [hbij]
  have hpow : (∑ C' ∈ Q'.powerset, (-1 : ℤ) ^ (C'.card + 1)) =
      - ∑ C' ∈ Q'.powerset, (-1 : ℤ) ^ C'.card := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun C' _ => ?_
    rw [pow_succ, mul_neg_one]
  rw [hpow, sum_powerset_neg_one_pow]
  by_cases htop : π = ⊤
  · have hQ : Q' = ∅ := (erase_mk_eq_empty_iff i₀ π).mpr htop
    simp [htop, hQ]
  · have hQ : Q' ≠ ∅ := fun h => htop ((erase_mk_eq_empty_iff i₀ π).mp h)
    simp [htop, hQ]

/-- **Exact Value of `μ_{Π_K}(⊥, ⊤)` (`K ≥ 1`)**:
`mobiusBot (⊤ : Setoid (Fin K)) = (-1)^{K - 1} · (K - 1)!`, proved directly from the
bilinear kernel `C_K(S, ∅)`. -/
theorem mobiusBot_top_eq {K : ℕ} (hK : 1 ≤ K) :
    mobiusBot (⊤ : Setoid (Fin K)) = (-1 : ℤ) ^ (K - 1) * ((K - 1)! : ℤ) := by
  let i₀ : Fin K := ⟨0, hK⟩
  have hLHS :
      (∑ π : Setoid (Fin K), mobiusBot π *
        (∑ S : Finset (Fin K), if i₀ ∈ S then mobiusDivisorRow S π else 0)) =
        - mobiusBot (⊤ : Setoid (Fin K)) := by
    simp_rw [sum_mobiusDivisorRow_containing i₀]
    simp
  have hRHS :
      (∑ π : Setoid (Fin K), mobiusBot π *
        (∑ S : Finset (Fin K), if i₀ ∈ S then mobiusDivisorRow S π else 0)) =
        ∑ S : Finset (Fin K), if i₀ ∈ S then selbergKernel K S ∅ else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hi : i₀ ∈ S
    · simp only [hi, ↓reduceIte]
      have h0 : ∀ π : Setoid (Fin K), mobiusDivisorRow ∅ π = 1 := by
        intro π
        have hbu : isBlockUnion π (∅ : Finset (Fin K)) := fun _ _ _ => by simp
        have hbl : blocksIn π (∅ : Finset (Fin K)) = ∅ := by
          ext q; simp [blocksIn]
        simp [mobiusDivisorRow, hbu, hbl]
      have hker := selberg_kernel_entry K S ∅
      simp_rw [h0, mul_one] at hker
      exact hker
    · simp [hi]
  have hsum_ker :
      (∑ S : Finset (Fin K), if i₀ ∈ S then selbergKernel K S ∅ else 0) =
        selbergKernel K Finset.univ ∅ +
          ∑ j ∈ Finset.univ.erase i₀, selbergKernel K (Finset.univ.erase j) ∅ := by
    have hsplit :
        (Finset.univ.filter fun S : Finset (Fin K) =>
          i₀ ∈ S ∧ (Finset.univ \ (S ∪ ∅)).card ≤ 1) =
          insert Finset.univ ((Finset.univ.erase i₀).image fun j => Finset.univ.erase j) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty,
        Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hi₀, hcard⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
        · left
          have hemp : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp h0
          ext a
          simp only [Finset.mem_univ, iff_true]
          by_contra ha
          have ha' : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩
          rw [hemp] at ha'
          exact Finset.notMem_empty _ ha'
        · right
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          have hjmem : j ∈ Finset.univ \ S := by rw [hj]; exact Finset.mem_singleton_self j
          have hjnot : j ∉ S := (Finset.mem_sdiff.mp hjmem).2
          have hjne : j ≠ i₀ := fun heq => hjnot (heq ▸ hi₀)
          refine ⟨j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩, ?_⟩
          ext a
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hane
            by_contra ha
            exact hane (Finset.mem_singleton.mp
              (hj ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩))
          · intro ha heq
            exact hjnot (heq ▸ ha)
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨Finset.mem_univ _, by simp⟩
        · have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          refine ⟨Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩, ?_⟩
          have hsdiff : Finset.univ \ Finset.univ.erase j = {j} := by
            ext a
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, and_true,
              true_and, not_not, Finset.mem_singleton]
          rw [hsdiff, Finset.card_singleton]
    have hfilt :
        (∑ S : Finset (Fin K), if i₀ ∈ S then selbergKernel K S ∅ else 0) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) =>
            i₀ ∈ S ∧ (Finset.univ \ (S ∪ ∅)).card ≤ 1), selbergKernel K S ∅ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Finset.union_empty]
      by_cases hi : i₀ ∈ S
      · by_cases hc : (Finset.univ \ S).card ≤ 1
        · simp [hi, hc]
        · have hker0 : selbergKernel K S ∅ = 0 := by
            simp [selbergKernel, hc]
          simp [hi, hc, hker0]
      · simp [hi]
    rw [hfilt, hsplit, Finset.sum_insert]
    · rw [Finset.sum_image]
      intro a _ b _ hab
      dsimp only at hab
      by_contra hne
      have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [← hab] at ha_mem
      exact (Finset.mem_erase.mp ha_mem).1 rfl
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have hnot : j ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ j
      rw [← hj] at hnot
      exact (Finset.mem_erase.mp hnot).1 rfl
  have hker_univ : selbergKernel K Finset.univ ∅ = (-1 : ℤ) ^ K * (K ! : ℤ) := by
    have hsymm : (Finset.univ : Finset (Fin K)) ∆ ∅ = Finset.univ := by
      ext a; simp [Finset.mem_symmDiff]
    unfold selbergKernel
    rw [hsymm]
    simp [Finset.card_univ, Fintype.card_fin]
  have hker_erase : ∀ j : Fin K,
      selbergKernel K (Finset.univ.erase j) ∅ = (-1 : ℤ) ^ (K - 1) * ((K - 1)! : ℤ) := by
    intro j
    have hcard_erase : (Finset.univ.erase j).card = K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hsdiff : Finset.univ \ (Finset.univ.erase j ∪ ∅) = {j} := by
      ext a
      simp only [Finset.union_empty, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
        and_true, true_and, not_not, Finset.mem_singleton]
    have hsymm : Finset.univ.erase j ∆ ∅ = Finset.univ.erase j := by simp
    unfold selbergKernel
    rw [hsdiff, hsymm, Finset.card_singleton]
    simp [hcard_erase]
  have hcomb :
      selbergKernel K Finset.univ ∅ +
        ∑ j ∈ Finset.univ.erase i₀, selbergKernel K (Finset.univ.erase j) ∅ =
        - ((-1 : ℤ) ^ (K - 1) * ((K - 1)! : ℤ)) := by
    rw [hker_univ]
    have hconst :
        (∑ j ∈ Finset.univ.erase i₀, selbergKernel K (Finset.univ.erase j) ∅) =
          ((K - 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (K - 1) * ((K - 1)! : ℤ)) := by
      refine (Finset.sum_congr rfl fun j _ => hker_erase j).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    have hKeq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
    have hfact : (K ! : ℤ) = (K : ℤ) * ((K - 1)! : ℤ) := by
      have hnat : K ! = K * (K - 1)! := (Nat.mul_factorial_pred (n := K) (by omega)).symm
      exact_mod_cast hnat
    have hpow : (-1 : ℤ) ^ K = - ((-1 : ℤ) ^ (K - 1)) := by
      conv_lhs => rw [hKeq, pow_succ]
      ring
    rw [hfact, hpow, Nat.cast_sub hK, Nat.cast_one]
    ring
  have htot := hLHS.symm.trans (hRHS.trans (hsum_ker.trans hcomb))
  linarith

/-! ### 3. Balanced Vanishing for `θ < 1/2` -/

/-- **Balanced Vanishing Theorem for `θ < 1/2`**:
If `x : Fin K → ℚ` has `x_i ≥ 0`, `∑ x_i = 1`, and `∀ i, x_i ≤ x_max < 1 - 2θ`, then for any
weight `λ : Finset (Fin K) → R` supported on `{S : ∑_{i ∈ S} x_i ≤ θ}`, every active pair
`(S₁, S₂)` satisfies `|[K] \ (S₁ ∪ S₂)| ≥ 2`, so `C_K(S₁, S₂) = 0` and
`Q_Sel(μ_{Π_K}; λ) = 0` identically. -/
theorem selberg_balanced_vanishing_below_half {K : ℕ} {R : Type*} [CommRing R]
    (x : Fin K → ℚ) (x_max θ : ℚ)
    (hnonneg : ∀ i : Fin K, 0 ≤ x i)
    (hsum : ∑ i : Fin K, x i = 1)
    (hmax : ∀ i : Fin K, x i ≤ x_max)
    (hθ : x_max < 1 - 2 * θ)
    (lam : Finset (Fin K) → R)
    (hsupp : ∀ S : Finset (Fin K), θ < ∑ i ∈ S, x i → lam S = 0) :
    selbergForm lam = 0 := by
  rw [selberg_bilinear_kernel_factorization lam]
  refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun S₂ _ => ?_
  by_cases h1 : θ < ∑ i ∈ S₁, x i
  · rw [hsupp S₁ h1, zero_mul, zero_mul]
  · by_cases h2 : θ < ∑ i ∈ S₂, x i
    · rw [hsupp S₂ h2, mul_zero, zero_mul]
    · push Not at h1 h2
      have hunion : ∑ i ∈ S₁ ∪ S₂, x i ≤ ∑ i ∈ S₁, x i + ∑ i ∈ S₂, x i := by
        have hEq : ∑ i ∈ S₁ ∪ S₂, x i + ∑ i ∈ S₁ ∩ S₂, x i = ∑ i ∈ S₁, x i + ∑ i ∈ S₂, x i :=
          Finset.sum_union_inter
        have hnn : 0 ≤ ∑ i ∈ S₁ ∩ S₂, x i := Finset.sum_nonneg fun i _ => hnonneg i
        linarith
      have hlt : ∑ i ∈ S₁ ∪ S₂, x i < 1 - x_max := by linarith
      obtain ⟨i, j, hij, hi, hj⟩ :=
        complement_ge_two_of_sum_lt_one_sub_max x x_max (S₁ ∪ S₂) hsum hmax hlt
      have hsub : ({i, j} : Finset (Fin K)) ⊆ Finset.univ \ (S₁ ∪ S₂) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
      have hcard : 2 ≤ (Finset.univ \ (S₁ ∪ S₂)).card := by
        have h2c : ({i, j} : Finset (Fin K)).card = 2 := Finset.card_pair hij
        exact h2c ▸ Finset.card_le_card hsub
      have hnotle : ¬ (Finset.univ \ (S₁ ∪ S₂)).card ≤ 1 := by omega
      have hker : selbergKernel K S₁ S₂ = 0 := by simp [selbergKernel, hnotle]
      rw [hker, Int.cast_zero, mul_zero]

/-! ### 4. Balanced Closed Form for `θ > 1/2` and Explicit Non-Vanishing at `K = 3, 4, 5` -/

/-- Standard affine linear Selberg sieve weight `λ_S = 1_{x(S) ≤ θ} · (1 - c · x(S) / θ)`. -/
def selbergLinearWeight {K : ℕ} (x : Fin K → ℚ) (θ c : ℚ) (S : Finset (Fin K)) : ℚ :=
  if ∑ i ∈ S, x i ≤ θ then 1 - c * (∑ i ∈ S, x i) / θ else 0

private lemma sum_mobiusDivisorRow_const_one {K : ℕ} (hK : 1 ≤ K) (π : Setoid (Fin K)) :
    ∑ S : Finset (Fin K), mobiusDivisorRow S π = 0 := by
  have hfilt :
      (∑ S : Finset (Fin K), mobiusDivisorRow S π) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => isBlockUnion π S),
          (-1 : ℤ) ^ (blocksIn π S).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rfl
  rw [hfilt]
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => isBlockUnion π S),
        (-1 : ℤ) ^ (blocksIn π S).card) =
        ∑ C ∈ (Finset.univ : Finset (Quotient π)).powerset, (-1 : ℤ) ^ C.card := by
    refine Finset.sum_bij (fun S _ => blocksIn π S) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← unionOfBlocks_blocksIn π h1, ← unionOfBlocks_blocksIn π h2, heq]
    · intro C _
      exact ⟨unionOfBlocks π C,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, isBlockUnion_unionOfBlocks π C⟩,
        blocksIn_unionOfBlocks π C⟩
    · intro _ _
      rfl
  rw [hbij, sum_powerset_neg_one_pow]
  have hne : (Finset.univ : Finset (Quotient π)) ≠ ∅ := by
    intro hemp
    have hmem : Quotient.mk π ⟨0, hK⟩ ∈ (Finset.univ : Finset (Quotient π)) := Finset.mem_univ _
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  simp [hne]

private lemma sum_mobiusDivisorRow_linear {K : ℕ} (hK : 1 ≤ K)
    (x : Fin K → ℚ) (hsum : ∑ i : Fin K, x i = 1) (θ c : ℚ) (π : Setoid (Fin K)) :
    (∑ S : Finset (Fin K), (mobiusDivisorRow S π : ℚ) * (1 - c * (∑ i ∈ S, x i) / θ)) =
      if π = ⊤ then c / θ else 0 := by
  have hsplit :
      (∑ S : Finset (Fin K), (mobiusDivisorRow S π : ℚ) * (1 - c * (∑ i ∈ S, x i) / θ)) =
        (∑ S : Finset (Fin K), (mobiusDivisorRow S π : ℚ)) -
          (c / θ) * ∑ S : Finset (Fin K), (mobiusDivisorRow S π : ℚ) * ∑ i ∈ S, x i := by
    have hterm : ∀ S : Finset (Fin K),
        (mobiusDivisorRow S π : ℚ) * (1 - c * (∑ i ∈ S, x i) / θ) =
          (mobiusDivisorRow S π : ℚ) -
            (c / θ) * ((mobiusDivisorRow S π : ℚ) * ∑ i ∈ S, x i) := fun S => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have h1 : (∑ S : Finset (Fin K), (mobiusDivisorRow S π : ℚ)) = 0 := by
    rw [← Int.cast_sum, sum_mobiusDivisorRow_const_one hK π, Int.cast_zero]
  have h2 :
      (∑ S : Finset (Fin K), (mobiusDivisorRow S π : ℚ) * ∑ i ∈ S, x i) =
        if π = ⊤ then -1 else 0 := by
    have hswap :
        (∑ S : Finset (Fin K), (mobiusDivisorRow S π : ℚ) * ∑ i ∈ S, x i) =
          ∑ i : Fin K, x i *
            ∑ S : Finset (Fin K), if i ∈ S then (mobiusDivisorRow S π : ℚ) else 0 := by
      have hite : ∀ S : Finset (Fin K),
          (mobiusDivisorRow S π : ℚ) * ∑ i ∈ S, x i =
            ∑ i : Fin K, x i * (if i ∈ S then (mobiusDivisorRow S π : ℚ) else 0) := by
        intro S
        rw [Finset.mul_sum]
        symm
        calc (∑ i : Fin K, x i * (if i ∈ S then (mobiusDivisorRow S π : ℚ) else 0))
            = ∑ i : Fin K, if i ∈ S then (mobiusDivisorRow S π : ℚ) * x i else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i ∈ S <;> simp [hi, mul_comm]
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin K => i ∈ S),
                (mobiusDivisorRow S π : ℚ) * x i := by
                rw [← Finset.sum_filter]
          _ = ∑ i ∈ S, (mobiusDivisorRow S π : ℚ) * x i := by
                congr 1; ext i; simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hinner : ∀ i : Fin K,
        (∑ S : Finset (Fin K), if i ∈ S then (mobiusDivisorRow S π : ℚ) else 0) =
          if π = ⊤ then (-1 : ℚ) else 0 := by
      intro i
      have hcast :
          (∑ S : Finset (Fin K), if i ∈ S then (mobiusDivisorRow S π : ℚ) else 0) =
            ((∑ S : Finset (Fin K), if i ∈ S then mobiusDivisorRow S π else 0 : ℤ) : ℚ) := by
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hi : i ∈ S <;> simp [hi]
      rw [hcast, sum_mobiusDivisorRow_containing i π]
      by_cases htop : π = ⊤ <;> simp [htop]
    simp_rw [hinner, ← Finset.sum_mul, hsum, one_mul]
  rw [h1, h2, zero_sub]
  by_cases htop : π = ⊤ <;> simp [htop]

/-- **Balanced Closed Form for `θ > 1/2`**:
For all `K ≥ 1`, `0 < θ < 1`, and `x : Fin K → ℚ` with `x_i ≥ 0`, `∑ x_i = 1`, and
`∀ i, x_i ≤ 2θ - 1`, the Selberg quadratic form on the affine weight
`λ_S = 1_{x(S) ≤ θ} (1 - c · x(S)/θ)` evaluates exactly to:
`Q_Sel(μ_{Π_K}; λ) = (-1)^{K - 1} · (K - 1)! · (1 - (c/θ - 1)²)`. -/
theorem selberg_affine_balanced_closed_form {K : ℕ} (hK : 1 ≤ K)
    (x : Fin K → ℚ) (θ c : ℚ)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hnonneg : ∀ i : Fin K, 0 ≤ x i)
    (hsum : ∑ i : Fin K, x i = 1)
    (hbal : ∀ i : Fin K, x i ≤ 2 * θ - 1) :
    selbergForm (selbergLinearWeight x θ c) =
      (-1 : ℚ) ^ (K - 1) * ((K - 1)! : ℚ) * (1 - (c / θ - 1) ^ 2) := by
  let lam' : Finset (Fin K) → ℚ := fun S => 1 - c * (∑ i ∈ S, x i) / θ
  let r : Finset (Fin K) → ℚ := fun S => if θ < ∑ i ∈ S, x i then lam' S else 0
  have hdecomp : selbergLinearWeight x θ c = fun S => lam' S - r S := by
    funext S
    by_cases hle : ∑ i ∈ S, x i ≤ θ
    · have hnot : ¬ θ < ∑ i ∈ S, x i := not_lt.mpr hle
      simp [selbergLinearWeight, lam', r, hle, hnot]
    · have hlt : θ < ∑ i ∈ S, x i := lt_of_not_ge hle
      simp [selbergLinearWeight, lam', r, hle, hlt]
  have hQ_expand :
      selbergForm (selbergLinearWeight x θ c) =
        selbergForm lam' -
          2 * (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
            lam' S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ)) +
          (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
            r S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ)) := by
    rw [hdecomp, selberg_bilinear_kernel_factorization (fun S => lam' S - r S),
      selberg_bilinear_kernel_factorization lam']
    have hsplit : ∀ S₁ S₂ : Finset (Fin K),
        (lam' S₁ - r S₁) * (lam' S₂ - r S₂) * (selbergKernel K S₁ S₂ : ℚ) =
          lam' S₁ * lam' S₂ * (selbergKernel K S₁ S₂ : ℚ) -
            lam' S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ) -
            r S₁ * lam' S₂ * (selbergKernel K S₁ S₂ : ℚ) +
            r S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ) := fun S₁ S₂ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsymm_ker : ∀ S₁ S₂ : Finset (Fin K), selbergKernel K S₁ S₂ = selbergKernel K S₂ S₁ := by
      intro S₁ S₂
      simp only [selbergKernel, Finset.inter_comm, Finset.union_comm, symmDiff_comm]
      ring_nf
    have hcross :
        (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
          r S₁ * lam' S₂ * (selbergKernel K S₁ S₂ : ℚ)) =
          ∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
            lam' S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₂ _ => Finset.sum_congr rfl fun S₁ _ => ?_
      rw [hsymm_ker S₁ S₂]
      ring
    rw [hcross]
    ring
  have hQ_lam' :
      selbergForm lam' = (mobiusBot (⊤ : Setoid (Fin K)) : ℚ) * (c / θ) ^ 2 := by
    unfold selbergForm
    dsimp only [lam']
    simp_rw [sum_mobiusDivisorRow_linear hK x hsum θ c]
    rw [Finset.sum_eq_single (⊤ : Setoid (Fin K))]
    · simp
    · intro π _ hne
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  have hcross_sum :
      (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
        lam' S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ)) =
        -(mobiusBot (⊤ : Setoid (Fin K)) : ℚ) * (c / θ) * (1 - c / θ) := by
    have hS1_sum : ∀ S₂ : Finset (Fin K),
        (∑ S₁ : Finset (Fin K), lam' S₁ * (selbergKernel K S₁ S₂ : ℚ)) =
          (mobiusBot (⊤ : Setoid (Fin K)) : ℚ) * (c / θ) * (mobiusDivisorRow S₂ ⊤ : ℚ) := by
      intro S₂
      have hswap :
          (∑ S₁ : Finset (Fin K), lam' S₁ * (selbergKernel K S₁ S₂ : ℚ)) =
            ∑ π : Setoid (Fin K), (mobiusBot π : ℚ) *
              (∑ S₁ : Finset (Fin K), (mobiusDivisorRow S₁ π : ℚ) * lam' S₁) *
              (mobiusDivisorRow S₂ π : ℚ) := by
        have hker : ∀ S₁ : Finset (Fin K),
            (selbergKernel K S₁ S₂ : ℚ) =
              ∑ π : Setoid (Fin K),
                ((mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π : ℤ) : ℚ) := by
          intro S₁
          rw [← Int.cast_sum, selberg_kernel_entry]
        simp_rw [hker, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        have hrhs :
            (∑ S₁ : Finset (Fin K), (mobiusBot π : ℚ) * ((mobiusDivisorRow S₁ π : ℚ) * lam' S₁)) *
              (mobiusDivisorRow S₂ π : ℚ) =
              ∑ S₁ : Finset (Fin K), lam' S₁ *
                ((mobiusBot π * mobiusDivisorRow S₁ π * mobiusDivisorRow S₂ π : ℤ) : ℚ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun S₁ _ => ?_
          push_cast
          ring
        exact hrhs.symm
      rw [hswap]
      dsimp only [lam']
      simp_rw [sum_mobiusDivisorRow_linear hK x hsum θ c]
      rw [Finset.sum_eq_single (⊤ : Setoid (Fin K))]
      · simp
      · intro π _ hne
        simp [hne]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have hrearr :
        (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
          lam' S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ)) =
          ∑ S₂ : Finset (Fin K), r S₂ *
            (∑ S₁ : Finset (Fin K), lam' S₁ * (selbergKernel K S₁ S₂ : ℚ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ => ?_
      ring
    rw [hrearr]
    simp_rw [hS1_sum]
    have htop_only :
        (∑ S₂ : Finset (Fin K),
          r S₂ * ((mobiusBot (⊤ : Setoid (Fin K)) : ℚ) * (c / θ) *
            (mobiusDivisorRow S₂ ⊤ : ℚ))) =
          r Finset.univ * ((mobiusBot (⊤ : Setoid (Fin K)) : ℚ) * (c / θ) *
            (mobiusDivisorRow (Finset.univ : Finset (Fin K)) ⊤ : ℚ)) := by
      refine Finset.sum_eq_single (Finset.univ : Finset (Fin K)) ?_
        (fun h => False.elim (h (Finset.mem_univ _)))
      intro S₂ _ hne
      by_cases hbu : isBlockUnion (⊤ : Setoid (Fin K)) S₂
      · by_cases hempty : S₂ = ∅
        · subst hempty
          have hr0 : r ∅ = 0 := by simp [r, not_lt.mpr (le_of_lt hθ_pos)]
          simp [hr0]
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
          exfalso
          apply hne
          ext b
          simp only [Finset.mem_univ, iff_true]
          exact (hbu a b trivial).mp ha
      · simp [mobiusDivisorRow, hbu]
    rw [htop_only]
    have hr_univ : r Finset.univ = 1 - c / θ := by
      simp [r, lam', hsum, hθ_lt]
    have hrow_univ : mobiusDivisorRow (Finset.univ : Finset (Fin K)) (⊤ : Setoid (Fin K)) = -1 := by
      have hbu : isBlockUnion (⊤ : Setoid (Fin K)) Finset.univ := fun _ _ _ => by simp
      have hcard : (blocksIn (⊤ : Setoid (Fin K)) Finset.univ).card = 1 := by
        rw [blocksIn_card_eq_card_quotient_restrictU (⊤ : Setoid (Fin K)) Finset.univ]
        have heq : (Finset.univ : Finset (Quotient (restrictU Finset.univ (⊤ : Setoid (Fin K))))) =
            {Quotient.mk _ ⟨⟨0, hK⟩, Finset.mem_univ _⟩} := by
          ext q
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          obtain ⟨a, rfl⟩ := Quotient.exists_rep q
          exact Quotient.sound trivial
        rw [← Finset.card_univ, heq, Finset.card_singleton]
      simp [mobiusDivisorRow, hbu, hcard]
    rw [hr_univ, hrow_univ]
    push_cast
    ring
  have hrr_zero :
      (∑ S₁ : Finset (Fin K), ∑ S₂ : Finset (Fin K),
        r S₁ * r S₂ * (selbergKernel K S₁ S₂ : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun S₂ _ => ?_
    by_cases h1 : θ < ∑ i ∈ S₁, x i
    · by_cases h2 : θ < ∑ i ∈ S₂, x i
      · by_cases h11 : (S₁ ∩ S₂).card ≤ 1
        · exfalso
          have hinter : ∑ i ∈ S₁ ∩ S₂, x i ≤ 2 * θ - 1 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h11 with h0 | h1c
            · have hemp : S₁ ∩ S₂ = ∅ := Finset.card_eq_zero.mp h0
              rw [hemp, Finset.sum_empty]
              have h0x := hnonneg ⟨0, hK⟩
              have hbal0 := hbal ⟨0, hK⟩
              linarith
            · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1c
              rw [ha, Finset.sum_singleton]
              exact hbal a
          have hunion : ∑ i ∈ S₁ ∪ S₂, x i ≤ 1 := by
            rw [← hsum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun i _ _ => hnonneg i
          have hEq : ∑ i ∈ S₁ ∪ S₂, x i + ∑ i ∈ S₁ ∩ S₂, x i =
              ∑ i ∈ S₁, x i + ∑ i ∈ S₂, x i := Finset.sum_union_inter
          linarith
        · have hker : selbergKernel K S₁ S₂ = 0 := by simp [selbergKernel, h11]
          rw [hker, Int.cast_zero, mul_zero]
      · have hr2 : r S₂ = 0 := by simp [r, h2]
        rw [hr2, mul_zero, zero_mul]
    · have hr1 : r S₁ = 0 := by simp [r, h1]
      rw [hr1, zero_mul, zero_mul]
  rw [hQ_expand, hQ_lam', hcross_sum, hrr_zero, mobiusBot_top_eq hK]
  push_cast
  ring

/-- **General Balanced Non-Vanishing Theorem (`θ > 1/2`)**:
Under the hypotheses of `selberg_affine_balanced_closed_form`, if `c ≠ 0` and `c ≠ 2 * θ`,
then `selbergForm (selbergLinearWeight x θ c) ≠ 0`. -/
theorem selberg_balanced_nonzero {K : ℕ} (hK : 1 ≤ K)
    (x : Fin K → ℚ) (θ c : ℚ)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (hnonneg : ∀ i : Fin K, 0 ≤ x i)
    (hsum : ∑ i : Fin K, x i = 1)
    (hbal : ∀ i : Fin K, x i ≤ 2 * θ - 1)
    (hc0 : c ≠ 0) (hc2 : c ≠ 2 * θ) :
    selbergForm (selbergLinearWeight x θ c) ≠ 0 := by
  rw [selberg_affine_balanced_closed_form hK x θ c hθ_pos hθ_lt hnonneg hsum hbal]
  have h1 : (-1 : ℚ) ^ (K - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : ((K - 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (1 - (c / θ - 1) ^ 2) ≠ 0 := by
    intro heq
    have hsq : (c / θ - 1) ^ 2 = 1 := by linarith
    have hfac : (c / θ - 2) * (c / θ) = 0 := by
      calc (c / θ - 2) * (c / θ) = (c / θ - 1) ^ 2 - 1 := by ring
        _ = 0 := by rw [hsq, sub_self]
    rcases mul_eq_zero.mp hfac with hA | hB
    · apply hc2
      have hdiv : c / θ = 2 := sub_eq_zero.mp hA
      exact (div_eq_iff (ne_of_gt hθ_pos)).mp hdiv
    · apply hc0
      exact (div_eq_zero_iff.mp hB).resolve_right (ne_of_gt hθ_pos)
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- Explicit Rank-3 balanced evaluation (`K = 3`, `x = (1/3, 1/3, 1/3)`, `θ = 2/3`, `c = 1`):
`Q_Sel = 3/2 ≠ 0`. -/
theorem selberg_rank3_balanced_nonzero :
    selbergForm (selbergLinearWeight (fun _ : Fin 3 => (1 / 3 : ℚ)) (2 / 3) 1) = (3 / 2 : ℚ) ∧
      selbergForm (selbergLinearWeight (fun _ : Fin 3 => (1 / 3 : ℚ)) (2 / 3) 1) ≠ 0 := by
  have heq :
      selbergForm (selbergLinearWeight (fun _ : Fin 3 => (1 / 3 : ℚ)) (2 / 3) 1) = (3 / 2 : ℚ) := by
    rw [selberg_affine_balanced_closed_form (by decide) _ (2 / 3) 1 (by norm_num) (by norm_num)
      (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num)]
    norm_num [Nat.factorial]
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Explicit Rank-4 balanced evaluation (`K = 4`, `x = (1/4, 1/4, 1/4, 1/4)`, `θ = 5/8`, `c = 1`):
`Q_Sel = -96/25 ≠ 0`. -/
theorem selberg_rank4_balanced_nonzero :
    selbergForm (selbergLinearWeight (fun _ : Fin 4 => (1 / 4 : ℚ)) (5 / 8) 1) = (-96 / 25 : ℚ) ∧
      selbergForm (selbergLinearWeight (fun _ : Fin 4 => (1 / 4 : ℚ)) (5 / 8) 1) ≠ 0 := by
  have heq :
      selbergForm (selbergLinearWeight (fun _ : Fin 4 => (1 / 4 : ℚ)) (5 / 8) 1) = (-96 / 25 : ℚ) := by
    rw [selberg_affine_balanced_closed_form (by decide) _ (5 / 8) 1 (by norm_num) (by norm_num)
      (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num)]
    norm_num [Nat.factorial]
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Explicit Rank-5 balanced non-vanishing (`K = 5`, symmetric `x = (1/5, ..., 1/5)`,
`θ = 5/8`, `c = 1`): `Q_Sel = 384/25 ≠ 0`. -/
theorem selberg_rank5_balanced_nonzero :
    selbergForm (selbergLinearWeight (fun _ : Fin 5 => (1 / 5 : ℚ)) (5 / 8) 1) = (384 / 25 : ℚ) ∧
      selbergForm (selbergLinearWeight (fun _ : Fin 5 => (1 / 5 : ℚ)) (5 / 8) 1) ≠ 0 := by
  have heq :
      selbergForm (selbergLinearWeight (fun _ : Fin 5 => (1 / 5 : ℚ)) (5 / 8) 1) = (384 / 25 : ℚ) := by
    rw [selberg_affine_balanced_closed_form (by decide) _ (5 / 8) 1 (by norm_num) (by norm_num)
      (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num)]
    norm_num [Nat.factorial]
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Explicit Rank-5 `B₅(5/8)` midpoint non-vanishing (`x = [185, 192, 197, 206, 220]/1000`,
`θ = 5/8`, `c = 1`): `Q_Sel = 384/25 ≠ 0`. -/
theorem selberg_b5_balanced_nonzero :
    let x : Fin 5 → ℚ := ![185 / 1000, 192 / 1000, 197 / 1000, 206 / 1000, 220 / 1000]
    selbergForm (selbergLinearWeight x (5 / 8) 1) = (384 / 25 : ℚ) ∧
      selbergForm (selbergLinearWeight x (5 / 8) 1) ≠ 0 := by
  intro x
  have hnonneg : ∀ i : Fin 5, 0 ≤ x i := fun i => by fin_cases i <;> norm_num [x]
  have hsum : ∑ i : Fin 5, x i = 1 := by simp [Fin.sum_univ_five, x]; norm_num
  have hbal : ∀ i : Fin 5, x i ≤ 2 * (5 / 8 : ℚ) - 1 := fun i => by
    fin_cases i <;> norm_num [x]
  have heq : selbergForm (selbergLinearWeight x (5 / 8) 1) = (384 / 25 : ℚ) := by
    rw [selberg_affine_balanced_closed_form (by decide) x (5 / 8) 1 (by norm_num) (by norm_num)
      hnonneg hsum hbal]
    norm_num [Nat.factorial]
  exact ⟨heq, by rw [heq]; norm_num⟩

#print axioms selberg_atom_sign_identity
#print axioms selberg_atom_sign_identity_fin
#print axioms selberg_kernel_entry
#print axioms selberg_bilinear_kernel_factorization
#print axioms mobiusBot_top_eq
#print axioms selberg_balanced_vanishing_below_half
#print axioms selberg_affine_balanced_closed_form
#print axioms selberg_balanced_nonzero
#print axioms selberg_rank3_balanced_nonzero
#print axioms selberg_rank4_balanced_nonzero
#print axioms selberg_rank5_balanced_nonzero
#print axioms selberg_b5_balanced_nonzero

end

end TwinPrimes.ParityBarriers.SelbergPiKObstruction
