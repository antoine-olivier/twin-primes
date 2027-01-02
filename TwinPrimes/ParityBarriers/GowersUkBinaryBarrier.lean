import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Gowers `U^K` Uniformity Does Not Control Binary Shift-2 Correlation

Formalizes the probabilistic block-lift counterexample on `ZMod (4 * M)`:

1. **4-block lift (`blockLift4`)**: given `g : ZMod M → ℤ`, define
   `blockLift4 g n := g ((n.val / 4 : ℕ) : ZMod M)` on `ZMod (4 * M)`.
2. **Exact binary shift-2 correlation identity (`binaryCorrTwo_blockLift4`)**:
   for any `{-1, +1}`-valued `g : ZMod M → ℤ`,
   `binaryCorrTwo (blockLift4 g) = 1/2 + (1/2) * binaryCorrOne g`.
3. **Nonnegativity of Gowers `U^K` powers (`gowersPow_nonneg`)**:
   for every `K ≥ 1` and `f : ZMod N → ℤ`, `0 ≤ gowersPow K f`.
4. **Walsh / hypercube expectation bound (`avgBool_gowersPow_blockLift4_le`)**:
   averaging over uniform `b : ZMod M → Bool` (mapped to `{-1, +1}` via `signOf`),
   `avgBool (fun b => gowersPow K (blockLift4 (signOf b))) ≤ (2^K - 1) / M`.
5. **Second-moment identity (`avgBool_binaryCorrOne_sq`)**:
   for `M ≥ 3`, `avgBool (fun b => (binaryCorrOne (signOf b)) ^ 2) = 1 / M`.
6. **Markov double-counting barrier (`uk_uniformity_does_not_control_binary_shift_two`)**:
   for all `K ≥ 2` and `M ≥ 16`, there exists `f : ZMod (4 * M) → ℤ` taking values in
   `{-1, +1}` such that `gowersPow K f < 4 * 2^K / M` while `binaryCorrTwo f > 1/4`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace TwinPrimes.ParityBarriers.GowersUkBinaryBarrier

open scoped BigOperators

/-- Map `Bool` to `{-1, +1} ⊆ ℤ`. -/
def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Pointwise `{-1, +1}`-valued lift of a Boolean configuration on `ZMod M`. -/
def signOf {M : ℕ} (b : ZMod M → Bool) : ZMod M → ℤ :=
  fun m => boolSign (b m)

/-- Predicate asserting that an integer-valued function takes values in `{-1, +1}`. -/
def IsSignValued {α : Type*} (f : α → ℤ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- 4-block lift `f_g(n) = g(⌊val(n) / 4⌋)` from `ZMod M` to `ZMod (4 * M)`. -/
def blockLift4 {M : ℕ} (g : ZMod M → ℤ) (n : ZMod (4 * M)) : ℤ :=
  g ((n.val / 4 : ℕ) : ZMod M)

/-- Shift-1 correlation `E_{m ∈ ZMod M}[g(m) g(m + 1)]`. -/
def binaryCorrOne {M : ℕ} [NeZero M] (g : ZMod M → ℤ) : ℚ :=
  (∑ m : ZMod M, (g m * g (m + 1) : ℚ)) / (M : ℚ)

/-- Shift-2 correlation `E_{n ∈ ZMod N}[f(n) f(n + 2)]`. -/
def binaryCorrTwo {N : ℕ} [NeZero N] (f : ZMod N → ℤ) : ℚ :=
  (∑ n : ZMod N, (f n * f (n + 2) : ℚ)) / (N : ℚ)

/-- Cube vertex `x + ω · h` in `ZMod N`. -/
def cubePoint {N K : ℕ} (x : ZMod N) (h : Fin K → ZMod N) (ω : Fin K → Bool) : ZMod N :=
  x + ∑ i : Fin K, if ω i then h i else 0

/-- Product `∏_{ω ∈ {0, 1}^K} f(x + ω · h)` over a `K`-dimensional cube. -/
def cubeProd {N K : ℕ} (f : ZMod N → ℤ) (x : ZMod N) (h : Fin K → ZMod N) : ℤ :=
  ∏ ω : Fin K → Bool, f (cubePoint x h ω)

/-- Gowers `U^K` norm raised to the `2^K`-th power on `ZMod N` for real/integer-valued `f`. -/
def gowersPow {N : ℕ} [NeZero N] (K : ℕ) (f : ZMod N → ℤ) : ℚ :=
  (∑ x : ZMod N, ∑ h : Fin K → ZMod N, (cubeProd f x h : ℚ)) / ((N : ℚ) ^ (K + 1))

/-- Uniform expectation over `b : ZMod M → Bool`. -/
def avgBool {M : ℕ} [NeZero M] (F : (ZMod M → Bool) → ℚ) : ℚ :=
  (∑ b : ZMod M → Bool, F b) / ((2 : ℚ) ^ M)

/-! ### Basic sign properties -/

private lemma isSignValued_signOf {M : ℕ} (b : ZMod M → Bool) : IsSignValued (signOf b) := by
  intro m
  unfold signOf boolSign
  cases b m <;> simp

private lemma isSignValued_blockLift4 {M : ℕ} {g : ZMod M → ℤ} (hg : IsSignValued g) :
    IsSignValued (blockLift4 g) :=
  fun _ => hg _

private lemma mul_self_of_isSignValued {α : Type*} {f : α → ℤ} (hf : IsSignValued f) (x : α) :
    f x * f x = 1 := by
  rcases hf x with h | h <;> simp [h]

private lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> rfl

private lemma cubeProd_le_one_of_isSignValued {N K : ℕ} {f : ZMod N → ℤ}
    (hf : IsSignValued f) (x : ZMod N) (h : Fin K → ZMod N) :
    cubeProd f x h ≤ 1 := by
  have hsign : ∀ s : Finset (Fin K → Bool),
      (∏ ω ∈ s, f (cubePoint x h ω)) = 1 ∨ (∏ ω ∈ s, f (cubePoint x h ω)) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hf (cubePoint x h a) with ha1 | ha1 <;> rcases ih with hs1 | hs1 <;> simp [ha1, hs1]
  unfold cubeProd
  rcases hsign Finset.univ with h1 | h1 <;> omega

/-! ### Block decomposition `ZMod M × Fin 4 ≃ ZMod (4 * M)` -/

private def zmod4MEquiv (M : ℕ) [NeZero M] : ZMod M × Fin 4 ≃ ZMod (4 * M) where
  toFun p := ((4 * p.1.val + p.2.val : ℕ) : ZMod (4 * M))
  invFun n := (((n.val / 4 : ℕ) : ZMod M), ⟨n.val % 4, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    have hM : 0 < M := NeZero.pos M
    have hp1 : p.1.val < M := ZMod.val_lt p.1
    have hp2 : p.2.val < 4 := p.2.isLt
    have hlt : 4 * p.1.val + p.2.val < 4 * M := by omega
    have hval : (((4 * p.1.val + p.2.val : ℕ) : ZMod (4 * M))).val = 4 * p.1.val + p.2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · simp only [hval]
      have hdiv : (4 * p.1.val + p.2.val) / 4 = p.1.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · simp only [hval]
      omega
  right_inv n := by
    have hM : 0 < M := NeZero.pos M
    have hn : n.val < 4 * M := ZMod.val_lt n
    have hdiv : n.val / 4 < M := by omega
    have hval : (((n.val / 4 : ℕ) : ZMod M)).val = n.val / 4 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv]
    simp only [hval]
    have hrec : 4 * (n.val / 4) + n.val % 4 = n.val := by omega
    rw [hrec, ZMod.natCast_zmod_val]

private lemma blockLift4_zmod4MEquiv {M : ℕ} [NeZero M] (g : ZMod M → ℤ)
    (m : ZMod M) (r : Fin 4) :
    blockLift4 g (zmod4MEquiv M (m, r)) = g m := by
  have hM : 0 < M := NeZero.pos M
  have hm : m.val < M := ZMod.val_lt m
  have hr : r.val < 4 := r.isLt
  have hlt : 4 * m.val + r.val < 4 * M := by omega
  unfold blockLift4 zmod4MEquiv
  simp only [Equiv.coe_fn_mk]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv : (4 * m.val + r.val) / 4 = m.val := by omega
  rw [hdiv, ZMod.natCast_zmod_val]

private lemma blockLift4_zmod4MEquiv_add_two {M : ℕ} [NeZero M] (g : ZMod M → ℤ)
    (m : ZMod M) (r : Fin 4) :
    blockLift4 g (zmod4MEquiv M (m, r) + 2) =
      if r.val < 2 then g m else g (m + 1) := by
  have hM : 0 < M := NeZero.pos M
  have hm : m.val < M := ZMod.val_lt m
  have hr : r.val < 4 := r.isLt
  unfold blockLift4 zmod4MEquiv
  simp only [Equiv.coe_fn_mk]
  have hcast : ((4 * m.val + r.val : ℕ) : ZMod (4 * M)) + (2 : ZMod (4 * M)) =
      ((4 * m.val + r.val + 2 : ℕ) : ZMod (4 * M)) := by
    push_cast
    rfl
  rw [hcast, ZMod.val_natCast]
  split_ifs with hlt2
  · have hlt : 4 * m.val + r.val + 2 < 4 * M := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hdiv : (4 * m.val + r.val + 2) / 4 = m.val := by omega
    rw [hdiv, ZMod.natCast_zmod_val]
  · by_cases hwrap : m.val + 1 < M
    · have hlt : 4 * m.val + r.val + 2 < 4 * M := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hdiv : (4 * m.val + r.val + 2) / 4 = m.val + 1 := by omega
      rw [hdiv]
      push_cast
      rw [ZMod.natCast_zmod_val]
    · have hm_eq : m.val + 1 = M := by omega
      have hmod : (4 * m.val + r.val + 2) % (4 * M) = r.val - 2 := by
        have heq : 4 * m.val + r.val + 2 = 4 * M + (r.val - 2) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hdiv : (r.val - 2) / 4 = 0 := by omega
      rw [hdiv]
      have hm1 : m + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val m]
        have : ((m.val : ℕ) : ZMod M) + 1 = ((m.val + 1 : ℕ) : ZMod M) := by push_cast; rfl
        rw [this, hm_eq, ZMod.natCast_self]
      rw [hm1]
      simp

/-- Exact identity for the binary shift-2 correlation of the 4-block lift. -/
theorem binaryCorrTwo_blockLift4 {M : ℕ} [NeZero M] (g : ZMod M → ℤ)
    (hg : IsSignValued g) :
    binaryCorrTwo (blockLift4 g) = (1 : ℚ) / 2 + ((1 : ℚ) / 2) * binaryCorrOne g := by
  have hM : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold binaryCorrTwo binaryCorrOne
  have hsum :
      (∑ n : ZMod (4 * M), ((blockLift4 g n : ℚ) * (blockLift4 g (n + 2) : ℚ))) =
      ∑ m : ZMod M, ∑ r : Fin 4,
        ((blockLift4 g (zmod4MEquiv M (m, r)) : ℚ) *
          (blockLift4 g (zmod4MEquiv M (m, r) + 2) : ℚ)) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (zmod4MEquiv M) _ _ (fun _ => rfl)).symm
  rw [hsum]
  have hinner : ∀ m : ZMod M,
      (∑ r : Fin 4,
        ((blockLift4 g (zmod4MEquiv M (m, r)) : ℚ) *
          (blockLift4 g (zmod4MEquiv M (m, r) + 2) : ℚ))) =
      2 + 2 * ((g m : ℚ) * (g (m + 1) : ℚ)) := by
    intro m
    rw [Fin.sum_univ_four]
    simp only [blockLift4_zmod4MEquiv, blockLift4_zmod4MEquiv_add_two,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : (0 : ℕ) < 2 := by omega
    have h1 : (1 : ℕ) < 2 := by omega
    have h2 : ¬ ((2 : ℕ) < 2) := by omega
    have h3 : ¬ ((3 : Fin 4).val < 2) := by decide
    have hsq : (g m : ℚ) * (g m : ℚ) = 1 := by
      exact_mod_cast mul_self_of_isSignValued hg m
    simp only [h0, h1, h2, h3, ↓reduceIte]
    rw [hsq]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  field_simp [hM]
  ring

/-! ### Nonnegativity of `gowersPow K f` for `K ≥ 1` -/

private def finSuccPiEquiv (α : Type*) (k : ℕ) :
    (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext
    · simp
    · simp

private lemma cubePoint_cons {N k : ℕ} (x h₀ : ZMod N) (h' : Fin k → ZMod N)
    (b : Bool) (ω' : Fin k → Bool) :
    cubePoint x (Fin.cons h₀ h') (Fin.cons b ω') =
      cubePoint (if b then x + h₀ else x) h' ω' := by
  unfold cubePoint
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases b <;> simp [add_assoc]

private lemma cubeProd_succ {N k : ℕ} (f : ZMod N → ℤ) (x h₀ : ZMod N)
    (h' : Fin k → ZMod N) :
    cubeProd f x (Fin.cons h₀ h') = cubeProd f x h' * cubeProd f (x + h₀) h' := by
  unfold cubeProd
  rw [Fintype.prod_equiv (finSuccPiEquiv Bool k) _
    (fun p => f (cubePoint x (Fin.cons h₀ h') (Fin.cons p.1 p.2)))
    (fun ω => by
      have hω : Fin.cons (ω 0) (fun i => ω i.succ) = ω := (finSuccPiEquiv Bool k).left_inv ω
      simp [finSuccPiEquiv, hω])]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  simp only [cubePoint_cons, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Nonnegativity of `gowersPow K f` for every `K ≥ 1` and `f : ZMod N → ℤ`. -/
theorem gowersPow_nonneg {N : ℕ} [NeZero N] (K : ℕ) (hK : 1 ≤ K) (f : ZMod N → ℤ) :
    0 ≤ gowersPow K f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
  unfold gowersPow
  apply div_nonneg
  · have hnum :
        (∑ x : ZMod N, ∑ h : Fin (k + 1) → ZMod N, (cubeProd f x h : ℚ)) =
        ∑ h' : Fin k → ZMod N, (∑ x : ZMod N, (cubeProd f x h' : ℚ)) ^ 2 := by
      have hstep1 :
          (∑ x : ZMod N, ∑ h : Fin (k + 1) → ZMod N, (cubeProd f x h : ℚ)) =
          ∑ x : ZMod N, ∑ p : ZMod N × (Fin k → ZMod N),
            (cubeProd f x (Fin.cons p.1 p.2) : ℚ) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact Fintype.sum_equiv (finSuccPiEquiv (ZMod N) k) _ _ (fun h => by
          have hh : Fin.cons (h 0) (fun i => h i.succ) = h := (finSuccPiEquiv (ZMod N) k).left_inv h
          simp [finSuccPiEquiv, hh])
      rw [hstep1]
      simp_rw [Fintype.sum_prod_type, cubeProd_succ, Int.cast_mul]
      have hswap_inner :
          (∑ x : ZMod N, ∑ h₀ : ZMod N, ∑ h' : Fin k → ZMod N,
            (cubeProd f x h' : ℚ) * (cubeProd f (x + h₀) h' : ℚ)) =
          ∑ x : ZMod N, ∑ h' : Fin k → ZMod N, ∑ h₀ : ZMod N,
            (cubeProd f x h' : ℚ) * (cubeProd f (x + h₀) h' : ℚ) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact Finset.sum_comm
      rw [hswap_inner, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h' _ => ?_)
      have hshift : ∀ x : ZMod N,
          (∑ h₀ : ZMod N, (cubeProd f x h' : ℚ) * (cubeProd f (x + h₀) h' : ℚ)) =
          (cubeProd f x h' : ℚ) * (∑ y : ZMod N, (cubeProd f y h' : ℚ)) := by
        intro x
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp_rw [hshift, ← Finset.sum_mul, sq]
    rw [hnum]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · positivity

/-! ### Walsh orthogonality (odd / unique multiplicity cancellation) -/

private def flipAt {M : ℕ} (a : ZMod M) : (ZMod M → Bool) ≃ (ZMod M → Bool) where
  toFun b x := if x = a then !b a else b x
  invFun b x := if x = a then !b a else b x
  left_inv b := by
    ext x
    by_cases hx : x = a <;> simp [hx]
  right_inv b := by
    ext x
    by_cases hx : x = a <;> simp [hx]

private lemma sum_prod_signOf_eq_zero_of_unique {M : ℕ} [NeZero M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ZMod M) (i₀ : ι) (huniq : ∀ i : ι, i ≠ i₀ → m i ≠ m i₀) :
    (∑ b : ZMod M → Bool, (∏ i : ι, signOf b (m i) : ℤ)) = 0 := by
  let S : ℤ := ∑ b : ZMod M → Bool, ∏ i : ι, signOf b (m i)
  have hflip : ∀ b : ZMod M → Bool,
      (∏ i : ι, signOf (flipAt (m i₀) b) (m i)) = -(∏ i : ι, signOf b (m i)) := by
    intro b
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : signOf (flipAt (m i₀) b) (m i₀) = -signOf b (m i₀) := by
      unfold signOf flipAt
      simp [boolSign_not]
    have hrest :
        (∏ i ∈ Finset.univ.erase i₀, signOf (flipAt (m i₀) b) (m i)) =
        ∏ i ∈ Finset.univ.erase i₀, signOf b (m i) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hne : m i ≠ m i₀ := huniq i (Finset.ne_of_mem_erase hi)
      unfold signOf flipAt
      simp [hne]
    rw [h0, hrest, neg_mul]
  have hS : S = -S := by
    calc S = ∑ b : ZMod M → Bool, ∏ i : ι, signOf (flipAt (m i₀) b) (m i) :=
          (Fintype.sum_equiv (flipAt (m i₀)) _ _ (fun _ => rfl)).symm
      _ = ∑ b : ZMod M → Bool, -(∏ i : ι, signOf b (m i)) := by
          refine Finset.sum_congr rfl (fun b _ => hflip b)
      _ = -S := by simp [S]
  omega

/-! ### Exact counting of block collisions for fixed `ω ≠ 0` -/

private def piSplitAtEquiv {K : ℕ} (α : Type*) (j : Fin K) :
    (Fin K → α) ≃ α × ({i : Fin K // i ≠ j} → α) where
  toFun h := (h j, fun i => h i.1)
  invFun p i := if hi : i = j then p.1 else p.2 ⟨i, hi⟩
  left_inv h := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  right_inv p := by
    ext
    · simp
    · rename_i i
      simp [i.2]

private lemma card_block_eq_four {M : ℕ} [NeZero M] (m₀ : ZMod M) :
    (Finset.univ.filter (fun y : ZMod (4 * M) => ((y.val / 4 : ℕ) : ZMod M) = m₀)).card = 4 := by
  have hM : 0 < M := NeZero.pos M
  have hcard_eq :
      (Finset.univ.filter (fun y : ZMod (4 * M) => ((y.val / 4 : ℕ) : ZMod M) = m₀)).card =
      (Finset.univ.filter (fun p : ZMod M × Fin 4 => p.1 = m₀)).card := by
    refine Finset.card_bij (fun y _ => (zmod4MEquiv M).symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h
      exact (zmod4MEquiv M).symm.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨zmod4MEquiv M p, ?_, (zmod4MEquiv M).symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := congrArg Prod.fst ((zmod4MEquiv M).symm_apply_apply p)
      simpa [zmod4MEquiv, hp] using h1
  rw [hcard_eq]
  have hbij : (Finset.univ.filter (fun p : ZMod M × Fin 4 => p.1 = m₀)).card =
      (Finset.univ : Finset (Fin 4)).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.trans hp₂.symm) h
    · intro r _
      exact ⟨(m₀, r), by simp, rfl⟩
  rw [hbij]
  simp

private lemma card_collision_for_omega {M K : ℕ} [NeZero M] (hK : 1 ≤ K)
    (ω : Fin K → Bool) (hω : ω ≠ fun _ => false) :
    (Finset.univ.filter (fun p : ZMod (4 * M) × (Fin K → ZMod (4 * M)) =>
      (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M) =
        ((p.1.val / 4 : ℕ) : ZMod M))).card =
    4 * (4 * M) ^ K := by
  have hj_ex : ∃ j : Fin K, ω j = true := by
    by_contra hall
    push Not at hall
    apply hω
    ext i
    cases hi : ω i
    · rfl
    · exact False.elim (hall i hi)
  obtain ⟨j, hj⟩ := hj_ex
  let e : ZMod (4 * M) × (Fin K → ZMod (4 * M)) ≃
      (ZMod (4 * M) × ({i : Fin K // i ≠ j} → ZMod (4 * M))) × ZMod (4 * M) :=
    { toFun := fun p => ((p.1, fun i => p.2 i.1), p.2 j)
      invFun := fun q => (q.1.1, (piSplitAtEquiv (ZMod (4 * M)) j).symm (q.2, q.1.2))
      left_inv := fun p => by
        ext
        · rfl
        · rename_i i
          by_cases hi : i = j <;> simp [piSplitAtEquiv, hi]
      right_inv := fun q => by
        ext
        · rfl
        · rename_i i
          simp [piSplitAtEquiv, i.2]
        · simp [piSplitAtEquiv] }
  have hpoint : ∀ (x : ZMod (4 * M)) (h' : {i : Fin K // i ≠ j} → ZMod (4 * M)) (hjval : ZMod (4 * M)),
      cubePoint x ((piSplitAtEquiv (ZMod (4 * M)) j).symm (hjval, h')) ω =
      (x + ∑ i ∈ Finset.univ.erase j,
        if ω i then ((piSplitAtEquiv (ZMod (4 * M)) j).symm (hjval, h') i) else 0) + hjval := by
    intro x h' hjval
    unfold cubePoint
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [hj, ↓reduceIte, piSplitAtEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    ring
  -- Count via fiber over (x, h')
  have hcount :
      (Finset.univ.filter (fun p : ZMod (4 * M) × (Fin K → ZMod (4 * M)) =>
        (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M) =
          ((p.1.val / 4 : ℕ) : ZMod M))).card =
      ∑ q : ZMod (4 * M) × ({i : Fin K // i ≠ j} → ZMod (4 * M)),
        (Finset.univ.filter (fun hjval : ZMod (4 * M) =>
          (((cubePoint q.1 ((piSplitAtEquiv (ZMod (4 * M)) j).symm (hjval, q.2)) ω).val / 4 : ℕ) : ZMod M) =
            ((q.1.val / 4 : ℕ) : ZMod M))).card := by
    rw [Finset.card_filter]
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.card_filter]
    rfl
  rw [hcount]
  have hfiber : ∀ q : ZMod (4 * M) × ({i : Fin K // i ≠ j} → ZMod (4 * M)),
      (Finset.univ.filter (fun hjval : ZMod (4 * M) =>
        (((cubePoint q.1 ((piSplitAtEquiv (ZMod (4 * M)) j).symm (hjval, q.2)) ω).val / 4 : ℕ) : ZMod M) =
          ((q.1.val / 4 : ℕ) : ZMod M))).card = 4 := by
    intro q
    let c : ZMod (4 * M) := q.1 + ∑ i ∈ Finset.univ.erase j,
      if ω i then (if hi : i = j then 0 else q.2 ⟨i, hi⟩) else 0
    have heq_c : ∀ hjval : ZMod (4 * M),
        cubePoint q.1 ((piSplitAtEquiv (ZMod (4 * M)) j).symm (hjval, q.2)) ω = c + hjval := by
      intro hjval
      rw [hpoint]
      congr 1
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      simp [piSplitAtEquiv, hne]
    simp_rw [heq_c]
    have hbij :
        (Finset.univ.filter (fun hjval : ZMod (4 * M) =>
          (((c + hjval).val / 4 : ℕ) : ZMod M) = ((q.1.val / 4 : ℕ) : ZMod M))).card =
        (Finset.univ.filter (fun y : ZMod (4 * M) =>
          ((y.val / 4 : ℕ) : ZMod M) = ((q.1.val / 4 : ℕ) : ZMod M))).card := by
      refine Finset.card_bij (fun hjval _ => c + hjval) ?_ ?_ ?_
      · intro hjval hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        exact hmem
      · intro a₁ _ a₂ _ h
        exact add_left_cancel h
      · intro y hy
        refine ⟨y - c, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa [add_sub_cancel] using hy
    rw [hbij, card_block_eq_four]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin, smul_eq_mul]
  have hpow : (4 * M) * (4 * M) ^ (K - 1) = (4 * M) ^ K := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
    simp [pow_succ']
  rw [hpow, mul_comm]

/-- Walsh / hypercube expectation bound for the Gowers `U^K` power of the 4-block lift. -/
theorem avgBool_gowersPow_blockLift4_le {M : ℕ} [NeZero M] (K : ℕ) (hK : 1 ≤ K) :
    avgBool (fun b : ZMod M → Bool => gowersPow K (blockLift4 (signOf b))) ≤
      ((2 ^ K - 1 : ℕ) : ℚ) / (M : ℚ) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h4Mpos : (0 : ℚ) < ((4 * M : ℕ) : ℚ) := by
    have : 0 < 4 * M := by have := NeZero.pos M; omega
    exact Nat.cast_pos.mpr this
  have h2Mpos : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  let ω₀ : Fin K → Bool := fun _ => false
  let badPair : Finset (ZMod (4 * M) × (Fin K → ZMod (4 * M))) :=
    Finset.univ.filter (fun p =>
      ∃ ω : Fin K → Bool, ω ≠ ω₀ ∧
        (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M) = ((p.1.val / 4 : ℕ) : ZMod M))
  -- Step 1: swap sums and bound inner sum over b : ZMod M → Bool
  have hswap :
      (∑ b : ZMod M → Bool, gowersPow K (blockLift4 (signOf b))) =
      (∑ p : ZMod (4 * M) × (Fin K → ZMod (4 * M)),
        ((∑ b : ZMod M → Bool, cubeProd (blockLift4 (signOf b)) p.1 p.2 : ℤ) : ℚ)) /
      (((4 * M : ℕ) : ℚ) ^ (K + 1)) := by
    unfold gowersPow
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    have hpack : ∀ b : ZMod M → Bool,
        (∑ x : ZMod (4 * M), ∑ h : Fin K → ZMod (4 * M),
          (cubeProd (blockLift4 (signOf b)) x h : ℚ)) =
        ∑ p : ZMod (4 * M) × (Fin K → ZMod (4 * M)),
          (cubeProd (blockLift4 (signOf b)) p.1 p.2 : ℚ) :=
      fun b => (Fintype.sum_prod_type' (fun x h => (cubeProd (blockLift4 (signOf b)) x h : ℚ))).symm
    simp_rw [hpack]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    push_cast
    rfl
  have hinner_le : ∀ p : ZMod (4 * M) × (Fin K → ZMod (4 * M)),
      ((∑ b : ZMod M → Bool, cubeProd (blockLift4 (signOf b)) p.1 p.2 : ℤ) : ℚ) ≤
      if p ∈ badPair then (2 : ℚ) ^ M else 0 := by
    intro p
    by_cases hp : p ∈ badPair
    · simp only [hp, ↓reduceIte]
      have hle : (∑ b : ZMod M → Bool, (cubeProd (blockLift4 (signOf b)) p.1 p.2 : ℚ)) ≤
          ∑ _b : ZMod M → Bool, (1 : ℚ) := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        exact_mod_cast cubeProd_le_one_of_isSignValued
          (isSignValued_blockLift4 (isSignValued_signOf b)) p.1 p.2
      have hcard : (∑ _b : ZMod M → Bool, (1 : ℚ)) = (2 : ℚ) ^ M := by
        simp [ZMod.card]
      push_cast
      linarith
    · simp only [hp, ↓reduceIte]
      have huniq : ∀ ω : Fin K → Bool, ω ≠ ω₀ →
          (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M) ≠
            (((cubePoint p.1 p.2 ω₀).val / 4 : ℕ) : ZMod M) := by
        intro ω hne heq
        apply hp
        simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and]
        have hω0 : cubePoint p.1 p.2 ω₀ = p.1 := by
          unfold cubePoint ω₀
          simp
        rw [hω0] at heq
        exact ⟨ω, hne, heq⟩
      have hzero : (∑ b : ZMod M → Bool, cubeProd (blockLift4 (signOf b)) p.1 p.2) = 0 := by
        simpa [cubeProd, blockLift4] using
          sum_prod_signOf_eq_zero_of_unique
            (fun ω => (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M)) ω₀ huniq
      rw [hzero]
      simp
  -- Step 2: union bound on badPair.card
  have hbad_sub :
      badPair ⊆ (Finset.univ.erase ω₀).biUnion (fun ω =>
        Finset.univ.filter (fun p : ZMod (4 * M) × (Fin K → ZMod (4 * M)) =>
          (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M) = ((p.1.val / 4 : ℕ) : ZMod M))) := by
    intro p hp
    simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨ω, hne, heq⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and]
    exact ⟨ω, hne, heq⟩
  have hbad_card : badPair.card ≤ (2 ^ K - 1) * (4 * (4 * M) ^ K) := by
    calc badPair.card
        ≤ ((Finset.univ.erase ω₀).biUnion (fun ω =>
            Finset.univ.filter (fun p : ZMod (4 * M) × (Fin K → ZMod (4 * M)) =>
              (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M) = ((p.1.val / 4 : ℕ) : ZMod M)))).card :=
          Finset.card_le_card hbad_sub
      _ ≤ ∑ ω ∈ Finset.univ.erase ω₀,
            (Finset.univ.filter (fun p : ZMod (4 * M) × (Fin K → ZMod (4 * M)) =>
              (((cubePoint p.1 p.2 ω).val / 4 : ℕ) : ZMod M) = ((p.1.val / 4 : ℕ) : ZMod M))).card :=
          Finset.card_biUnion_le
      _ = ∑ _ω ∈ Finset.univ.erase ω₀, (4 * (4 * M) ^ K) := by
          refine Finset.sum_congr rfl (fun ω hω => ?_)
          exact card_collision_for_omega hK ω (Finset.ne_of_mem_erase hω)
      _ = (Finset.univ.erase ω₀).card * (4 * (4 * M) ^ K) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (2 ^ K - 1) * (4 * (4 * M) ^ K) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ ω₀), Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
  -- Step 3: combine
  unfold avgBool
  rw [hswap]
  have hsum_le :
      (∑ p : ZMod (4 * M) × (Fin K → ZMod (4 * M)),
        ((∑ b : ZMod M → Bool, cubeProd (blockLift4 (signOf b)) p.1 p.2 : ℤ) : ℚ)) ≤
      (badPair.card : ℚ) * (2 : ℚ) ^ M := by
    calc (∑ p : ZMod (4 * M) × (Fin K → ZMod (4 * M)),
            ((∑ b : ZMod M → Bool, cubeProd (blockLift4 (signOf b)) p.1 p.2 : ℤ) : ℚ))
        ≤ ∑ p : ZMod (4 * M) × (Fin K → ZMod (4 * M)),
            (if p ∈ badPair then (2 : ℚ) ^ M else 0) :=
          Finset.sum_le_sum (fun p _ => hinner_le p)
      _ = (badPair.card : ℚ) * (2 : ℚ) ^ M := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hbad_q : (badPair.card : ℚ) ≤ ((2 ^ K - 1 : ℕ) : ℚ) * (4 * ((4 * M : ℕ) : ℚ) ^ K) := by
    exact_mod_cast hbad_card
  have hpow_ne : (((4 * M : ℕ) : ℚ) ^ (K + 1)) ≠ 0 := by positivity
  have hdiv1 :
      (∑ p : ZMod (4 * M) × (Fin K → ZMod (4 * M)),
        ((∑ b : ZMod M → Bool, cubeProd (blockLift4 (signOf b)) p.1 p.2 : ℤ) : ℚ)) /
        (((4 * M : ℕ) : ℚ) ^ (K + 1)) / (2 : ℚ) ^ M ≤
      (badPair.card : ℚ) / (((4 * M : ℕ) : ℚ) ^ (K + 1)) := by
    rw [div_div]
    have hden_pos : (0 : ℚ) < (((4 * M : ℕ) : ℚ) ^ (K + 1)) * (2 : ℚ) ^ M := by positivity
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    nlinarith
  refine le_trans hdiv1 ?_
  rw [div_le_div_iff₀ (by positivity) hMpos]
  calc (badPair.card : ℚ) * (M : ℚ)
      ≤ ((2 ^ K - 1 : ℕ) : ℚ) * (4 * ((4 * M : ℕ) : ℚ) ^ K) * (M : ℚ) := by
        exact mul_le_mul_of_nonneg_right hbad_q (le_of_lt hMpos)
    _ = ((2 ^ K - 1 : ℕ) : ℚ) * (((4 * M : ℕ) : ℚ) ^ (K + 1)) := by
        rw [pow_succ']
        push_cast
        ring

/-! ### Second moment of `binaryCorrOne` for `M ≥ 3` -/

private lemma sum_signOf_pair_prod_eq_zero {M : ℕ} [NeZero M] (hM : 3 ≤ M)
    {m₁ m₂ : ZMod M} (hne : m₁ ≠ m₂) :
    (∑ b : ZMod M → Bool,
      (signOf b m₁ * signOf b (m₁ + 1) * signOf b m₂ * signOf b (m₂ + 1) : ℤ)) = 0 := by
  have h1ne0 : (1 : ZMod M) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have h1val : ((1 : ZMod M)).val = 1 := by
      have h1c : (1 : ZMod M) = ((1 : ℕ) : ZMod M) := (Nat.cast_one).symm
      rw [h1c, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero, h1val] at hval
    omega
  have h2ne0 : (2 : ZMod M) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have h2val : ((2 : ZMod M)).val = 2 := by
      have h2c : (2 : ZMod M) = ((2 : ℕ) : ZMod M) := (Nat.cast_ofNat).symm
      rw [h2c, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ZMod.val_zero, h2val] at hval
    omega
  let idx : Fin 4 → ZMod M := fun i =>
    match i.val with
    | 0 => m₁
    | 1 => m₁ + 1
    | 2 => m₂
    | _ => m₂ + 1
  have hprod_eq : ∀ b : ZMod M → Bool,
      (∏ i : Fin 4, signOf b (idx i)) =
      signOf b m₁ * signOf b (m₁ + 1) * signOf b m₂ * signOf b (m₂ + 1) := by
    intro b
    rw [Fin.prod_univ_four]
    simp [idx, mul_assoc]
  simp_rw [← hprod_eq]
  by_cases hcase : m₁ = m₂ + 1
  · refine sum_prod_signOf_eq_zero_of_unique idx 1 (fun i hi => ?_)
    fin_cases i
    · change m₁ ≠ m₁ + 1
      intro heq
      have h0 : (0 : ZMod M) = 1 := by
        have h' : m₁ + 0 = m₁ + 1 := by simpa using heq
        exact add_left_cancel h'
      exact h1ne0 h0.symm
    · exact False.elim (hi rfl)
    · change m₂ ≠ m₁ + 1
      intro heq
      have h2eq : m₂ + 0 = m₂ + 2 := by
        calc m₂ + 0 = m₂ := add_zero m₂
          _ = m₁ + 1 := heq
          _ = (m₂ + 1) + 1 := by rw [hcase]
          _ = m₂ + 2 := by ring
      exact h2ne0 (add_left_cancel h2eq).symm
    · change m₂ + 1 ≠ m₁ + 1
      intro heq
      exact hne (add_right_cancel heq).symm
  · refine sum_prod_signOf_eq_zero_of_unique idx 0 (fun i hi => ?_)
    fin_cases i
    · exact False.elim (hi rfl)
    · change m₁ + 1 ≠ m₁
      intro heq
      have h0 : (1 : ZMod M) = 0 := by
        have h' : m₁ + 1 = m₁ + 0 := by simpa using heq
        exact add_left_cancel h'
      exact h1ne0 h0
    · change m₂ ≠ m₁
      exact hne.symm
    · change m₂ + 1 ≠ m₁
      exact Ne.symm hcase

/-- Exact second moment of the shift-1 correlation over `b : ZMod M → Bool` for `M ≥ 3`. -/
theorem avgBool_binaryCorrOne_sq {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    avgBool (fun b : ZMod M → Bool => (binaryCorrOne (signOf b)) ^ 2) = 1 / (M : ℚ) := by
  have hMne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h2Mne : (2 : ℚ) ^ M ≠ 0 := by positivity
  unfold avgBool binaryCorrOne
  have hsq : ∀ b : ZMod M → Bool,
      ((∑ m : ZMod M, ((signOf b m : ℚ) * (signOf b (m + 1) : ℚ))) / (M : ℚ)) ^ 2 =
      (∑ m₁ : ZMod M, ∑ m₂ : ZMod M,
        ((signOf b m₁ * signOf b (m₁ + 1) * signOf b m₂ * signOf b (m₂ + 1) : ℤ) : ℚ)) /
      ((M : ℚ) ^ 2) := by
    intro b
    rw [div_pow, sq, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun m₁ _ => Finset.sum_congr rfl (fun m₂ _ => ?_))
    push_cast
    ring
  simp_rw [hsq]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hswap :
      (∑ b : ZMod M → Bool, ∑ m₁ : ZMod M, ∑ m₂ : ZMod M,
        ((signOf b m₁ * signOf b (m₁ + 1) * signOf b m₂ * signOf b (m₂ + 1) : ℤ) : ℚ)) =
      ∑ m₁ : ZMod M, ∑ m₂ : ZMod M,
        ((∑ b : ZMod M → Bool,
          signOf b m₁ * signOf b (m₁ + 1) * signOf b m₂ * signOf b (m₂ + 1) : ℤ) : ℚ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    push_cast
    rfl
  rw [hswap]
  have hdiag : ∀ m₁ m₂ : ZMod M,
      ((∑ b : ZMod M → Bool,
        signOf b m₁ * signOf b (m₁ + 1) * signOf b m₂ * signOf b (m₂ + 1) : ℤ) : ℚ) =
      if m₁ = m₂ then (2 : ℚ) ^ M else 0 := by
    intro m₁ m₂
    by_cases heq : m₁ = m₂
    · subst heq
      simp only [↓reduceIte]
      have hterm : ∀ b : ZMod M → Bool,
          signOf b m₁ * signOf b (m₁ + 1) * signOf b m₁ * signOf b (m₁ + 1) = 1 := by
        intro b
        have h1 := mul_self_of_isSignValued (isSignValued_signOf b) m₁
        have h2 := mul_self_of_isSignValued (isSignValued_signOf b) (m₁ + 1)
        calc signOf b m₁ * signOf b (m₁ + 1) * signOf b m₁ * signOf b (m₁ + 1)
            = (signOf b m₁ * signOf b m₁) * (signOf b (m₁ + 1) * signOf b (m₁ + 1)) := by ring
          _ = 1 * 1 := by rw [h1, h2]
          _ = 1 := by ring
      simp_rw [hterm]
      simp [ZMod.card]
    · simp only [heq, ↓reduceIte, sum_signOf_pair_prod_eq_zero hM heq]
      simp
  simp_rw [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hMne, h2Mne]

/-! ### Main theorem: Markov double-counting barrier -/

/-- For all `K ≥ 2` and `M ≥ 16`, Gowers `U^K` uniformity does not control the binary
shift-2 correlation on `ZMod (4 * M)`: there exists a `{-1, +1}`-valued function
`f : ZMod (4 * M) → ℤ` with `gowersPow K f < 4 * 2^K / M` and `binaryCorrTwo f > 1/4`. -/
theorem uk_uniformity_does_not_control_binary_shift_two
    (K M : ℕ) [NeZero M] (hK : 2 ≤ K) (hM : 16 ≤ M) :
    ∃ f : ZMod (4 * M) → ℤ,
      IsSignValued f ∧
      gowersPow K f < 4 * (2 : ℚ) ^ K / (M : ℚ) ∧
      (1 : ℚ) / 4 < binaryCorrTwo f := by
  have hK1 : 1 ≤ K := by omega
  have hM3 : 3 ≤ M := by omega
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h2Mpos : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  have h2Kpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  let badU : Finset (ZMod M → Bool) :=
    Finset.univ.filter (fun b =>
      4 * (2 : ℚ) ^ K / (M : ℚ) ≤ gowersPow K (blockLift4 (signOf b)))
  let badC : Finset (ZMod M → Bool) :=
    Finset.univ.filter (fun b =>
      binaryCorrTwo (blockLift4 (signOf b)) ≤ (1 : ℚ) / 4)
  -- Markov bound on badU
  have hbadU : (badU.card : ℚ) < (2 : ℚ) ^ M / 4 := by
    have hmarkov : (badU.card : ℚ) * (4 * (2 : ℚ) ^ K / (M : ℚ)) ≤
        ∑ b : ZMod M → Bool, gowersPow K (blockLift4 (signOf b)) := by
      calc (badU.card : ℚ) * (4 * (2 : ℚ) ^ K / (M : ℚ))
          = ∑ _b ∈ badU, (4 * (2 : ℚ) ^ K / (M : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ badU, gowersPow K (blockLift4 (signOf b)) := by
            refine Finset.sum_le_sum (fun b hb => ?_)
            exact (Finset.mem_filter.mp hb).2
        _ ≤ ∑ b : ZMod M → Bool, gowersPow K (blockLift4 (signOf b)) := by
            refine Finset.sum_le_univ_sum_of_nonneg (fun b => ?_)
            exact gowersPow_nonneg K hK1 _
    have havg := avgBool_gowersPow_blockLift4_le (M := M) K hK1
    unfold avgBool at havg
    have hsum_le :
        (∑ b : ZMod M → Bool, gowersPow K (blockLift4 (signOf b))) ≤
        ((2 ^ K - 1 : ℕ) : ℚ) / (M : ℚ) * (2 : ℚ) ^ M := by
      exact (div_le_iff₀ h2Mpos).mp havg
    have hcomb : (badU.card : ℚ) * (4 * (2 : ℚ) ^ K / (M : ℚ)) ≤
        ((2 ^ K - 1 : ℕ) : ℚ) / (M : ℚ) * (2 : ℚ) ^ M := le_trans hmarkov hsum_le
    have h2K_sub : ((2 ^ K - 1 : ℕ) : ℚ) = (2 : ℚ) ^ K - 1 := by
      have h1le : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      rw [Nat.cast_sub h1le]
      push_cast
      rfl
    rw [h2K_sub] at hcomb
    have hmulM : (badU.card : ℚ) * (4 * (2 : ℚ) ^ K) ≤ ((2 : ℚ) ^ K - 1) * (2 : ℚ) ^ M := by
      have h1 := mul_le_mul_of_nonneg_right hcomb (le_of_lt hMpos)
      have hMne : (M : ℚ) ≠ 0 := ne_of_gt hMpos
      have hl : (badU.card : ℚ) * (4 * (2 : ℚ) ^ K / (M : ℚ)) * (M : ℚ) =
          (badU.card : ℚ) * (4 * (2 : ℚ) ^ K) := by field_simp [hMne]
      have hr : ((2 : ℚ) ^ K - 1) / (M : ℚ) * (2 : ℚ) ^ M * (M : ℚ) =
          ((2 : ℚ) ^ K - 1) * (2 : ℚ) ^ M := by field_simp [hMne]
      linarith
    nlinarith
  -- Markov / Chebyshev bound on badC
  have hbadC : (badC.card : ℚ) ≤ (2 : ℚ) ^ M / 4 := by
    have hmarkov : (badC.card : ℚ) * ((1 : ℚ) / 4) ≤
        ∑ b : ZMod M → Bool, (binaryCorrOne (signOf b)) ^ 2 := by
      calc (badC.card : ℚ) * ((1 : ℚ) / 4)
          = ∑ _b ∈ badC, ((1 : ℚ) / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ badC, (binaryCorrOne (signOf b)) ^ 2 := by
            refine Finset.sum_le_sum (fun b hb => ?_)
            have hle : binaryCorrTwo (blockLift4 (signOf b)) ≤ (1 : ℚ) / 4 :=
              (Finset.mem_filter.mp hb).2
            rw [binaryCorrTwo_blockLift4 _ (isSignValued_signOf b)] at hle
            have hc : binaryCorrOne (signOf b) ≤ -(1 : ℚ) / 2 := by linarith
            nlinarith
        _ ≤ ∑ b : ZMod M → Bool, (binaryCorrOne (signOf b)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have havg := avgBool_binaryCorrOne_sq (M := M) hM3
    unfold avgBool at havg
    have hsum_eq : (∑ b : ZMod M → Bool, (binaryCorrOne (signOf b)) ^ 2) =
        (1 / (M : ℚ)) * (2 : ℚ) ^ M := by
      exact (div_eq_iff (ne_of_gt h2Mpos)).mp havg
    rw [hsum_eq] at hmarkov
    have hM16 : (16 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
    have hinv : (1 : ℚ) / (M : ℚ) ≤ (1 : ℚ) / 16 := by
      rw [div_le_div_iff₀ hMpos (by norm_num)]
      linarith
    nlinarith
  -- Union of bad sets has strictly fewer than 2^M elements
  have hunion_lt : (badU ∪ badC).card < (Finset.univ : Finset (ZMod M → Bool)).card := by
    have huniv : ((Finset.univ : Finset (ZMod M → Bool)).card : ℚ) = (2 : ℚ) ^ M := by
      simp [ZMod.card]
    have hle : ((badU ∪ badC).card : ℚ) ≤ (badU.card : ℚ) + (badC.card : ℚ) := by
      exact_mod_cast Finset.card_union_le badU badC
    have hlt_q : ((badU ∪ badC).card : ℚ) < ((Finset.univ : Finset (ZMod M → Bool)).card : ℚ) := by
      linarith
    exact_mod_cast hlt_q
  have hex : ∃ b : ZMod M → Bool, b ∉ badU ∪ badC := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (ZMod M → Bool)) ⊆ badU ∪ badC :=
      fun b _ => hall b
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨b, hb⟩ := hex
  have hbU : b ∉ badU := fun h => hb (Finset.mem_union_left _ h)
  have hbC : b ∉ badC := fun h => hb (Finset.mem_union_right _ h)
  simp only [badU, badC, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hbU hbC
  exact ⟨blockLift4 (signOf b), isSignValued_blockLift4 (isSignValued_signOf b), hbU, hbC⟩

#print axioms binaryCorrTwo_blockLift4
#print axioms gowersPow_nonneg
#print axioms avgBool_gowersPow_blockLift4_le
#print axioms avgBool_binaryCorrOne_sq
#print axioms uk_uniformity_does_not_control_binary_shift_two

end TwinPrimes.ParityBarriers.GowersUkBinaryBarrier
