import TwinPrimes.ParityBarriers.MobiusSelbergThreshold
import TwinPrimes.ParityBarriers.MinimaxErasureModulus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic

/-!
# `𝔽_q[T]` Sawin–Shusterman Monodromy Guard on `Π_K`

Formalizes the non-vacuity guard showing that the global parity trace
`globalParityTrace π := (-1)^{|Quotient π|}` (modelling the `𝔽_q[T]` monodromy
Frobenius parity trace of Sawin–Shusterman, which is inaccessible to divisor-truncated
sieves over `ℤ`) strictly escapes both Regime 1 and Regime 2:

1. **Regime 1 escape (`sum_mobiusBot_mul_globalParityTrace`, `globalParityTrace_escapes_mobius`)**:
   Via the characteristic polynomial identity of the partition lattice `Π_K`,
   `∑_{π ∈ Π_K} μ_{Π_K}(⊥, π) · (-1)^{|Quotient π|} = (-1)^K · K! ≠ 0`
   for every `K : ℕ`.
2. **Regime 2 escape (`globalParityTrace_separates_minimax`)**:
   For every `K ≥ 2` and `t ≥ 0`, `globalParityTrace` separates `diracTop` and
   `witnessPr₂ t` (a probability distribution for `0 ≤ t ≤ 1`; extremal for the
   Regime 2 minimax erasure modulus in the critical band `1 - x_{i₀} ≤ θ < 1`
   when `t = min 1 ((2^(K - 1) - 1) * ε)`) with exact expectation gap `2 * t`
   (strict separation whenever `t > 0`).

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace TwinPrimes.ParityBarriers.FqTMonodromyGuard

open scoped BigOperators
open Classical
open TwinPrimes.ParityBarriers.MobiusDegreeObstruction

noncomputable section

/-- Global parity trace `(-1)^{|blocks(π)|}` on the partition lattice `Π_K`. -/
def globalParityTrace {K : ℕ} (π : Setoid (Fin K)) : ℤ :=
  (-1 : ℤ) ^ (Fintype.card (Quotient π))

/-- Block-count polynomial `∑_{π ∈ Π_K} μ_{Π_K}(⊥, π) · X^{|Quotient π|}` of `Π_K`
    (for `K ≥ 1`, this equals `X` times the standard poset characteristic polynomial). -/
private def charPoly (K : ℕ) : Polynomial ℤ :=
  ∑ π : Setoid (Fin K), Polynomial.C (mobiusBot π) * Polynomial.X ^ (Fintype.card (Quotient π))

/-- Falling factorial polynomial `∏_{i < K} (X - i)` in `ℤ[X]`. -/
private def fallingPoly (K : ℕ) : Polynomial ℤ :=
  ∏ i : Fin K, (Polynomial.X - Polynomial.C (i : ℤ))

private lemma card_colorings_respecting (K c : ℕ) (π : Setoid (Fin K)) :
    (Finset.univ.filter (fun f : Fin K → Fin c => π ≤ Setoid.ker f)).card =
      c ^ (Fintype.card (Quotient π)) := by
  let e : { f : Fin K → Fin c // π ≤ Setoid.ker f } ≃ (Quotient π → Fin c) :=
    { toFun := fun f => Quotient.lift f.1 (fun _ _ hab => f.2 hab)
      invFun := fun g => ⟨fun a => g (Quotient.mk π a),
        fun _ _ hab => congrArg g (Quotient.sound hab)⟩
      left_inv := fun f => Subtype.ext (funext fun _ => rfl)
      right_inv := fun g => funext fun q => Quotient.inductionOn q (fun _ => rfl) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

private lemma eval_charPoly_nat (K c : ℕ) :
    (charPoly K).eval (c : ℤ) = (c.descFactorial K : ℤ) := by
  unfold charPoly
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hterm :
      ∀ π : Setoid (Fin K),
        mobiusBot π * (c : ℤ) ^ (Fintype.card (Quotient π)) =
          ∑ f : Fin K → Fin c, if π ≤ Setoid.ker f then mobiusBot π else 0 := by
    intro π
    have hc : (c : ℤ) ^ (Fintype.card (Quotient π)) =
        ((Finset.univ.filter (fun f : Fin K → Fin c => π ≤ Setoid.ker f)).card : ℤ) := by
      rw [card_colorings_respecting]
      push_cast
      rfl
    rw [hc, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner :
      ∀ f : Fin K → Fin c,
        (∑ π : Setoid (Fin K), if π ≤ Setoid.ker f then mobiusBot π else 0) =
          if Function.Injective f then (1 : ℤ) else 0 := by
    intro f
    have hfilt :
        (∑ π : Setoid (Fin K), if π ≤ Setoid.ker f then mobiusBot π else 0) =
          ∑ π ∈ lowerSet (Setoid.ker f), mobiusBot π := by
      rw [lowerSet, Finset.sum_filter]
    rw [hfilt, sum_mobiusBot_lowerSet]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  let e : { f : Fin K → Fin c // Function.Injective f } ≃ (Fin K ↪ Fin c) :=
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun g => ⟨g.1, g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard :
      (Finset.univ.filter (fun f : Fin K → Fin c => Function.Injective f)).card =
        c.descFactorial K := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  rw [hcard]

private lemma eval_fallingPoly_nat (K c : ℕ) (hc : K ≤ c) :
    (fallingPoly K).eval (c : ℤ) = (c.descFactorial K : ℤ) := by
  induction K with
  | zero => simp [fallingPoly]
  | succ K ih =>
    unfold fallingPoly
    rw [Polynomial.eval_prod]
    simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Fin.prod_univ_castSucc]
    have ih' : (∏ i : Fin K, ((c : ℤ) - (i : ℤ))) = (c.descFactorial K : ℤ) := by
      have h := ih (Nat.le_of_succ_le hc)
      unfold fallingPoly at h
      rw [Polynomial.eval_prod] at h
      simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      exact h
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih', Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le hc)]
    ring

private lemma charPoly_eq_fallingPoly (K : ℕ) : charPoly K = fallingPoly K := by
  by_contra hne
  let p : Polynomial ℤ := charPoly K - fallingPoly K
  have hp : p ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℤ := (Finset.range (p.natDegree + 1)).image (fun n => ((K + n : ℕ) : ℤ))
  have hScard : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have hnat : K + a = K + b := Int.ofNat.inj hab
      omega
  have hSsub : S ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    simp only [p, Polynomial.eval_sub, eval_charPoly_nat,
      eval_fallingPoly_nat K (K + n) (Nat.le_add_right K n), sub_self]
  have hle1 : S.card ≤ p.roots.toFinset.card := Finset.card_le_card hSsub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hle3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  omega

private lemma prod_neg_one_sub_fin (K : ℕ) :
    ∏ i : Fin K, (-1 - (i : ℤ)) = (-1 : ℤ) ^ K * (Nat.factorial K : ℤ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Exact closed-form evaluation of `globalParityTrace` against `μ_{Π_K}(⊥, ·)`:
`∑_{π ∈ Π_K} μ_{Π_K}(⊥, π) · (-1)^{|Quotient π|} = (-1)^K · K!`. -/
theorem sum_mobiusBot_mul_globalParityTrace (K : ℕ) :
    ∑ π : Setoid (Fin K), mobiusBot π * globalParityTrace π =
      (-1 : ℤ) ^ K * (Nat.factorial K : ℤ) := by
  have h := congrArg (Polynomial.eval (-1 : ℤ)) (charPoly_eq_fallingPoly K)
  unfold charPoly fallingPoly at h
  rw [Polynomial.eval_finsetSum, Polynomial.eval_prod] at h
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [prod_neg_one_sub_fin] at h
  exact h

/-- **Regime 1 Escape (Sawin–Shusterman `𝔽_q[T]` Guard)**:
For every `K : ℕ`, `globalParityTrace` has strictly non-zero Möbius sum on `Π_K`,
strictly escaping every Regime 1 obstruction (log-rank `2^r < K` and Selberg `ϑ < 1 - x_max`). -/
theorem globalParityTrace_escapes_mobius (K : ℕ) :
    ∑ π : Setoid (Fin K), mobiusBot π * globalParityTrace π ≠ 0 := by
  rw [sum_mobiusBot_mul_globalParityTrace]
  exact mul_ne_zero (pow_ne_zero K (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K))

private lemma card_quotient_top {K : ℕ} (hK : 1 ≤ K) :
    Fintype.card (Quotient (⊤ : Setoid (Fin K))) = 1 := by
  have i₀ : Fin K := ⟨0, by omega⟩
  let hU : Unique (Quotient (⊤ : Setoid (Fin K))) :=
    { default := Quotient.mk ⊤ i₀
      uniq := fun q => Quotient.inductionOn q fun _ => Quotient.sound trivial }
  exact @Fintype.card_unique _ hU _

/-- On the prime partition `⊤`, `globalParityTrace ⊤ = -1` (for `K ≥ 1`). -/
theorem globalParityTrace_top {K : ℕ} (hK : 1 ≤ K) :
    globalParityTrace (⊤ : Setoid (Fin K)) = -1 := by
  simp [globalParityTrace, card_quotient_top hK]

private lemma card_quotient_twoBlockPartition {K : ℕ} {A : Finset (Fin K)}
    (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    Fintype.card (Quotient (MinimaxErasureModulus.twoBlockPartition A)) = 2 := by
  obtain ⟨a₀, ha₀⟩ := hAne
  have hex : ∃ b₀ : Fin K, b₀ ∉ A := by
    by_contra h
    push Not at h
    exact hAnu (Finset.eq_univ_of_forall h)
  obtain ⟨b₀, hb₀⟩ := hex
  let e : Quotient (MinimaxErasureModulus.twoBlockPartition A) ≃ Bool :=
    { toFun := Quotient.lift (fun a : Fin K => decide (a ∈ A))
        (fun a b hab => by
          change a ∈ A ↔ b ∈ A at hab
          by_cases ha : a ∈ A
          · simp [ha, hab.mp ha]
          · have hb : b ∉ A := fun hb => ha (hab.mpr hb)
            simp [ha, hb])
      invFun := fun b => if b then Quotient.mk _ a₀ else Quotient.mk _ b₀
      left_inv := fun q => Quotient.inductionOn q fun a => by
        by_cases ha : a ∈ A
        · simp only [Quotient.lift_mk, ha, decide_true, ↓reduceIte]
          exact Quotient.sound (show a₀ ∈ A ↔ a ∈ A by simp [ha₀, ha])
        · simp only [Quotient.lift_mk, ha, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Quotient.sound (show b₀ ∈ A ↔ a ∈ A by simp [hb₀, ha])
      right_inv := fun b => by
        cases b <;> simp [ha₀, hb₀] }
  rw [Fintype.card_congr e, Fintype.card_bool]

/-- On every proper bipartition `τ ∈ properBipartitions K`, `globalParityTrace τ = 1`. -/
theorem globalParityTrace_of_mem_properBipartitions {K : ℕ} {τ : Setoid (Fin K)}
    (hτ : τ ∈ MinimaxErasureModulus.properBipartitions K) :
    globalParityTrace τ = 1 := by
  rcases (Finset.mem_filter.mp hτ).2 with ⟨A, hAne, hAnu, rfl⟩
  simp [globalParityTrace, card_quotient_twoBlockPartition hAne hAnu]

/-- **Regime 2 Escape (Sawin–Shusterman `𝔽_q[T]` Guard)**:
For every `K ≥ 2` and `t ≥ 0`, `globalParityTrace` separates `diracTop` and `witnessPr₂ t`
(a probability distribution whenever `0 ≤ t ≤ 1`) with exact expectation gap `2 * t`
(strict separation whenever `t > 0`). -/
theorem globalParityTrace_separates_minimax {K : ℕ} (hK : 2 ≤ K) (t : ℝ) (ht0 : 0 ≤ t) :
    |MinimaxErasureModulus.expect (@MinimaxErasureModulus.diracTop K)
        (fun π => (globalParityTrace π : ℝ)) -
     MinimaxErasureModulus.expect (@MinimaxErasureModulus.witnessPr₂ K t)
        (fun π => (globalParityTrace π : ℝ))| = 2 * t := by
  rw [MinimaxErasureModulus.expect_diracTop, MinimaxErasureModulus.expect_witnessPr₂]
  have htop : (globalParityTrace (⊤ : Setoid (Fin K)) : ℝ) = -1 := by
    rw [globalParityTrace_top (by omega)]
    norm_num
  have hsum :
      ∑ τ ∈ MinimaxErasureModulus.properBipartitions K,
        (t / ((MinimaxErasureModulus.properBipartitions K).card : ℝ)) *
          (globalParityTrace τ : ℝ) = t := by
    have hcongr :
        ∑ τ ∈ MinimaxErasureModulus.properBipartitions K,
          (t / ((MinimaxErasureModulus.properBipartitions K).card : ℝ)) *
            (globalParityTrace τ : ℝ) =
        ∑ _τ ∈ MinimaxErasureModulus.properBipartitions K,
          (t / ((MinimaxErasureModulus.properBipartitions K).card : ℝ)) := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [globalParityTrace_of_mem_properBipartitions hτ]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < ((MinimaxErasureModulus.properBipartitions K).card : ℝ) :=
      Nat.cast_pos.mpr (MinimaxErasureModulus.properBipartitions_card_pos hK)
    field_simp [ne_of_gt hpos]
  rw [htop, hsum]
  have hdiff : (-1 : ℝ) - ((1 - t) * (-1) + t) = -(2 * t) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]

#print axioms sum_mobiusBot_mul_globalParityTrace
#print axioms globalParityTrace_escapes_mobius
#print axioms globalParityTrace_top
#print axioms globalParityTrace_of_mem_properBipartitions
#print axioms globalParityTrace_separates_minimax

end

end TwinPrimes.ParityBarriers.FqTMonodromyGuard
