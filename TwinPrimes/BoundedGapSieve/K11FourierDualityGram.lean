import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Finite Abelian Fourier Duality, Gram Elimination, and Primitive Character Orthogonality

Formalizes the three finite-harmonic and character-orthogonality tools for the K=11
bilinear sieve bounds:

1. **Finite abelian Fourier duality (`indHat`, `kernelDual`, `parseval_finset`, `duality_prod`)**:
   - `indHat I ψ = ∑ x ∈ I, ψ x` for `I : Finset G`, `ψ : AddChar G ℂ`;
   - `kernelDual K ψ₁ ψ₂ = ∑ u : G₁, ∑ v : G₂, K u v * star (ψ₁ u) * star (ψ₂ v)`;
   - `parseval_finset`: `∑ ψ : AddChar G ℂ, ‖indHat I ψ‖ ^ 2 = (Fintype.card G : ℝ) * (I.card : ℝ)`;
   - `duality_prod`:
     `∑ u ∈ I, ∑ v ∈ J, K u v = ((Fintype.card G₁ : ℂ) * (Fintype.card G₂ : ℂ))⁻¹ * ∑ ψ₁, ∑ ψ₂, kernelDual K ψ₁ ψ₂ * indHat I ψ₁ * indHat J ψ₂`.
2. **Gram elimination (`rectSumC`, `gramEntry`, `gram_elimination`, `gram_elimination_real`)**:
   - `rectSumC T μ γ I J = ∑ u ∈ I, ∑ v ∈ J, (μ u : ℂ) * (γ v : ℂ) * T u v`;
   - `gramEntry T μ I_all v₁ v₂ = ∑ u ∈ I_all, (μ u : ℂ) * T u v₁ * star (T u v₂)`;
   - `gram_elimination`: Cauchy–Schwarz elimination of `u ∈ I ⊆ I_all` into the Hermitian Gram form;
   - `gram_elimination_real`: real specialization for `K : α → β → ℝ`.
3. **Primitive Dirichlet character orthogonality (`primitive_char_orthogonality`)**:
   for `d : ℕ` with `[NeZero d]` and `x y : ℤ` coprime to `d`,
   `∑ χ ∈ Finset.univ.filter (DirichletCharacter.IsPrimitive (R := ℂ) (n := d)), χ x * star (χ y) = ∑ r ∈ d.divisors, (ArithmeticFunction.moebius (d / r) : ℂ) * (r.totient : ℂ) * (if (x : ZMod r) = (y : ZMod r) then 1 else 0)`.

Scope: finite abelian harmonic analysis, weighted Cauchy–Schwarz Gram elimination,
and Möbius inversion over Dirichlet conductors.

@domain BoundedGapSieve
@role fourier-duality-and-gram
@status proved
@requires none
@provides indHat, kernelDual, addCharProdEquiv, parseval_finset, duality_prod, rectSumC, gramEntry, gram_elimination, gram_elimination_real, primitive_char_orthogonality
@combines-with K11RectangularObstruction, K11RectangularContraction, K11ProjectionCauchy
-/

namespace TwinPrimes.BoundedGapSieve.K11FourierDualityGram

open scoped BigOperators
open Classical

noncomputable section

/-! ## 1. Finite Abelian Fourier Duality -/

/-- Discrete Fourier transform of the indicator of a finite subset `I ⊆ G`. -/
def indHat {G : Type*} [AddCommGroup G] (I : Finset G) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x ∈ I, ψ x

/-- Dual Fourier transform of a bilinear kernel `K : G₁ → G₂ → ℂ` on `G₁ × G₂`. -/
def kernelDual {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂]
    (K : G₁ → G₂ → ℂ) (ψ₁ : AddChar G₁ ℂ) (ψ₂ : AddChar G₂ ℂ) : ℂ :=
  ∑ u : G₁, ∑ v : G₂, K u v * star (ψ₁ u) * star (ψ₂ v)

/-- Multiplicative isomorphism between characters of `G₁ × G₂` and pairs of characters. -/
def addCharProdEquiv (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂] :
    AddChar (G₁ × G₂) ℂ ≃* AddChar G₁ ℂ × AddChar G₂ ℂ where
  toFun ψ :=
    (ψ.compAddMonoidHom (AddMonoidHom.inl G₁ G₂),
     ψ.compAddMonoidHom (AddMonoidHom.inr G₁ G₂))
  invFun p :=
    p.1.compAddMonoidHom (AddMonoidHom.fst G₁ G₂) *
      p.2.compAddMonoidHom (AddMonoidHom.snd G₁ G₂)
  left_inv ψ := by
    ext ⟨u, v⟩
    simp only [AddChar.mul_apply, AddChar.compAddMonoidHom_apply,
      AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
      AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]
    have huv : (u, 0) + (0, v) = (u, v) := by ext <;> simp
    rw [← AddChar.map_add_eq_mul, huv]
  right_inv p := by
    rcases p with ⟨ψ₁, ψ₂⟩
    apply Prod.ext
    · ext u; simp
    · ext v; simp
  map_mul' _ _ := by
    apply Prod.ext
    · ext u; rfl
    · ext v; rfl

private lemma complex_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [Complex.star_def]

private lemma complex_star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma fourier_eval_finset {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G → ℂ) (I : Finset G) :
    (∑ ψ : AddChar G ℂ, (∑ x : G, g x * star (ψ x)) * indHat I ψ) =
      (Fintype.card G : ℂ) * ∑ x ∈ I, g x := by
  simp_rw [indHat, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h1 :
      (∑ x : G, ∑ ψ : AddChar G ℂ, ∑ y ∈ I, g x * star (ψ x) * ψ y) =
        ∑ y ∈ I, ∑ x : G, g x * ∑ ψ : AddChar G ℂ, ψ (y - x) := by
    have hswap1 :
        (∑ x : G, ∑ ψ : AddChar G ℂ, ∑ y ∈ I, g x * star (ψ x) * ψ y) =
          ∑ x : G, ∑ y ∈ I, ∑ ψ : AddChar G ℂ, g x * ψ (y - x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [mul_assoc, RCLike.star_def, ← AddChar.map_neg_eq_conj,
        ← AddChar.map_add_eq_mul, add_comm (-x) y, ← sub_eq_add_neg]
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [h1]
  have h2 :
      (∑ y ∈ I, ∑ x : G, g x * ∑ ψ : AddChar G ℂ, ψ (y - x)) =
        ∑ y ∈ I, g y * (Fintype.card G : ℂ) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have h3 :
        (∑ x : G, g x * ∑ ψ : AddChar G ℂ, ψ (y - x)) =
          ∑ x : G, if x = y then g x * (Fintype.card G : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [AddChar.sum_apply_eq_ite]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
        simp [hxy, hsub]
    rw [h3, Finset.sum_ite_eq_of_mem' Finset.univ y _ (Finset.mem_univ y)]
  rw [h2, ← Finset.sum_mul, mul_comm]

/-- Parseval identity for the indicator of a finite subset `I ⊆ G`. -/
theorem parseval_finset {G : Type*} [AddCommGroup G] [Fintype G] (I : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖indHat I ψ‖ ^ 2 = (Fintype.card G : ℝ) * (I.card : ℝ) := by
  have hsum :
      (∑ ψ : AddChar G ℂ, indHat I ψ * star (indHat I ψ)) =
        (Fintype.card G : ℂ) * (I.card : ℂ) := by
    have hrew :
        (∑ ψ : AddChar G ℂ, indHat I ψ * star (indHat I ψ)) =
          ∑ ψ : AddChar G ℂ,
            (∑ x : G, (if x ∈ I then (1 : ℂ) else 0) * star (ψ x)) * indHat I ψ := by
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [mul_comm (indHat I ψ) (star (indHat I ψ))]
      congr 1
      have hite :
          (∑ x : G, (if x ∈ I then (1 : ℂ) else 0) * star (ψ x)) = ∑ x ∈ I, star (ψ x) := by
        have h1 :
            (∑ x : G, (if x ∈ I then (1 : ℂ) else 0) * star (ψ x)) =
              ∑ x : G, if x ∈ I then star (ψ x) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
        rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hite]
      unfold indHat
      rw [star_sum]
    rw [hrew, fourier_eval_finset (fun x => if x ∈ I then (1 : ℂ) else 0) I]
    have hcard : (∑ x ∈ I, if x ∈ I then (1 : ℂ) else 0) = (I.card : ℂ) := by
      calc
        (∑ x ∈ I, if x ∈ I then (1 : ℂ) else 0) = ∑ _x ∈ I, (1 : ℂ) :=
          Finset.sum_congr rfl fun x hx => if_pos hx
        _ = (I.card : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
  apply Complex.ofReal_inj.mp
  have hL :
      ((∑ ψ : AddChar G ℂ, ‖indHat I ψ‖ ^ 2 : ℝ) : ℂ) =
        ∑ ψ : AddChar G ℂ, indHat I ψ * star (indHat I ψ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ψ _ => complex_norm_sq_eq_mul_star (indHat I ψ)
  rw [hL]
  push_cast
  exact hsum

/-- Fourier duality identity for a rectangular sum on `G₁ × G₂`. -/
theorem duality_prod {G₁ G₂ : Type*} [AddCommGroup G₁] [Fintype G₁]
    [AddCommGroup G₂] [Fintype G₂]
    (K : G₁ → G₂ → ℂ) (I : Finset G₁) (J : Finset G₂) :
    ∑ u ∈ I, ∑ v ∈ J, K u v =
      ((Fintype.card G₁ : ℂ) * (Fintype.card G₂ : ℂ))⁻¹ *
        ∑ ψ₁ : AddChar G₁ ℂ, ∑ ψ₂ : AddChar G₂ ℂ,
          kernelDual K ψ₁ ψ₂ * indHat I ψ₁ * indHat J ψ₂ := by
  have h1 :
      (∑ ψ₁ : AddChar G₁ ℂ, ∑ ψ₂ : AddChar G₂ ℂ,
        kernelDual K ψ₁ ψ₂ * indHat I ψ₁ * indHat J ψ₂) =
        (Fintype.card G₁ : ℂ) * (Fintype.card G₂ : ℂ) * ∑ u ∈ I, ∑ v ∈ J, K u v := by
    have hstep1 :
        (∑ ψ₁ : AddChar G₁ ℂ, ∑ ψ₂ : AddChar G₂ ℂ,
          kernelDual K ψ₁ ψ₂ * indHat I ψ₁ * indHat J ψ₂) =
          ∑ ψ₁ : AddChar G₁ ℂ, indHat I ψ₁ *
            (∑ ψ₂ : AddChar G₂ ℂ,
              (∑ v : G₂, (∑ u : G₁, K u v * star (ψ₁ u)) * star (ψ₂ v)) * indHat J ψ₂) := by
      refine Finset.sum_congr rfl fun ψ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ₂ _ => ?_
      unfold kernelDual
      have hkd :
          (∑ u : G₁, ∑ v : G₂, K u v * star (ψ₁ u) * star (ψ₂ v)) =
            ∑ v : G₂, (∑ u : G₁, K u v * star (ψ₁ u)) * star (ψ₂ v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
      rw [hkd]
      ring
    rw [hstep1]
    have hstep2 :
        (∑ ψ₁ : AddChar G₁ ℂ, indHat I ψ₁ *
          (∑ ψ₂ : AddChar G₂ ℂ,
            (∑ v : G₂, (∑ u : G₁, K u v * star (ψ₁ u)) * star (ψ₂ v)) * indHat J ψ₂)) =
          (Fintype.card G₂ : ℂ) *
            ∑ ψ₁ : AddChar G₁ ℂ,
              (∑ u : G₁, (∑ v ∈ J, K u v) * star (ψ₁ u)) * indHat I ψ₁ := by
      have hinner : ∀ ψ₁ : AddChar G₁ ℂ,
          indHat I ψ₁ *
            (∑ ψ₂ : AddChar G₂ ℂ,
              (∑ v : G₂, (∑ u : G₁, K u v * star (ψ₁ u)) * star (ψ₂ v)) * indHat J ψ₂) =
            (Fintype.card G₂ : ℂ) *
              ((∑ u : G₁, (∑ v ∈ J, K u v) * star (ψ₁ u)) * indHat I ψ₁) := by
        intro ψ₁
        rw [fourier_eval_finset (fun v => ∑ u : G₁, K u v * star (ψ₁ u)) J]
        have hswap :
            (∑ v ∈ J, ∑ u : G₁, K u v * star (ψ₁ u)) =
              ∑ u : G₁, (∑ v ∈ J, K u v) * star (ψ₁ u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
        rw [hswap]
        ring
      rw [Finset.sum_congr rfl fun ψ₁ _ => hinner ψ₁, ← Finset.mul_sum]
    rw [hstep2, fourier_eval_finset (fun u => ∑ v ∈ J, K u v) I]
    ring
  have hcard1 : (Fintype.card G₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard2 : (Fintype.card G₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard12 : (Fintype.card G₁ : ℂ) * (Fintype.card G₂ : ℂ) ≠ 0 := mul_ne_zero hcard1 hcard2
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hcard12, one_mul]

/-! ## 2. Gram Elimination -/

/-- Complex weighted rectangular sum `∑ u ∈ I, ∑ v ∈ J, (μ u : ℂ) * (γ v : ℂ) * T u v`. -/
def rectSumC {α β : Type*} (T : α → β → ℂ) (μ : α → ℝ) (γ : β → ℝ)
    (I : Finset α) (J : Finset β) : ℂ :=
  ∑ u ∈ I, ∑ v ∈ J, (μ u : ℂ) * (γ v : ℂ) * T u v

/-- Gram matrix entry `∑ u ∈ I_all, (μ u : ℂ) * T u v₁ * star (T u v₂)`. -/
def gramEntry {α β : Type*} (T : α → β → ℂ) (μ : α → ℝ)
    (I_all : Finset α) (v₁ v₂ : β) : ℂ :=
  ∑ u ∈ I_all, (μ u : ℂ) * T u v₁ * star (T u v₂)

/-- Cauchy–Schwarz Gram elimination over `I ⊆ I_all`. -/
theorem gram_elimination {α β : Type*}
    (T : α → β → ℂ) (μ : α → ℝ) (γ : β → ℝ)
    (I I_all : Finset α) (J : Finset β)
    (hI : I ⊆ I_all) (hμ : ∀ u ∈ I_all, 0 ≤ μ u) :
    ‖rectSumC T μ γ I J‖ ^ 2 ≤
      (∑ u ∈ I, μ u) *
        (∑ v₁ ∈ J, ∑ v₂ ∈ J, (γ v₁ : ℂ) * (γ v₂ : ℂ) * gramEntry T μ I_all v₁ v₂).re := by
  let S : α → ℂ := fun u => ∑ v ∈ J, (γ v : ℂ) * T u v
  have hrect : rectSumC T μ γ I J = ∑ u ∈ I, (μ u : ℂ) * S u := by
    unfold rectSumC
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hnorm_le : ‖rectSumC T μ γ I J‖ ≤ ∑ u ∈ I, μ u * ‖S u‖ := by
    rw [hrect]
    refine (norm_sum_le I _).trans_eq ?_
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [norm_mul, Complex.norm_of_nonneg (hμ u (hI hu))]
  have hsq_le : ‖rectSumC T μ γ I J‖ ^ 2 ≤ (∑ u ∈ I, μ u * ‖S u‖) ^ 2 := by
    nlinarith [norm_nonneg (rectSumC T μ γ I J)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun u => Real.sqrt (μ u)) (fun u => Real.sqrt (μ u) * ‖S u‖)
  have hL : (∑ u ∈ I, Real.sqrt (μ u) * (Real.sqrt (μ u) * ‖S u‖)) = ∑ u ∈ I, μ u * ‖S u‖ := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hμ u (hI hu))]
  have hR1 : (∑ u ∈ I, Real.sqrt (μ u) ^ 2) = ∑ u ∈ I, μ u := by
    refine Finset.sum_congr rfl fun u hu => Real.sq_sqrt (hμ u (hI hu))
  have hR2 : (∑ u ∈ I, (Real.sqrt (μ u) * ‖S u‖) ^ 2) = ∑ u ∈ I, μ u * ‖S u‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [mul_pow, Real.sq_sqrt (hμ u (hI hu))]
  rw [hL, hR1, hR2] at hcs
  have hsub : ∑ u ∈ I, μ u * ‖S u‖ ^ 2 ≤ ∑ u ∈ I_all, μ u * ‖S u‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hI fun u hu _ => mul_nonneg (hμ u hu) (sq_nonneg _)
  have hμI_nn : 0 ≤ ∑ u ∈ I, μ u := Finset.sum_nonneg fun u hu => hμ u (hI hu)
  have hbound : ‖rectSumC T μ γ I J‖ ^ 2 ≤ (∑ u ∈ I, μ u) * ∑ u ∈ I_all, μ u * ‖S u‖ ^ 2 :=
    hsq_le.trans (hcs.trans (mul_le_mul_of_nonneg_left hsub hμI_nn))
  have hgram_eq :
      (∑ u ∈ I_all, μ u * ‖S u‖ ^ 2) =
        (∑ v₁ ∈ J, ∑ v₂ ∈ J, (γ v₁ : ℂ) * (γ v₂ : ℂ) * gramEntry T μ I_all v₁ v₂).re := by
    have hS_star (u : α) : star (S u) = ∑ v ∈ J, (γ v : ℂ) * star (T u v) := by
      dsimp only [S]
      rw [star_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_mul, complex_star_ofReal, mul_comm]
    have hC :
        (∑ u ∈ I_all, ((μ u * ‖S u‖ ^ 2 : ℝ) : ℂ)) =
          ∑ v₁ ∈ J, ∑ v₂ ∈ J, (γ v₁ : ℂ) * (γ v₂ : ℂ) * gramEntry T μ I_all v₁ v₂ := by
      have hterm : ∀ u ∈ I_all,
          ((μ u * ‖S u‖ ^ 2 : ℝ) : ℂ) =
            ∑ v₁ ∈ J, ∑ v₂ ∈ J, (γ v₁ : ℂ) * (γ v₂ : ℂ) * ((μ u : ℂ) * T u v₁ * star (T u v₂)) := by
        intro u _
        rw [Complex.ofReal_mul, complex_norm_sq_eq_mul_star]
        have hSprod : S u * star (S u) =
            ∑ v₁ ∈ J, ∑ v₂ ∈ J, (γ v₁ : ℂ) * (γ v₂ : ℂ) * (T u v₁ * star (T u v₂)) := by
          nth_rw 1 [show S u = ∑ v₁ ∈ J, (γ v₁ : ℂ) * T u v₁ from rfl]
          rw [hS_star u, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
          ring
        rw [hSprod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      unfold gramEntry
      rw [Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at hre
    exact hre
  rw [← hgram_eq]
  exact hbound

/-- Real specialization of `gram_elimination` for a real kernel `K : α → β → ℝ`. -/
theorem gram_elimination_real {α β : Type*}
    (K : α → β → ℝ) (μ : α → ℝ) (γ : β → ℝ)
    (I I_all : Finset α) (J : Finset β)
    (hI : I ⊆ I_all) (hμ : ∀ u ∈ I_all, 0 ≤ μ u) :
    (∑ u ∈ I, ∑ v ∈ J, μ u * γ v * K u v) ^ 2 ≤
      (∑ u ∈ I, μ u) *
        ∑ v₁ ∈ J, ∑ v₂ ∈ J, γ v₁ * γ v₂ * (∑ u ∈ I_all, μ u * K u v₁ * K u v₂) := by
  let T : α → β → ℂ := fun u v => (K u v : ℂ)
  have hgram := gram_elimination T μ γ I I_all J hI hμ
  have hrect : rectSumC T μ γ I J = ((∑ u ∈ I, ∑ v ∈ J, μ u * γ v * K u v : ℝ) : ℂ) := by
    unfold rectSumC
    push_cast
    rfl
  have hnorm : ‖rectSumC T μ γ I J‖ ^ 2 = (∑ u ∈ I, ∑ v ∈ J, μ u * γ v * K u v) ^ 2 := by
    rw [hrect, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hge : ∀ v₁ v₂, gramEntry T μ I_all v₁ v₂ =
      ((∑ u ∈ I_all, μ u * K u v₁ * K u v₂ : ℝ) : ℂ) := by
    intro v₁ v₂
    unfold gramEntry
    simp only [T, RCLike.star_def, Complex.conj_ofReal]
    push_cast
    rfl
  have hrhs :
      (∑ v₁ ∈ J, ∑ v₂ ∈ J, (γ v₁ : ℂ) * (γ v₂ : ℂ) * gramEntry T μ I_all v₁ v₂).re =
        ∑ v₁ ∈ J, ∑ v₂ ∈ J, γ v₁ * γ v₂ * (∑ u ∈ I_all, μ u * K u v₁ * K u v₂) := by
    have hcast :
        (∑ v₁ ∈ J, ∑ v₂ ∈ J, (γ v₁ : ℂ) * (γ v₂ : ℂ) * gramEntry T μ I_all v₁ v₂) =
          ((∑ v₁ ∈ J, ∑ v₂ ∈ J, γ v₁ * γ v₂ * (∑ u ∈ I_all, μ u * K u v₁ * K u v₂) : ℝ) : ℂ) := by
      simp_rw [hge]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [hnorm, hrhs] at hgram
  exact hgram

/-! ## 3. Primitive Dirichlet Character Orthogonality -/

/-- Orthogonality relation for primitive Dirichlet characters modulo `d` via Möbius inversion. -/
theorem primitive_char_orthogonality (d : ℕ) [NeZero d] (x y : ℤ)
    (hx : IsCoprime x d) (hy : IsCoprime y d) :
    ∑ χ ∈ Finset.univ.filter (DirichletCharacter.IsPrimitive (R := ℂ) (n := d)),
        χ x * star (χ y) =
      ∑ r ∈ d.divisors,
        (ArithmeticFunction.moebius (d / r) : ℂ) * (r.totient : ℂ) *
          (if (x : ZMod r) = (y : ZMod r) then 1 else 0) := by
  let f : ℕ → ℂ := fun r =>
    ∑ χ ∈ Finset.univ.filter (DirichletCharacter.IsPrimitive (R := ℂ) (n := r)),
      χ x * star (χ y)
  let g : ℕ → ℂ := fun r =>
    (r.totient : ℂ) * (if (x : ZMod r) = (y : ZMod r) then 1 else 0)
  let s : Set ℕ := {n : ℕ | n ∣ d}
  have hs : ∀ m n, m ∣ n → n ∈ s → m ∈ s := fun _ _ hmn hn => hmn.trans hn
  have hsum_on : ∀ n > 0, n ∈ s → (∑ r ∈ n.divisors, f r) = g n := by
    intro n hn_pos hn_dvd
    haveI : NeZero n := ⟨hn_pos.ne'⟩
    have hn0 : n ≠ 0 := hn_pos.ne'
    have isCoprime_of_dvd : ∀ {z : ℤ}, IsCoprime z d → IsCoprime z n := by
      intro z hz
      obtain ⟨k, hk⟩ := hn_dvd
      obtain ⟨a, b, hab⟩ := hz
      refine ⟨a, b * (k : ℤ), ?_⟩
      rw [hk, Nat.cast_mul] at hab
      linarith
    have hxn : IsCoprime x n := isCoprime_of_dvd hx
    have hyn : IsCoprime y n := isCoprime_of_dvd hy
    have h1 : (∑ r ∈ n.divisors, f r) = ∑ χ : DirichletCharacter ℂ n, χ x * star (χ y) := by
      have hfib :
          ∑ r ∈ n.divisors,
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.conductor = r),
              χ x * star (χ y) =
            ∑ χ : DirichletCharacter ℂ n, χ x * star (χ y) :=
        Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (DirichletCharacter ℂ n)))
          (t := n.divisors)
          (g := fun χ : DirichletCharacter ℂ n => χ.conductor)
          (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hn0⟩)
          (fun χ => χ x * star (χ y))
      have hr_eq : ∀ r ∈ n.divisors,
          f r =
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ n => χ.conductor = r),
              χ x * star (χ y) := by
        intro r hr_mem
        have hr : r ∣ n := Nat.dvd_of_mem_divisors hr_mem
        refine Finset.sum_nbij (DirichletCharacter.changeLevel (R := ℂ) hr) ?_ ?_ ?_ ?_
        · intro ψ hψ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
          rw [DirichletCharacter.conductor_changeLevel ψ hr]
          exact hψ
        · intro _ _ _ _ hEq
          exact DirichletCharacter.changeLevel_injective hr hEq
        · intro χ hχ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
          have hfac : χ.FactorsThrough r := hχ ▸ χ.factorsThrough_conductor
          obtain ⟨hr', ψ, hψ_eq⟩ := hfac
          have hψ_prim : ψ.IsPrimitive := by
            rw [DirichletCharacter.isPrimitive_def,
              ← DirichletCharacter.conductor_changeLevel ψ hr', ← hψ_eq, hχ]
          exact ⟨ψ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hψ_prim⟩),
            hψ_eq.symm⟩
        · intro ψ _
          rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hr hxn,
            DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hr hyn]
      rw [Finset.sum_congr rfl hr_eq]
      exact hfib
    have h2 : ∑ χ : DirichletCharacter ℂ n, χ x * star (χ y) = g n := by
      have hy_unit : IsUnit (y : ZMod n) := (ZMod.coe_int_isUnit_iff_isCoprime y n).mpr hyn.symm
      letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod n)ˣ) :=
        HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
      have hrewrite : ∀ χ : DirichletCharacter ℂ n,
          χ x * star (χ y) = χ (y : ZMod n)⁻¹ * χ (x : ZMod n) := by
        intro χ
        have hne : χ (y : ZMod n) ≠ 0 := (DirichletCharacter.apply_ne_zero_iff χ y).mpr hyn
        have hmul : χ (y : ZMod n) * χ (y : ZMod n)⁻¹ = 1 := by
          rw [← map_mul, ZMod.coe_int_mul_inv_eq_one hyn, map_one]
        have hinv : (χ (y : ZMod n))⁻¹ = χ (y : ZMod n)⁻¹ :=
          mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hmul])
        rw [MulChar.star_apply' χ (y : ZMod n), MulChar.inv_apply_eq_inv' χ (y : ZMod n),
          hinv, mul_comm]
      rw [Finset.sum_congr rfl fun χ _ => hrewrite χ]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy_unit (x : ZMod n)]
      by_cases hxy : (x : ZMod n) = (y : ZMod n)
      · simp [g, hxy]
      · simp [g, hxy, Ne.symm hxy]
    exact h1.trans h2
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (R := ℂ) (f := f) (g := g) s
    hs).mp hsum_on d (NeZero.pos d) (dvd_refl d)
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℂ) * g b)] at hinv
  change f d = _
  rw [← hinv]
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [g]
  ring

end

#print axioms parseval_finset
#print axioms duality_prod
#print axioms gram_elimination
#print axioms gram_elimination_real
#print axioms primitive_char_orthogonality

end TwinPrimes.BoundedGapSieve.K11FourierDualityGram
