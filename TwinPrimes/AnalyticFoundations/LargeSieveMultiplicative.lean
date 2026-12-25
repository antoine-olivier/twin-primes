import TwinPrimes.AnalyticFoundations.LargeSieveAdditive
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Multiplicative Large Sieve Inequality (Lot B2 Foundation)

Formalizes the multiplicative large sieve inequality without `sorry` or custom axioms,
building on `TwinPrimes.AnalyticFoundations.LargeSieveAdditive`:
1. `fareyPoints`, `farey_mem_Ico`, `farey_injOn`, `farey_separated`: Farey fractions `a / q`
   with `1 ≤ q ≤ Q`, `0 ≤ a < q`, `Nat.Coprime a q` lie in `[0, 1)`, are pairwise distinct,
   and are `1 / Q^2`-separated modulo `1`.
2. `stdAddChar`, `norm_sq_gaussSum_eq_modulus`, `primitive_char_sum_sq_le_farey`: Gauss-sum
   factorization (`‖τ(χ)‖^2 = q` for primitive `χ mod q`) and character orthogonality yield
   `(q / φ(q)) * ∑_{χ primitive mod q} ‖∑_{n ∈ I} a_n χ(n)‖^2 ≤ ∑_{(r, q)=1} ‖S(r / q)‖^2`.
3. `multiplicative_large_sieve`: summing over `q ∈ Finset.Icc 1 Q` and applying
   `LargeSieveAdditive.additive_large_sieve` at `δ = 1 / Q^2` yields the multiplicative large
   sieve bound with constant `Q^2 + π * N`.

@domain AnalyticFoundations
@role multiplicative-large-sieve
@status proved
@requires LargeSieveAdditive
@provides fareyPoints, farey_mem_Ico, farey_injOn, farey_separated, stdAddChar, norm_sq_gaussSum_eq_modulus, primitive_char_sum_sq_le_farey, multiplicative_large_sieve
@combines-with VaughanIdentity, LargeSieveAdditive, BombieriVinogradov
-/

namespace TwinPrimes.AnalyticFoundations.LargeSieveMultiplicative

open scoped BigOperators Classical
open TwinPrimes.AnalyticFoundations.LargeSieveAdditive (trigPoly additive_large_sieve)

/-! ## 1. Farey Fractions and `1 / Q^2` Separation Modulo `1` -/

/-- The finite set of reduced Farey pairs `(q, a)` with `1 ≤ q ≤ Q`, `0 ≤ a < q`,
and `Nat.Coprime a q`. -/
def fareyPoints (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.range Q)).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

lemma mem_fareyPoints_iff {Q : ℕ} {p : ℕ × ℕ} :
    p ∈ fareyPoints Q ↔
      p.1 ∈ Finset.Icc 1 Q ∧ p.2 ∈ (Finset.range p.1).filter (fun a => Nat.Coprime a p.1) := by
  simp only [fareyPoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _⟩, hlt, hcop⟩
    exact ⟨⟨h1, h2⟩, hlt, hcop⟩
  · rintro ⟨⟨h1, h2⟩, hlt, hcop⟩
    exact ⟨⟨⟨h1, h2⟩, lt_of_lt_of_le hlt h2⟩, hlt, hcop⟩

/-- Every reduced Farey fraction `a / q` with `1 ≤ q` and `a < q` lies in `[0, 1)`. -/
theorem farey_mem_Ico {q a : ℕ} (hq : 1 ≤ q)
    (ha : a ∈ (Finset.range q).filter (fun r => Nat.Coprime r q)) :
    (a : ℝ) / q ∈ Set.Ico (0 : ℝ) 1 := by
  rw [Finset.mem_filter, Finset.mem_range] at ha
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  refine ⟨div_nonneg (Nat.cast_nonneg a) hq_pos.le, ?_⟩
  rw [div_lt_one hq_pos]
  exact Nat.cast_lt.mpr ha.1

/-- **Farey Spacing**: for `Q ≥ 1`, distinct reduced Farey fractions `a₁ / q₁` and `a₂ / q₂`
with `1 ≤ q₁, q₂ ≤ Q` are `1 / (Q : ℝ) ^ 2`-separated modulo `1`. -/
theorem farey_separated {Q : ℕ} (hQ : 1 ≤ Q)
    {q₁ q₂ a₁ a₂ : ℕ}
    (hq₁ : q₁ ∈ Finset.Icc 1 Q)
    (ha₁ : a₁ ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁))
    (hq₂ : q₂ ∈ Finset.Icc 1 Q)
    (ha₂ : a₂ ∈ (Finset.range q₂).filter (fun a => Nat.Coprime a q₂))
    (hne : (q₁, a₁) ≠ (q₂, a₂)) (k : ℤ) :
    1 / (Q : ℝ) ^ 2 ≤ |(a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ - k| := by
  rw [Finset.mem_Icc] at hq₁ hq₂
  rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
  have hq₁_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (by omega)
  have hq₂_pos : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (by omega)
  let N : ℤ := (a₁ : ℤ) * q₂ - (a₂ : ℤ) * q₁ - k * (q₁ : ℤ) * q₂
  have hN_ne : N ≠ 0 := by
    intro hN
    have hcop₁ : IsCoprime (q₁ : ℤ) (a₁ : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr ha₁.2).symm
    have hq₁_dvd : (q₁ : ℤ) ∣ (q₂ : ℤ) :=
      hcop₁.dvd_of_dvd_mul_left ⟨(a₂ : ℤ) + k * q₂, by dsimp [N] at hN; linarith⟩
    have hcop₂ : IsCoprime (q₂ : ℤ) (a₂ : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr ha₂.2).symm
    have hq₂_dvd : (q₂ : ℤ) ∣ (q₁ : ℤ) :=
      hcop₂.dvd_of_dvd_mul_left ⟨(a₁ : ℤ) - k * q₁, by dsimp [N] at hN; linarith⟩
    have hq_eq : q₁ = q₂ :=
      Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hq₁_dvd) (Int.natCast_dvd_natCast.mp hq₂_dvd)
    dsimp only [N] at hN
    rw [← hq_eq] at hN ha₂
    have hmul : ((a₁ : ℤ) - a₂ - k * q₁) * q₁ = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with hdiff | hq0
    · have hk_eq : (a₁ : ℤ) - a₂ = k * q₁ := by linarith
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · have h1 : k * (q₁ : ℤ) ≤ -(q₁ : ℤ) := by nlinarith
        have h2 : -(q₁ : ℤ) < (a₁ : ℤ) - a₂ := by omega
        linarith
      · simp only [zero_mul] at hk_eq
        exact hne (Prod.ext hq_eq (by omega))
      · have h1 : (q₁ : ℤ) ≤ k * (q₁ : ℤ) := by nlinarith
        have h2 : (a₁ : ℤ) - a₂ < (q₁ : ℤ) := by omega
        linarith
    · omega
  have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
    have hZ : (1 : ℤ) ≤ |N| := by
      rcases lt_trichotomy N 0 with h | h | h
      · rw [abs_of_neg h]; omega
      · exact absurd h hN_ne
      · rw [abs_of_pos h]; omega
    exact_mod_cast hZ
  have h_eq_frac : (a₁ : ℝ) / q₁ - (a₂ : ℝ) / q₂ - k = (N : ℝ) / ((q₁ : ℝ) * q₂) := by
    dsimp [N]
    push_cast
    field_simp
  rw [h_eq_frac, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
  have hqq_le : (q₁ : ℝ) * q₂ ≤ (Q : ℝ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ Q := Nat.cast_le.mpr hq₁.2
    have h2 : (q₂ : ℝ) ≤ Q := Nat.cast_le.mpr hq₂.2
    nlinarith
  calc
    1 / (Q : ℝ) ^ 2 ≤ 1 / ((q₁ : ℝ) * q₂) :=
      one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hqq_le
    _ ≤ |(N : ℝ)| / ((q₁ : ℝ) * q₂) :=
      div_le_div_of_nonneg_right hN_abs (mul_pos hq₁_pos hq₂_pos).le

/-- Distinct Farey pairs `(q, a)` of order `Q ≥ 1` map to pairwise distinct points `a / q`
in `[0, 1)`. -/
theorem farey_injOn {Q : ℕ} (hQ : 1 ≤ Q) :
    Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℝ) / p.1) (fareyPoints Q : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, mem_fareyPoints_iff] at hp₁ hp₂
  by_contra hne
  have hsep := farey_separated hQ hp₁.1 hp₁.2 hp₂.1 hp₂.2 hne 0
  dsimp only at heq
  rw [heq, sub_self, Int.cast_zero, sub_zero, abs_zero] at hsep
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
  linarith

/-! ## 2. Gauss Sums and Orthogonality for Primitive Dirichlet Characters -/

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']

private lemma card_filter_isUnit_zmod (q : ℕ) [NeZero q] :
    ((Finset.univ : Finset (ZMod q)).filter IsUnit).card = Nat.totient q := by
  rw [← ZMod.card_units_eq_totient q, ← Finset.card_univ]
  refine (Finset.card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
    (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
    (fun u₁ _ u₂ _ h => Units.ext h)
    (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, rfl⟩)).symm

/-- Standard primitive additive character on `ZMod q` (`q ≥ 1`) given by
`e_q x = exp (2 π i x.val / q)`. -/
noncomputable def stdAddChar (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ :=
  AddChar.zmodChar q (Complex.isPrimitiveRoot_exp q (NeZero.ne q)).pow_eq_one

private lemma stdAddChar_isPrimitive (q : ℕ) [NeZero q] : (stdAddChar q).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root q (Complex.isPrimitiveRoot_exp q (NeZero.ne q))

private lemma stdAddChar_int_mul_nat (q : ℕ) [NeZero q] (n : ℤ) (r : ℕ) :
    stdAddChar q ((n : ZMod q) * (r : ZMod q)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (((r : ℝ) / q : ℝ) : ℂ)) := by
  rw [← zsmul_eq_mul (r : ZMod q) n, AddChar.map_zsmul_eq_zpow]
  dsimp [stdAddChar]
  rw [AddChar.zmodChar_apply', ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- For any primitive Dirichlet character `ψ mod q` (`q ≥ 1`), the Gauss sum against
`stdAddChar q` satisfies `‖gaussSum ψ (stdAddChar q)‖ ^ 2 = q`. -/
theorem norm_sq_gaussSum_eq_modulus {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (hψ : ψ.IsPrimitive) :
    ‖gaussSum ψ (stdAddChar q)‖ ^ 2 = (q : ℝ) := by
  let e : AddChar (ZMod q) ℂ := stdAddChar q
  have h_way1 : ∑ r : ZMod q, ‖gaussSum ψ (e.mulShift r)‖ ^ 2 =
      (Nat.totient q : ℝ) * ‖gaussSum ψ e‖ ^ 2 := by
    have h_term : ∀ r : ZMod q, ‖gaussSum ψ (e.mulShift r)‖ ^ 2 =
        (if IsUnit r then (1 : ℝ) else 0) * ‖gaussSum ψ e‖ ^ 2 := by
      intro r
      rw [gaussSum_mulShift_of_isPrimitive e hψ r, norm_mul, mul_pow]
      congr 1
      by_cases hr : IsUnit r
      · rw [if_pos hr, ← hr.unit_spec, DirichletCharacter.unit_norm_eq_one ψ⁻¹ hr.unit, one_pow]
      · rw [if_neg hr, MulChar.map_nonunit ψ⁻¹ hr, norm_zero, zero_pow two_ne_zero]
    simp_rw [h_term, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_boole, card_filter_isUnit_zmod]
  have h_way2_complex : ∑ r : ZMod q, (‖gaussSum ψ (e.mulShift r)‖ ^ 2 : ℂ) =
      ((q : ℝ) : ℂ) * ((Nat.totient q : ℝ) : ℂ) := by
    have h_expand : ∀ r : ZMod q, (‖gaussSum ψ (e.mulShift r)‖ ^ 2 : ℂ) =
        ∑ x : ZMod q, ∑ y : ZMod q, (ψ x * star (ψ y)) * e (r * (x - y)) := by
      intro r
      rw [← mul_star_eq_norm_sq]
      simp only [gaussSum, AddChar.mulShift_apply, star_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul]
      have he_star : star (e (r * y)) = e (-(r * y)) := by
        rw [Complex.star_def,
          AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos q),
          AddChar.inv_apply]
      have he_mul : e (r * x) * e (-(r * y)) = e (r * (x - y)) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        ψ x * e (r * x) * (star (e (r * y)) * star (ψ y))
            = (ψ x * star (ψ y)) * (e (r * x) * star (e (r * y))) := by ring
        _ = (ψ x * star (ψ y)) * e (r * (x - y)) := by rw [he_star, he_mul]
    simp_rw [h_expand]
    rw [Finset.sum_comm]
    have h_swap : (∑ x : ZMod q, ∑ r : ZMod q, ∑ y : ZMod q,
          (ψ x * star (ψ y)) * e (r * (x - y))) =
        ∑ x : ZMod q, ∑ y : ZMod q, (ψ x * star (ψ y)) * ∑ r : ZMod q, e (r * (x - y)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    rw [h_swap]
    have he_prim : e.IsPrimitive := stdAddChar_isPrimitive q
    have h_ortho : ∀ x y : ZMod q, ∑ r : ZMod q, e (r * (x - y)) =
        if y = x then ((q : ℝ) : ℂ) else 0 := by
      intro x y
      rw [AddChar.sum_mulShift (x - y) he_prim, ZMod.card]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (sub_eq_zero.mp h1).symm h2
      · exact absurd (by subst h2; simp) h1
      · simp
    simp_rw [h_ortho, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, mul_comm _ ((q : ℝ) : ℂ)]
    congr 1
    have h_unit_sum : ∑ x : ZMod q, ψ x * star (ψ x) = ((Nat.totient q : ℝ) : ℂ) := by
      have h_pt : ∀ x : ZMod q, ψ x * star (ψ x) = if IsUnit x then (1 : ℂ) else 0 := by
        intro x
        by_cases hx : IsUnit x
        · rw [if_pos hx, mul_star_eq_norm_sq, ← hx.unit_spec,
            DirichletCharacter.unit_norm_eq_one ψ hx.unit]
          simp
        · rw [if_neg hx, MulChar.map_nonunit ψ hx, zero_mul]
      simp_rw [h_pt, Finset.sum_boole, card_filter_isUnit_zmod]
      norm_cast
    exact h_unit_sum
  have h_way2 : ∑ r : ZMod q, ‖gaussSum ψ (e.mulShift r)‖ ^ 2 =
      (q : ℝ) * (Nat.totient q : ℝ) := by
    have hre := congrArg Complex.re h_way2_complex
    rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  have hφ_ne : (Nat.totient q : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))).ne'
  exact mul_left_cancel₀ hφ_ne (h_way1.symm.trans (h_way2.trans (mul_comm _ _)))

/-- **Gauss-Sum & Orthogonality Bound for Primitive Characters**: for any modulus `q ≥ 1`,
complex coefficients `a : ℤ → ℂ`, and finite index set `I : Finset ℤ`,
`((q : ℝ) / (Nat.totient q : ℝ)) * ∑_{χ primitive} ‖∑ n ∈ I, a n * χ n‖ ^ 2 ≤ ∑_{(r, q)=1} ‖trigPoly a I (r / q)‖ ^ 2`. -/
theorem primitive_char_sum_sq_le_farey {q : ℕ} (hq : 1 ≤ q) (a : ℤ → ℂ) (I : Finset ℤ) :
    ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ I, a n * χ n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖trigPoly a I ((r : ℝ) / q)‖ ^ 2 := by
  haveI : NeZero q := ⟨by omega⟩
  let e : AddChar (ZMod q) ℂ := stdAddChar q
  let T : ZMod q → ℂ := fun x => ∑ n ∈ I, a n * e ((n : ZMod q) * x)
  have h_sq_eq : ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      (q : ℝ) * ‖∑ n ∈ I, a n * χ n‖ ^ 2 = ‖∑ x : ZMod q, χ⁻¹ x * T x‖ ^ 2 := by
    intro χ hχ
    have hχ_inv : χ⁻¹.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
      exact hχ
    have hτ : ‖gaussSum χ⁻¹ e‖ ^ 2 = (q : ℝ) :=
      norm_sq_gaussSum_eq_modulus χ⁻¹ hχ_inv
    have h_factor : gaussSum χ⁻¹ e * ∑ n ∈ I, a n * χ n =
        ∑ x : ZMod q, χ⁻¹ x * T x := by
      rw [Finset.mul_sum]
      have h_term : ∀ n ∈ I, gaussSum χ⁻¹ e * (a n * χ n) =
          ∑ x : ZMod q, χ⁻¹ x * (a n * e ((n : ZMod q) * x)) := by
        intro n _
        have hgs := gaussSum_mulShift_of_isPrimitive e hχ_inv (n : ZMod q)
        rw [inv_inv] at hgs
        calc
          gaussSum χ⁻¹ e * (a n * χ n)
              = a n * (χ (n : ZMod q) * gaussSum χ⁻¹ e) := by ring
          _ = a n * gaussSum χ⁻¹ (e.mulShift (n : ZMod q)) := by rw [hgs]
          _ = a n * ∑ x : ZMod q, χ⁻¹ x * e ((n : ZMod q) * x) := by
              simp only [gaussSum, AddChar.mulShift_apply]
          _ = ∑ x : ZMod q, χ⁻¹ x * (a n * e ((n : ZMod q) * x)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl h_term, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [T]
      rw [Finset.mul_sum]
    rw [← hτ, ← mul_pow, ← norm_mul, h_factor]
  have h_prim_le_all :
      (q : ℝ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ I, a n * χ n‖ ^ 2 ≤
        ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ⁻¹ x * T x‖ ^ 2 := by
    rw [Finset.mul_sum]
    have h_congr : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          (q : ℝ) * ‖∑ n ∈ I, a n * χ n‖ ^ 2 =
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ x : ZMod q, χ⁻¹ x * T x‖ ^ 2 :=
      Finset.sum_congr rfl fun χ hχ => h_sq_eq χ (Finset.mem_filter.mp hχ).2
    rw [h_congr]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  have h_all_complex :
      ∑ χ : DirichletCharacter ℂ q, (‖∑ x : ZMod q, χ⁻¹ x * T x‖ ^ 2 : ℂ) =
        ((Nat.totient q : ℝ) : ℂ) *
          ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, (‖T x‖ ^ 2 : ℂ) := by
    have h_exp : ∀ χ : DirichletCharacter ℂ q,
        (‖∑ x : ZMod q, χ⁻¹ x * T x‖ ^ 2 : ℂ) =
          ∑ x : ZMod q, ∑ y : ZMod q, (T x * star (T y)) * (χ⁻¹ x * χ y) := by
      intro χ
      rw [← mul_star_eq_norm_sq]
      simp only [star_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul, MulChar.star_apply', inv_inv]
      ring
    simp_rw [h_exp]
    rw [Finset.sum_comm]
    have h_swap : (∑ x : ZMod q, ∑ χ : DirichletCharacter ℂ q, ∑ y : ZMod q,
          (T x * star (T y)) * (χ⁻¹ x * χ y)) =
        ∑ x : ZMod q, ∑ y : ZMod q,
          (T x * star (T y)) * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    rw [h_swap]
    have h_inner : ∀ x : ZMod q,
        (∑ y : ZMod q, (T x * star (T y)) * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y) =
          if IsUnit x then ((Nat.totient q : ℝ) : ℂ) * (‖T x‖ ^ 2 : ℂ) else 0 := by
      intro x
      by_cases hx : IsUnit x
      · rw [if_pos hx]
        have h_inv_x : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ x = χ x⁻¹ := by
          intro χ
          calc
            χ⁻¹ x = (χ x)⁻¹ := MulChar.inv_apply_eq_inv' χ x
            _ = (χ x)⁻¹ * (χ x * χ x⁻¹) := by
                rw [← map_mul, ZMod.mul_inv_of_unit x hx, map_one, mul_one]
            _ = ((χ x)⁻¹ * χ x) * χ x⁻¹ := by ring
            _ = χ x⁻¹ := by
                rw [inv_mul_cancel₀ (MulChar.apply_ne_zero_iff.mpr hx), one_mul]
        have h_orth : ∀ y : ZMod q,
            ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y =
              if y = x then ((Nat.totient q : ℝ) : ℂ) else 0 := by
          intro y
          simp_rw [h_inv_x]
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y]
          split_ifs with h1 h2 h2
          · norm_cast
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · rfl
        simp_rw [h_orth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_star_eq_norm_sq, mul_comm]
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun y _ => ?_
        have h_zero : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ y = 0 :=
          Finset.sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit χ⁻¹ hx, zero_mul]
        rw [h_zero, mul_zero]
    simp_rw [h_inner]
    rw [Finset.mul_sum, Finset.sum_filter]
  have h_all_real :
      ∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, χ⁻¹ x * T x‖ ^ 2 =
        (Nat.totient q : ℝ) *
          ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖T x‖ ^ 2 := by
    have hre := congrArg Complex.re h_all_complex
    rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum] at hre
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre
  have h_sum_farey :
      ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, ‖T x‖ ^ 2 =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖trigPoly a I ((r : ℝ) / q)‖ ^ 2 := by
    refine (Finset.sum_bij (fun (r : ℕ) _ => (r : ZMod q)) ?_ ?_ ?_ ?_).symm
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime r q).mpr hr.2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt hr₁.1, ZMod.val_natCast_of_lt hr₂.1] at hval
    · intro x hx
      rw [Finset.mem_filter] at hx
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
        ZMod.natCast_zmod_val x⟩
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hx.2
    · intro r _
      congr 2
      dsimp [T, trigPoly]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [stdAddChar_int_mul_nat q n r]
  have h_le :
      (q : ℝ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ I, a n * χ n‖ ^ 2 ≤
        (Nat.totient q : ℝ) *
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖trigPoly a I ((r : ℝ) / q)‖ ^ 2 := by
    rw [← h_sum_farey, ← h_all_real]
    exact h_prim_le_all
  have hφ_pos : (0 : ℝ) < Nat.totient q := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  calc
    ((q : ℝ) / (Nat.totient q : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          ‖∑ n ∈ I, a n * χ n‖ ^ 2
        = ((q : ℝ) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              ‖∑ n ∈ I, a n * χ n‖ ^ 2) / (Nat.totient q : ℝ) := by ring
    _ ≤ ((Nat.totient q : ℝ) *
            ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ‖trigPoly a I ((r : ℝ) / q)‖ ^ 2) / (Nat.totient q : ℝ) :=
          div_le_div_of_nonneg_right h_le hφ_pos.le
    _ = ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖trigPoly a I ((r : ℝ) / q)‖ ^ 2 := by
          field_simp [hφ_pos.ne']

/-! ## 3. Multiplicative Large Sieve Inequality -/

/-- **Multiplicative Large Sieve Inequality**: for any level `Q : ℕ`, integer interval
`Finset.Ico M (M + N)`, and complex coefficients `a : ℤ → ℂ`,
`∑ q ∈ Finset.Icc 1 Q, (q / φ(q)) * ∑_{χ primitive mod q} ‖∑ n ∈ Ico M (M + N), a n * χ n‖^2 ≤ (Q^2 + π * N) * ∑ n ∈ Ico M (M + N), ‖a n‖^2`. -/
theorem multiplicative_large_sieve (Q : ℕ) (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Ico M (M + N), a n * χ n‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * N) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp only [Nat.not_lt_zero, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, Nat.cast_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    refine mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have h_step1 :
        ∑ q ∈ Finset.Icc 1 Q,
            ((q : ℝ) / (Nat.totient q : ℝ)) *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
                ‖∑ n ∈ Finset.Ico M (M + N), a n * χ n‖ ^ 2 ≤
          ∑ q ∈ Finset.Icc 1 Q,
            ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ‖trigPoly a (Finset.Ico M (M + N)) ((r : ℝ) / q)‖ ^ 2 :=
      Finset.sum_le_sum fun q hq =>
        primitive_char_sum_sq_le_farey (Finset.mem_Icc.mp hq).1 a (Finset.Ico M (M + N))
    have h_double :
        ∑ p ∈ fareyPoints Q, ‖trigPoly a (Finset.Ico M (M + N)) ((p.2 : ℝ) / p.1)‖ ^ 2 =
          ∑ q ∈ Finset.Icc 1 Q,
            ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ‖trigPoly a (Finset.Ico M (M + N)) ((r : ℝ) / q)‖ ^ 2 := by
      simpa using (Finset.sum_finset_product' (fareyPoints Q) (Finset.Icc 1 Q)
        (fun q => (Finset.range q).filter (fun r => Nat.Coprime r q))
        (f := fun q r => ‖trigPoly a (Finset.Ico M (M + N)) ((r : ℝ) / q)‖ ^ 2)
        (fun _ => mem_fareyPoints_iff))
    have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
    have hδ_pos : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 := by positivity
    have hδ_le : 1 / (Q : ℝ) ^ 2 ≤ 1 := by
      have hQ_sq : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
        nlinarith
      exact (div_le_one (by positivity)).mpr hQ_sq
    have hsep : ∀ p₁ ∈ fareyPoints Q, ∀ p₂ ∈ fareyPoints Q, p₁ ≠ p₂ → ∀ k : ℤ,
        1 / (Q : ℝ) ^ 2 ≤ |(p₁.2 : ℝ) / p₁.1 - (p₂.2 : ℝ) / p₂.1 - k| := by
      intro p₁ hp₁ p₂ hp₂ hne k
      rw [mem_fareyPoints_iff] at hp₁ hp₂
      exact farey_separated hQ hp₁.1 hp₁.2 hp₂.1 hp₂.2 hne k
    have h_add := additive_large_sieve (fareyPoints Q) (fun p => (p.2 : ℝ) / p.1)
      hδ_pos hδ_le hsep M N a
    have h_inv : 1 / (1 / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by field_simp
    rw [h_inv] at h_add
    rw [h_double] at h_add
    exact h_step1.trans h_add

#print axioms farey_separated
#print axioms farey_injOn
#print axioms norm_sq_gaussSum_eq_modulus
#print axioms primitive_char_sum_sq_le_farey
#print axioms multiplicative_large_sieve

end TwinPrimes.AnalyticFoundations.LargeSieveMultiplicative
