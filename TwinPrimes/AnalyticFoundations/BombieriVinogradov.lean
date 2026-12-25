import TwinPrimes.AnalyticFoundations.VaughanIdentity
import TwinPrimes.AnalyticFoundations.LargeSieveMultiplicative
import Mathlib.Tactic

/-!
# Bombieri–Vinogradov Assembly (Lot C)

Assembles Vaughan's identity (`TwinPrimes.AnalyticFoundations.VaughanIdentity`) and
the multiplicative large sieve (`TwinPrimes.AnalyticFoundations.LargeSieveMultiplicative`),
isolating the small-modulus Siegel–Walfisz bound in `SiegelWalfiszInput`:
1. `psiAP`, `psiChar`: Chebyshev arithmetic-progression sum `ψ(N; q, a)` and character
   sum `ψ(N, χ)` over `Finset.Icc 1 N`.
2. `psiAP_sub_principal_eq_char_avg`, `norm_psiAP_sub_principal_le`: exact character
   orthogonality decomposing `ψ(N; q, a) - ψ(N, χ₀) / φ(q)` into non-principal
   characters `χ ≠ 1` and its triangle-inequality norm bound.
3. `bilinear_large_sieve`: bilinear large sieve bound for `∑_{q ≤ Q} (q / φ(q)) ∑_{χ prim} |∑_{m,n} α_m β_n χ(mn)|`
   via character factorization, Cauchy–Schwarz on `(q, χ)`, and two applications of
   `LargeSieveMultiplicative.multiplicative_large_sieve`.
4. `psiChar_vaughan_decomposition`, `norm_psiChar_vaughan_le`: Vaughan decomposition of
   `psiChar N χ` into its four finite sums (small `n ≤ V`, Type I `log`, Type I bilinear
   `d ≤ U * V`, and Type II `k > U, m > V`).
5. `apMaxError`, `SiegelWalfiszInput`, `averaged_ap_error_split`: splits the averaged
   maximal AP error over `1 ≤ q ≤ Q` into the small-modulus Siegel–Walfisz contribution
   `1 ≤ q ≤ Q₀` and the large-modulus character-sum average `Q₀ < q ≤ Q`.

@domain AnalyticFoundations
@role bombieri-vinogradov-assembly
@status proved
@requires VaughanIdentity, LargeSieveMultiplicative
@provides psiAP, psiChar, psiAP_sub_principal_eq_char_avg, norm_psiAP_sub_principal_le, bilinear_large_sieve, psiChar_vaughan_decomposition, norm_psiChar_vaughan_le, apMaxError, apMaxError_nonneg, norm_psiAP_sub_principal_le_apMaxError, apMaxError_le, SiegelWalfiszInput, averaged_ap_error_split
@combines-with VaughanIdentity, LargeSieveMultiplicative, AnalyticOverHalfContract
-/

namespace TwinPrimes.AnalyticFoundations.BombieriVinogradov

open scoped BigOperators Classical
open TwinPrimes.AnalyticFoundations

/-! ## 1. Chebyshev Arithmetic-Progression and Character Sums -/

/-- Chebyshev prime-power counting function `ψ(N; q, a)` in the arithmetic progression
`n ≡ a [MOD q]` up to `N`. -/
noncomputable def psiAP (N q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ a [MOD q]),
    ArithmeticFunction.vonMangoldt n

/-- Twisted Chebyshev character sum `ψ(N, χ) = ∑_{1 ≤ n ≤ N} Λ(n) χ(n)` for a
complex Dirichlet character `χ` of modulus `q`. -/
noncomputable def psiChar (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n

/-! ## 2. Exact AP-to-Characters Orthogonality -/

/-- Exact character-orthogonality identity for `ψ(N; q, a)` when `q ≥ 1` and
`Nat.Coprime a q`, isolating the principal character `1` from `χ ≠ 1`. -/
theorem psiAP_sub_principal_eq_char_avg (N q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    ((psiAP N q a : ℂ) -
        psiChar N (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)) =
      (1 / (Nat.totient q : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          χ⁻¹ a * psiChar N χ := by
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have h_inv_a : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) = χ (a : ZMod q)⁻¹ := by
    intro χ
    calc
      χ⁻¹ (a : ZMod q) = (χ (a : ZMod q))⁻¹ := MulChar.inv_apply_eq_inv' χ (a : ZMod q)
      _ = (χ (a : ZMod q))⁻¹ * (χ (a : ZMod q) * χ (a : ZMod q)⁻¹) := by
          rw [← map_mul, ZMod.mul_inv_of_unit (a : ZMod q) ha_unit, map_one, mul_one]
      _ = ((χ (a : ZMod q))⁻¹ * χ (a : ZMod q)) * χ (a : ZMod q)⁻¹ := by ring
      _ = χ (a : ZMod q)⁻¹ := by
          rw [inv_mul_cancel₀ (MulChar.apply_ne_zero_iff.mpr ha_unit), one_mul]
  have h_total :
      ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * psiChar N χ =
        (psiAP N q a : ℂ) * (Nat.totient q : ℂ) := by
    simp_rw [psiChar, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h_term : ∀ n ∈ Finset.Icc 1 N,
        ∑ χ : DirichletCharacter ℂ q,
            χ⁻¹ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) =
          if n ≡ a [MOD q] then
            (ArithmeticFunction.vonMangoldt n : ℂ) * (Nat.totient q : ℂ)
          else 0 := by
      intro n _
      have h_pull :
          ∑ χ : DirichletCharacter ℂ q,
              χ⁻¹ (a : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n) =
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ (n : ZMod q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [h_inv_a χ]
        ring
      rw [h_pull, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (n : ZMod q)]
      have h_iff : (a : ZMod q) = (n : ZMod q) ↔ n ≡ a [MOD q] := by
        rw [eq_comm, ZMod.natCast_eq_natCast_iff]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (h_iff.mp h1) h2
      · exact absurd (h_iff.mpr h2) h1
      · rw [mul_zero]
    rw [Finset.sum_congr rfl h_term, ← Finset.sum_filter, ← Finset.sum_mul, psiAP,
      Complex.ofReal_sum]
  have h1 : (1 : DirichletCharacter ℂ q)⁻¹ (a : ZMod q) = 1 := by
    rw [inv_one, MulChar.one_apply ha_unit]
  have h_split :
      ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * psiChar N χ =
        psiChar N (1 : DirichletCharacter ℂ q) +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            χ⁻¹ (a : ZMod q) * psiChar N χ := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ⁻¹ (a : ZMod q) * psiChar N χ)
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    rw [h1, one_mul]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext χ
    simp [Finset.mem_erase]
  have h_eq :
      (psiAP N q a : ℂ) * (Nat.totient q : ℂ) - psiChar N (1 : DirichletCharacter ℂ q) =
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          χ⁻¹ (a : ZMod q) * psiChar N χ := by
    rw [← h_total, h_split]
    ring
  have hφ_ne : (Nat.totient q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  calc
    (psiAP N q a : ℂ) - psiChar N (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)
        = ((psiAP N q a : ℂ) * (Nat.totient q : ℂ) -
            psiChar N (1 : DirichletCharacter ℂ q)) / (Nat.totient q : ℂ) := by
          field_simp [hφ_ne]
    _ = (1 / (Nat.totient q : ℂ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            χ⁻¹ a * psiChar N χ := by
          rw [h_eq, one_div, inv_mul_eq_div]

/-- Triangle-inequality bound for the arithmetic-progression Chebyshev error
in terms of non-principal character sums `‖psiChar N χ‖`. -/
theorem norm_psiAP_sub_principal_le (N q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    ‖(psiAP N q a : ℂ) -
        psiChar N (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖ ≤
      (1 / (Nat.totient q : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖psiChar N χ‖ := by
  rw [psiAP_sub_principal_eq_char_avg N q a ha, norm_mul, one_div, norm_inv,
    Complex.norm_natCast, one_div]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun χ _ => ?_
  rw [norm_mul]
  calc
    ‖χ⁻¹ (a : ZMod q)‖ * ‖psiChar N χ‖
        ≤ 1 * ‖psiChar N χ‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ⁻¹ (a : ZMod q))
            (norm_nonneg _)
    _ = ‖psiChar N χ‖ := one_mul _

/-! ## 3. Bilinear Large Sieve -/

private lemma large_sieve_Icc_one (Q M : ℕ) (γ : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 M, γ n * χ n‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + Real.pi * M) * ∑ n ∈ Finset.Icc 1 M, ‖γ n‖ ^ 2 := by
  let a : ℤ → ℂ := fun k => γ k.toNat
  have h_sum_char : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ∑ n ∈ Finset.Icc 1 M, γ n * χ n =
        ∑ k ∈ Finset.Ico (1 : ℤ) ((1 : ℤ) + M), a k * χ k := by
    intro q χ
    refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico]
      omega
    · intro n₁ _ n₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · intro n _
      dsimp [a]
      rw [Int.cast_natCast]
  have h_sum_norm :
      ∑ n ∈ Finset.Icc 1 M, ‖γ n‖ ^ 2 =
        ∑ k ∈ Finset.Ico (1 : ℤ) ((1 : ℤ) + M), ‖a k‖ ^ 2 := by
    refine Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ)) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_Ico]
      omega
    · intro n₁ _ n₂ _ h
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · intro n _
      dsimp [a]
  simp_rw [h_sum_char]
  rw [h_sum_norm]
  exact LargeSieveMultiplicative.multiplicative_large_sieve Q 1 M a

/-- **Bilinear Large Sieve Inequality**: for any `Q M₁ M₂ : ℕ` and complex sequences
`α β : ℕ → ℂ`, factoring `χ (m * n) = χ m * χ n`, applying Cauchy–Schwarz over
primitive pairs `(q, χ)`, and invoking `LargeSieveMultiplicative.multiplicative_large_sieve`
twice yields the bilinear bound with factor `√((Q² + π M₁)(Q² + π M₂))`. -/
theorem bilinear_large_sieve (Q M₁ M₂ : ℕ) (α β : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc 1 M₁, ∑ n ∈ Finset.Icc 1 M₂, α m * β n * χ (m * n)‖ ≤
      Real.sqrt (((Q : ℝ) ^ 2 + Real.pi * M₁) * ((Q : ℝ) ^ 2 + Real.pi * M₂)) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 M₁, ‖α m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 M₂, ‖β n‖ ^ 2) := by
  let prim : (q : ℕ) → Finset (DirichletCharacter ℂ q) := fun q =>
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  let P : Finset ((q : ℕ) × DirichletCharacter ℂ q) :=
    (Finset.Icc 1 Q).sigma prim
  let w : ℕ → ℝ := fun q => (q : ℝ) / (Nat.totient q : ℝ)
  let S₁ : (q : ℕ) → DirichletCharacter ℂ q → ℝ := fun q χ =>
    ‖∑ m ∈ Finset.Icc 1 M₁, α m * χ m‖
  let S₂ : (q : ℕ) → DirichletCharacter ℂ q → ℝ := fun q χ =>
    ‖∑ n ∈ Finset.Icc 1 M₂, β n * χ n‖
  have h_factor : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ‖∑ m ∈ Finset.Icc 1 M₁, ∑ n ∈ Finset.Icc 1 M₂, α m * β n * χ (m * n)‖ =
        S₁ q χ * S₂ q χ := by
    intro q χ
    dsimp [S₁, S₂]
    rw [← norm_mul]
    congr 1
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul]
    ring
  have h_lhs_eq :
      ∑ q ∈ Finset.Icc 1 Q,
          w q * ∑ χ ∈ prim q,
            ‖∑ m ∈ Finset.Icc 1 M₁, ∑ n ∈ Finset.Icc 1 M₂, α m * β n * χ (m * n)‖ =
        ∑ p ∈ P, (Real.sqrt (w p.1) * S₁ p.1 p.2) * (Real.sqrt (w p.1) * S₂ p.1 p.2) := by
    have h_inner :
        ∑ q ∈ Finset.Icc 1 Q,
            w q * ∑ χ ∈ prim q,
              ‖∑ m ∈ Finset.Icc 1 M₁, ∑ n ∈ Finset.Icc 1 M₂, α m * β n * χ (m * n)‖ =
          ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ prim q, w q * (S₁ q χ * S₂ q χ) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [h_factor q χ]
    rw [h_inner, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun p _ => ?_
    have hw : 0 ≤ w p.1 := by dsimp [w]; positivity
    calc
      w p.1 * (S₁ p.1 p.2 * S₂ p.1 p.2)
          = (Real.sqrt (w p.1) * Real.sqrt (w p.1)) * (S₁ p.1 p.2 * S₂ p.1 p.2) := by
            rw [Real.mul_self_sqrt hw]
      _ = (Real.sqrt (w p.1) * S₁ p.1 p.2) * (Real.sqrt (w p.1) * S₂ p.1 p.2) := by ring
  have h_cs :
      ∑ p ∈ P, (Real.sqrt (w p.1) * S₁ p.1 p.2) * (Real.sqrt (w p.1) * S₂ p.1 p.2) ≤
        Real.sqrt (∑ p ∈ P, (Real.sqrt (w p.1) * S₁ p.1 p.2) ^ 2) *
          Real.sqrt (∑ p ∈ P, (Real.sqrt (w p.1) * S₂ p.1 p.2) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt P
      (fun p => Real.sqrt (w p.1) * S₁ p.1 p.2)
      (fun p => Real.sqrt (w p.1) * S₂ p.1 p.2)
  have h_sq₁ :
      ∑ p ∈ P, (Real.sqrt (w p.1) * S₁ p.1 p.2) ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ prim q, S₁ q χ ^ 2 := by
    have h_pt : ∀ p ∈ P, (Real.sqrt (w p.1) * S₁ p.1 p.2) ^ 2 = w p.1 * S₁ p.1 p.2 ^ 2 := by
      intro p _
      have hw : 0 ≤ w p.1 := by dsimp [w]; positivity
      rw [mul_pow, Real.sq_sqrt hw]
    rw [Finset.sum_congr rfl h_pt]
    dsimp [P]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
  have h_sq₂ :
      ∑ p ∈ P, (Real.sqrt (w p.1) * S₂ p.1 p.2) ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ prim q, S₂ q χ ^ 2 := by
    have h_pt : ∀ p ∈ P, (Real.sqrt (w p.1) * S₂ p.1 p.2) ^ 2 = w p.1 * S₂ p.1 p.2 ^ 2 := by
      intro p _
      have hw : 0 ≤ w p.1 := by dsimp [w]; positivity
      rw [mul_pow, Real.sq_sqrt hw]
    rw [Finset.sum_congr rfl h_pt]
    dsimp [P]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
  have h1 :
      ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ prim q, S₁ q χ ^ 2 ≤
        ((Q : ℝ) ^ 2 + Real.pi * M₁) * ∑ m ∈ Finset.Icc 1 M₁, ‖α m‖ ^ 2 :=
    large_sieve_Icc_one Q M₁ α
  have h2 :
      ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ prim q, S₂ q χ ^ 2 ≤
        ((Q : ℝ) ^ 2 + Real.pi * M₂) * ∑ n ∈ Finset.Icc 1 M₂, ‖β n‖ ^ 2 :=
    large_sieve_Icc_one Q M₂ β
  have hA₁ : 0 ≤ (Q : ℝ) ^ 2 + Real.pi * M₁ := by positivity
  have hA₂ : 0 ≤ (Q : ℝ) ^ 2 + Real.pi * M₂ := by positivity
  calc
    ∑ q ∈ Finset.Icc 1 Q,
        ((q : ℝ) / (Nat.totient q : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            ‖∑ m ∈ Finset.Icc 1 M₁, ∑ n ∈ Finset.Icc 1 M₂, α m * β n * χ (m * n)‖
        = ∑ p ∈ P, (Real.sqrt (w p.1) * S₁ p.1 p.2) * (Real.sqrt (w p.1) * S₂ p.1 p.2) :=
          h_lhs_eq
    _ ≤ Real.sqrt (∑ p ∈ P, (Real.sqrt (w p.1) * S₁ p.1 p.2) ^ 2) *
          Real.sqrt (∑ p ∈ P, (Real.sqrt (w p.1) * S₂ p.1 p.2) ^ 2) := h_cs
    _ = Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ prim q, S₁ q χ ^ 2) *
          Real.sqrt (∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ prim q, S₂ q χ ^ 2) := by
          rw [h_sq₁, h_sq₂]
    _ ≤ Real.sqrt (((Q : ℝ) ^ 2 + Real.pi * M₁) * ∑ m ∈ Finset.Icc 1 M₁, ‖α m‖ ^ 2) *
          Real.sqrt (((Q : ℝ) ^ 2 + Real.pi * M₂) * ∑ n ∈ Finset.Icc 1 M₂, ‖β n‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt ((Q : ℝ) ^ 2 + Real.pi * M₁) * Real.sqrt (∑ m ∈ Finset.Icc 1 M₁, ‖α m‖ ^ 2)) *
          (Real.sqrt ((Q : ℝ) ^ 2 + Real.pi * M₂) * Real.sqrt (∑ n ∈ Finset.Icc 1 M₂, ‖β n‖ ^ 2)) := by
          rw [Real.sqrt_mul hA₁, Real.sqrt_mul hA₂]
    _ = (Real.sqrt ((Q : ℝ) ^ 2 + Real.pi * M₁) * Real.sqrt ((Q : ℝ) ^ 2 + Real.pi * M₂)) *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M₁, ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 M₂, ‖β n‖ ^ 2) := by ring
    _ = Real.sqrt (((Q : ℝ) ^ 2 + Real.pi * M₁) * ((Q : ℝ) ^ 2 + Real.pi * M₂)) *
          Real.sqrt (∑ m ∈ Finset.Icc 1 M₁, ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 M₂, ‖β n‖ ^ 2) := by
          rw [← Real.sqrt_mul hA₁]

/-! ## 4. Vaughan Decomposition on `psiChar` -/

/-- Exact Vaughan finite-sum decomposition applied to `psiChar N χ` for arbitrary
cutoffs `U, V : ℕ` (small `n ≤ V`, Type I `log`, Type I bilinear `d ≤ U * V`,
and Type II `k > U, m > V`). -/
theorem psiChar_vaughan_decomposition {q : ℕ} (χ : DirichletCharacter ℂ q) (N U V : ℕ) :
    psiChar N χ =
      ∑ n ∈ Finset.Icc 1 (min N V), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n +
      ∑ d ∈ Finset.Icc 1 (min N U),
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), (Real.log m : ℂ) * χ (d * m) -
      ∑ d ∈ Finset.Icc 1 (min N (U * V)),
        ((VaughanIdentity.truncLe (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U *
          VaughanIdentity.truncLe ArithmeticFunction.vonMangoldt V) d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), χ (d * m) +
      ∑ k ∈ Finset.Icc (U + 1) N,
        ((VaughanIdentity.truncGt (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U *
          ArithmeticFunction.zeta) k : ℂ) *
          ∑ m ∈ Finset.Icc (V + 1) (N / k), (ArithmeticFunction.vonMangoldt m : ℂ) * χ (k * m) := by
  simpa [psiChar] using
    VaughanIdentity.sum_vonMangoldt_complex_vaughan (fun n : ℕ => χ n) N U V

/-- Triangle-inequality bound for `‖psiChar N χ‖` over the four Vaughan sums. -/
theorem norm_psiChar_vaughan_le {q : ℕ} (χ : DirichletCharacter ℂ q) (N U V : ℕ) :
    ‖psiChar N χ‖ ≤
      ‖∑ n ∈ Finset.Icc 1 (min N V), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ +
      ‖∑ d ∈ Finset.Icc 1 (min N U),
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), (Real.log m : ℂ) * χ (d * m)‖ +
      ‖∑ d ∈ Finset.Icc 1 (min N (U * V)),
        ((VaughanIdentity.truncLe (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U *
          VaughanIdentity.truncLe ArithmeticFunction.vonMangoldt V) d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), χ (d * m)‖ +
      ‖∑ k ∈ Finset.Icc (U + 1) N,
        ((VaughanIdentity.truncGt (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U *
          ArithmeticFunction.zeta) k : ℂ) *
          ∑ m ∈ Finset.Icc (V + 1) (N / k), (ArithmeticFunction.vonMangoldt m : ℂ) * χ (k * m)‖ := by
  rw [psiChar_vaughan_decomposition χ N U V]
  have h1 := norm_add_le
    ((∑ n ∈ Finset.Icc 1 (min N V), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) +
      (∑ d ∈ Finset.Icc 1 (min N U),
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), (Real.log m : ℂ) * χ (d * m)) -
      (∑ d ∈ Finset.Icc 1 (min N (U * V)),
        ((VaughanIdentity.truncLe (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U *
          VaughanIdentity.truncLe ArithmeticFunction.vonMangoldt V) d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), χ (d * m)))
    (∑ k ∈ Finset.Icc (U + 1) N,
      ((VaughanIdentity.truncGt (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U *
        ArithmeticFunction.zeta) k : ℂ) *
        ∑ m ∈ Finset.Icc (V + 1) (N / k), (ArithmeticFunction.vonMangoldt m : ℂ) * χ (k * m))
  have h2 := norm_sub_le
    ((∑ n ∈ Finset.Icc 1 (min N V), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) +
      (∑ d ∈ Finset.Icc 1 (min N U),
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ m ∈ Finset.Icc 1 (N / d), (Real.log m : ℂ) * χ (d * m)))
    (∑ d ∈ Finset.Icc 1 (min N (U * V)),
      ((VaughanIdentity.truncLe (ArithmeticFunction.moebius : ArithmeticFunction ℝ) U *
        VaughanIdentity.truncLe ArithmeticFunction.vonMangoldt V) d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d), χ (d * m))
  have h3 := norm_add_le
    (∑ n ∈ Finset.Icc 1 (min N V), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
    (∑ d ∈ Finset.Icc 1 (min N U),
      (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d), (Real.log m : ℂ) * χ (d * m))
  linarith

/-! ## 5. Siegel–Walfisz Input & Averaged AP Error Split -/

/-- Maximal arithmetic-progression Chebyshev error at modulus `q` over reduced
residue classes `a` coprime to `q` (taking the value `0` at `q = 0`). -/
noncomputable def apMaxError (N q : ℕ) : ℝ :=
  if hq : q = 0 then 0
  else
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup'
      (⟨1 % q, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt 1 (Nat.pos_of_ne_zero hq)),
          by
            by_cases hq1 : q = 1
            · subst hq1; simp
            · have hlt : 1 < q := by omega
              rw [Nat.mod_eq_of_lt hlt]
              exact Nat.coprime_one_left q⟩⟩)
      (fun a => ‖(psiAP N q a : ℂ) -
        psiChar N (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖)

/-- `apMaxError N q` is always nonnegative. -/
theorem apMaxError_nonneg (N q : ℕ) : 0 ≤ apMaxError N q := by
  unfold apMaxError
  split_ifs with hq
  · exact le_rfl
  · refine Finset.le_sup'_of_le _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt 1 (Nat.pos_of_ne_zero hq)), ?_⟩) (norm_nonneg _)
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have hlt : 1 < q := by omega
      rw [Nat.mod_eq_of_lt hlt]
      exact Nat.coprime_one_left q

/-- Any coprime residue `a` modulo `q ≥ 1` has its AP error bounded by `apMaxError N q`. -/
theorem norm_psiAP_sub_principal_le_apMaxError (N q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    ‖(psiAP N q a : ℂ) -
        psiChar N (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖ ≤
      apMaxError N q := by
  have hq : q ≠ 0 := NeZero.ne q
  have h_mod_ap : psiAP N q a = psiAP N q (a % q) := by
    dsimp [psiAP]
    refine Finset.sum_congr (Finset.filter_congr fun n _ => ?_) (fun _ _ => rfl)
    simp only [Nat.ModEq, Nat.mod_mod]
  have h_mod_cop : Nat.Coprime (a % q) q := by
    have hcast : ((a % q : ℕ) : ZMod q) = (a : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_mod]
    rw [← ZMod.isUnit_iff_coprime, hcast, ZMod.isUnit_iff_coprime]
    exact ha
  rw [h_mod_ap]
  unfold apMaxError
  rw [dif_neg hq]
  exact Finset.le_sup' (fun r => ‖(psiAP N q r : ℂ) -
    psiChar N (1 : DirichletCharacter ℂ q) / (Nat.totient q : ℂ)‖)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a (NeZero.pos q)), h_mod_cop⟩)

/-- For `q ≥ 1`, `apMaxError N q` is bounded by the normalized sum of non-principal
character sums `‖psiChar N χ‖`. -/
theorem apMaxError_le (N q : ℕ) [NeZero q] :
    apMaxError N q ≤
      (1 / (Nat.totient q : ℝ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ‖psiChar N χ‖ := by
  unfold apMaxError
  rw [dif_neg (NeZero.ne q)]
  refine Finset.sup'_le _ _ fun a ha => ?_
  exact norm_psiAP_sub_principal_le N q a (Finset.mem_filter.mp ha).2

/-- Abstract Siegel–Walfisz input for small moduli `1 ≤ q ≤ Q₀`: isolates the
zero-free-region / exceptional-zero bound on `∑_{1 ≤ q ≤ Q₀} apMaxError N q`. -/
structure SiegelWalfiszInput (N Q₀ : ℕ) where
  /-- Upper bound on the summed maximal AP error over small moduli `1 ≤ q ≤ Q₀`. -/
  E_small : ℝ
  h_nonneg : 0 ≤ E_small
  h_small_sum_le : ∑ q ∈ Finset.Icc 1 Q₀, apMaxError N q ≤ E_small

/-- **Bombieri–Vinogradov Averaged AP Error Split**: for `Q₀ ≤ Q` and any small-modulus
Siegel–Walfisz input `sw : SiegelWalfiszInput N Q₀`, the averaged maximal AP error over
`1 ≤ q ≤ Q` splits into `sw.E_small` for small moduli `1 ≤ q ≤ Q₀` plus the averaged
non-principal character sums over large moduli `Q₀ < q ≤ Q`. -/
theorem averaged_ap_error_split {N Q₀ Q : ℕ} (hQ₀ : Q₀ ≤ Q)
    (sw : SiegelWalfiszInput N Q₀) :
    ∑ q ∈ Finset.Icc 1 Q, apMaxError N q ≤
      sw.E_small +
        ∑ q ∈ Finset.Icc (Q₀ + 1) Q,
          (1 / (Nat.totient q : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
              ‖psiChar N χ‖ := by
  have hdisj : Disjoint (Finset.Icc 1 Q₀) (Finset.Icc (Q₀ + 1) Q) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_Icc] at hq1 hq2
    omega
  have hunion : Finset.Icc 1 Q = Finset.Icc 1 Q₀ ∪ Finset.Icc (Q₀ + 1) Q := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]
  refine add_le_add sw.h_small_sum_le ?_
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mem_Icc] at hq
  haveI : NeZero q := ⟨by omega⟩
  exact apMaxError_le N q

#print axioms psiAP_sub_principal_eq_char_avg
#print axioms norm_psiAP_sub_principal_le
#print axioms bilinear_large_sieve
#print axioms psiChar_vaughan_decomposition
#print axioms norm_psiChar_vaughan_le
#print axioms apMaxError_nonneg
#print axioms norm_psiAP_sub_principal_le_apMaxError
#print axioms apMaxError_le
#print axioms averaged_ap_error_split

end TwinPrimes.AnalyticFoundations.BombieriVinogradov
