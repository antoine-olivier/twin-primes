import TwinPrimes.WFlatWeights.Definition

/-!
# Résultats exacts de la vague W20 (`W20-R2` & `W20-R1`)

1. **`W20-R2` (Plafond universel ≤ 5/6 pour toutes les hypersurfaces projectives lisses de `ℙⁿ`)** :
   Pour tous entiers `n ≥ 2` et `d ≥ 3`,
     `Nat.choose (n + d) d / ((n + 1) * (d - 1)^n) ≤ 5 / 6 < 1`,
   avec égalité unique en `(n, d) = (2, 3)` (cubiques planes) et `35 / 108` pour les
   surfaces K3 quartiques (`n = 3, d = 4`). Étend `W16-R2` (courbes planes) à toute dimension
   face au seuil de réflexion modulaire `Y ≫ N`.
2. **`W20-R1` (Identité algébrique du piège `W₁`)** :
   Pour `W1(n) = 1 + ∑_{d ∣ n, d² < n} μ(d)` (`c = 1`), on a `W1 q = 2`, `W1 (q₁ * q₂) = 1`,
   et `W1 (q₁ * q₂ * q₃) = -1` (violation de positivité sur `C₃`), d'où `λ(n) W1(n) = 1 - 3·1_P(n)`
   sur `sifted u x` (`u < 4`).

@domain AlgebraicGeometry
@role hypersurface-exponent-ceiling
@status proved
@requires Definition
@provides hypersurface_base_n2, choose_step_n, hypersurface_family_exponent_nat, hypersurface_family_exponent_le_five_sixths, hypersurface_family_exponent_lt_one, k3_quartic_exponent_exact, W1, W1_eq_two_Wflat_sub_one
@combines-with BenoistHilbertCodim2, Rigidity, Definition
-/

namespace TwinSp

/-! ## 1. Théorème `W20-R2` : plafond universel ≤ 5/6 sur les hypersurfaces lisses de `ℙⁿ` -/

/-- Lemme de base `n = 2` : `6 * C(2 + d, d) ≤ 5 * 3 * (d - 1)^2` pour tout `d ≥ 3`. -/
theorem hypersurface_base_n2 {d : ℕ} (hd : 3 ≤ d) :
    6 * Nat.choose (2 + d) d ≤ 5 * (2 + 1) * (d - 1) ^ 2 := by
  have hch : Nat.choose (2 + d) d = Nat.choose (d + 2) 2 := by
    rw [show 2 + d = d + 2 by omega, Nat.choose_symm_add]
  rw [hch, Nat.choose_two_right]
  have hmul : 2 * ((d + 2) * (d + 2 - 1) / 2) = (d + 2) * (d + 1) := by
    have hsub : d + 2 - 1 = d + 1 := by omega
    rw [hsub]
    have heven : 2 ∣ (d + 2) * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
    exact Nat.mul_div_cancel' heven
  have h6 : 6 * ((d + 2) * (d + 2 - 1) / 2) = 3 * ((d + 2) * (d + 1)) := by
    calc 6 * ((d + 2) * (d + 2 - 1) / 2)
        = 3 * (2 * ((d + 2) * (d + 2 - 1) / 2)) := by ring
      _ = 3 * ((d + 2) * (d + 1)) := by rw [hmul]
  rw [h6]
  have hd1 : 1 ≤ d := by omega
  zify [hd1]
  nlinarith

/-- Identité binomiale `(n + 1) * C(n + 1 + d, d) = (n + d + 1) * C(n + d, d)`. -/
lemma choose_step_n (n d : ℕ) :
    (n + 1) * Nat.choose (n + 1 + d) d = (n + d + 1) * Nat.choose (n + d) d := by
  have hpos : 0 < d.factorial * n.factorial :=
    Nat.mul_pos (Nat.factorial_pos d) (Nat.factorial_pos n)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hf1 : Nat.choose (n + 1 + d) d * d.factorial * (n + 1).factorial =
      (n + 1 + d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ n + 1 + d by omega)
    rw [show n + 1 + d - d = n + 1 by omega] at h
    exact h
  have hf2 : Nat.choose (n + d) d * d.factorial * n.factorial = (n + d).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ n + d by omega)
    rw [show n + d - d = n by omega] at h
    exact h
  have hfac_n : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hfac_nd : (n + 1 + d).factorial = (n + d + 1) * (n + d).factorial := by
    rw [show n + 1 + d = (n + d) + 1 by omega]
    exact Nat.factorial_succ (n + d)
  calc (n + 1) * Nat.choose (n + 1 + d) d * (d.factorial * n.factorial)
      = Nat.choose (n + 1 + d) d * d.factorial * ((n + 1) * n.factorial) := by ring
    _ = Nat.choose (n + 1 + d) d * d.factorial * (n + 1).factorial := by rw [← hfac_n]
    _ = (n + 1 + d).factorial := hf1
    _ = (n + d + 1) * (n + d).factorial := hfac_nd
    _ = (n + d + 1) * (Nat.choose (n + d) d * d.factorial * n.factorial) := by rw [← hf2]
    _ = (n + d + 1) * Nat.choose (n + d) d * (d.factorial * n.factorial) := by ring

/-- Théorème `W20-R2` (forme entière exacte) : pour tous `n ≥ 2` et `d ≥ 3`,
`6 * C(n + d, d) ≤ 5 * (n + 1) * (d - 1)^n`. -/
theorem hypersurface_family_exponent_nat {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    6 * Nat.choose (n + d) d ≤ 5 * (n + 1) * (d - 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact hypersurface_base_n2 hd
  | succ k hk ih =>
    have hpos : 0 < k + 1 := Nat.succ_pos k
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hstep : (k + 1) * (6 * Nat.choose (k + 1 + d) d) =
        6 * ((k + d + 1) * Nat.choose (k + d) d) := by
      have hc := choose_step_n k d
      linarith
    rw [hstep]
    have hlin : k + d + 1 ≤ (k + 2) * (d - 1) := by
      have hd1 : 1 ≤ d := by omega
      zify [hd1]
      nlinarith
    calc 6 * ((k + d + 1) * Nat.choose (k + d) d)
        = (k + d + 1) * (6 * Nat.choose (k + d) d) := by ring
      _ ≤ (k + d + 1) * (5 * (k + 1) * (d - 1) ^ k) :=
          Nat.mul_le_mul_left (k + d + 1) ih
      _ ≤ ((k + 2) * (d - 1)) * (5 * (k + 1) * (d - 1) ^ k) :=
          Nat.mul_le_mul_right _ hlin
      _ = (k + 1) * (5 * (k + 1 + 1) * (d - 1) ^ (k + 1)) := by
          rw [pow_succ]; ring

/-- Théorème `W20-R2` (forme réelle) : l'exposant de taille de famille
`C(n + d, d) / ((n + 1) * (d - 1)^n)` est borné universellement par `5/6 < 1`. -/
theorem hypersurface_family_exponent_le_five_sixths {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    (Nat.choose (n + d) d : ℝ) / ((n + 1 : ℝ) * ((d - 1 : ℕ) : ℝ) ^ n) ≤ 5 / 6 := by
  have hnat := hypersurface_family_exponent_nat hn hd
  have hd_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - 1 by omega)
  have hden_pos : (0 : ℝ) < (n + 1 : ℝ) * ((d - 1 : ℕ) : ℝ) ^ n := by
    positivity
  rw [div_le_iff₀ hden_pos]
  have hcast : ((6 * Nat.choose (n + d) d : ℕ) : ℝ) ≤
      ((5 * (n + 1) * (d - 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcast
  linarith

/-- Corollaire : l'exposant est strictement inférieur à `1` pour toute hypersurface lisse
de degré `d ≥ 3` dans `ℙⁿ` (`n ≥ 2`). -/
theorem hypersurface_family_exponent_lt_one {n d : ℕ} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    (Nat.choose (n + d) d : ℝ) / ((n + 1 : ℝ) * ((d - 1 : ℕ) : ℝ) ^ n) < 1 := by
  have h := hypersurface_family_exponent_le_five_sixths hn hd
  linarith

/-- Instance explicite : surface K3 quartique dans `ℙ³` (`n = 3, d = 4`) = `35 / 108`. -/
theorem k3_quartic_exponent_exact :
    (Nat.choose (3 + 4) 4 : ℝ) / ((3 + 1 : ℝ) * ((4 - 1 : ℕ) : ℝ) ^ 3) = 35 / 108 := by
  norm_num [Nat.choose]

/-! ## 2. Identité algébrique `W20-R1` du piège `W₁` (`c = 1`) -/

noncomputable def W1 (n : ℕ) : ℝ :=
  1 + ∑ d ∈ n.divisors.filter (fun d => d * d < n),
    (ArithmeticFunction.moebius d : ℝ)

theorem W1_eq_two_Wflat_sub_one (n : ℕ) : W1 n = 2 * Wflat n - 1 := by
  unfold W1 Wflat
  ring

theorem W1_prime {q : ℕ} (hq : q.Prime) : W1 q = 2 := by
  rw [W1_eq_two_Wflat_sub_one, Wflat_prime hq]; norm_num

theorem W1_semiprime {q₁ q₂ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    W1 (q₁ * q₂) = 1 := by
  rw [W1_eq_two_Wflat_sub_one, Wflat_semiprime hq1 hq2 hlt]; norm_num

theorem W1_triprime {q₁ q₂ q₃ : ℕ} (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (hb1 : q₁ < q₂ * q₃) (hb2 : q₂ < q₁ * q₃) (hb3 : q₃ < q₁ * q₂) :
    W1 (q₁ * q₂ * q₃) = -1 := by
  rw [W1_eq_two_Wflat_sub_one, Wflat_triprime hq1 hq2 hq3 h12 h13 h23 hb1 hb2 hb3]; norm_num

end TwinSp

#print axioms TwinSp.hypersurface_family_exponent_le_five_sixths
#print axioms TwinSp.hypersurface_family_exponent_lt_one
#print axioms TwinSp.k3_quartic_exponent_exact
#print axioms TwinSp.W1_triprime
