import TwinPrimes.WFlatWeights.ExtensionU4U5

/-!
# Vague W32 : Rigidité fonctionnelle infinie de `Wflat2` (`u ∈ (4, 6)` + transition de phase en `u = 6`), Identité cubique d'Eisenstein `Ftwist3Cubic` en entiers purs `ℤ[ω]`, et `Ftwist2_quadriprime`

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W32-R1` (Rigidité fonctionnelle infini-dimensionnelle de `Wflat2` sur `u ∈ (4, 6)` & transition de phase exacte en `u = 6`)** :
   - Pour tout `u ∈ (4, 6)` et tout profil continu/arbitraire `(c₀, g₁, g₂)` normalisé sur `C₂`
     (`c₀ + g₁ t = 1` sur `[1/u, 1/2]`) et positif sur `C₃,bal` et `C₄,bal`, on a nécessairement
     `c₀ ≤ 3/2`, `g₁ t ≥ -1/2`, et au point `c₀ = 3/2` (`g₁ ≡ -1/2`) le témoin diagonal
     `(s/2, s/2, s/2, 1 - 3s/2) ∈ C₄,bal` force **`g₂ s ≥ 1/6`** ponctuellement sur **tout** `[2/u, 1/2)`.
   - Pour tout `u > 6` et `s ∈ [2/u, 1/3)`, le témoin diagonal sort de `C₄,bal` vers `C₄,split`
     (`1 - 3s/2 > 1/2`), prouvant que **`u = 6`** est la transition de phase exacte.

2. **`W32-R2` (Identité tordue cubique d'Eisenstein `Ftwist3Cubic` en entiers purs `ℤ[ω]`, `0` racine carrée, `0` fraction, `0` `λ`)** :
   - En coordonnées d'Eisenstein `χ(n) = a(n) + b(n) ω` (`ω² + ω + 1 = 0`, `(a, b) ∈ {(0,0), (1,0), (0,1), (-1,-1)}`) :
     `Ftwist3Cubic a b n = (a n - 2 * b n) * ∑_{d ∣ n, d² < n} μ(d) + ∑_{d ∣ n, 1 < d ∧ d² < n} μ(d) * (2 * a (n/d) - b (n/d))`.
   - Identités ponctuelles exactes sur `P`, `C₂` (`6/9` états à `1 - F = 0`, indépendant de `χ(q₁)`),
     et `C₃,bal` (`100 %` des états à `0` **et** `1` exception autour de `ω` donnent `1 - F = 0`, zéro erreur `O(δ)` !).
   - Inégalité combinatoire universelle `Npos u x ≤ SFtwist3Cubic a b u x + SFtwist3CubicBad a b u x + 3 * Tw u x`
     et théorèmes complets `H₁ = 2` (`u = 3,99`, budgets `1,05917` 1-pas et `1,186` Pascadi multi-étapes `Δ = 127/1000`).

3. **`W32-R3` (Pénalité exacte `+6` de `Ftwist2` sur `C₄,bal` à `0` exception)** :
   - Pour tout quadri-premier sans carré `q₁ < q₂ < q₃ < q₄ < q₁ q₂ q₃` avec `χ(qᵢ) = -1`,
     `Ftwist2 χ (q₁ * q₂ * q₃ * q₄) = -5` et `1 - Ftwist2 χ (q₁ * q₂ * q₃ * q₄) = 6`.

@domain WFlatWeights
@role wflat2-functional-rigidity-and-cubic-twist
@status conditional
@requires ExtensionU4U5
@provides Wflat2_functional_rigidity_c0_g1, Wflat2_functional_rigidity_g2_ge_one_sixth, Wflat2_phase_transition_at_six, IsEisensteinCubicVal, emulRe, emulIm, Ftwist3Cubic, SFtwist3Cubic
@combines-with SexticEisenstein, ExtensionU4U5
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## 1. `W32-R1` : Rigidité fonctionnelle infinie de `Wflat2` sur `u ∈ (4, 6)` & transition en `u = 6` -/

/-- **Rigidité de `c₀` et `g₁` sur `C₂` + `C₃,bal`** :
si `c₀ + g₁ t = 1` sur `[1/u, 1/2]` et `c₀ + 3 * g₁ (1/3) ≥ 0` (point diagonal de `C₃,bal`,
valide dès que `u > 3`), alors `c₀ ≤ 3/2` et `g₁ t ≥ -1/2` pour tout `t ∈ [1/u, 1/2]`. -/
theorem Wflat2_functional_rigidity_c0_g1
    {u c₀ : ℝ} {g₁ : ℝ → ℝ} (hu : 3 < u)
    (hC2 : ∀ t : ℝ, 1 / u ≤ t → t ≤ 1 / 2 → c₀ + g₁ t = 1)
    (hC3_diag : 0 ≤ c₀ + g₁ (1 / 3) + g₁ (1 / 3) + g₁ (1 / 3)) :
    c₀ ≤ 3 / 2 ∧ ∀ t : ℝ, 1 / u ≤ t → t ≤ 1 / 2 → -1 / 2 ≤ g₁ t := by
  have h13_lo : 1 / u ≤ 1 / 3 := by
    have hu0 : (0 : ℝ) < u := by linarith
    rw [div_le_div_iff₀ hu0 (by norm_num)]
    linarith
  have h13_hi : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  have h13 := hC2 (1 / 3) h13_lo h13_hi
  have hc0 : c₀ ≤ 3 / 2 := by linarith
  refine ⟨hc0, fun t ht1 ht2 => ?_⟩
  have ht := hC2 t ht1 ht2
  linarith

/-- **Théorème `W32-R1a` (Rigidité fonctionnelle infini-dimensionnelle de `g₂` sur `u ∈ (4, 6)`)** :
pour tout `u ∈ (4, 6)` et toute fonction `g₂ : ℝ → ℝ` telle que le poids d'ordre 2
`W(t₁, t₂, t₃, t₄) = 3/2 - 2 + g₂(t₁+t₂) + g₂(t₁+t₃) + g₂(t₂+t₃)` soit `≥ 0` sur la clôture de `C₄,bal(u)`
(`1/u ≤ t₁ ≤ t₂ ≤ t₃ ≤ t₄ ≤ 1/2`, `t₁ + t₂ + t₃ + t₄ = 1`, `t₂ + t₃ ≤ 1/2`),
on a **`1 / 6 ≤ g₂ s`** ponctuellement pour **tout** `s ∈ [2/u, 1/2)`. -/
theorem Wflat2_functional_rigidity_g2_ge_one_sixth
    {u : ℝ} {g₂ : ℝ → ℝ} (hu4 : 4 < u) (hu6 : u < 6)
    (hC4 : ∀ t₁ t₂ t₃ t₄ : ℝ,
      1 / u ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t₃ → t₃ ≤ t₄ → t₄ ≤ 1 / 2 →
      t₁ + t₂ + t₃ + t₄ = 1 → t₂ + t₃ ≤ 1 / 2 →
      0 ≤ (3 / 2 : ℝ) - 2 + g₂ (t₁ + t₂) + g₂ (t₁ + t₃) + g₂ (t₂ + t₃)) :
    ∀ s : ℝ, 2 / u ≤ s → s ≤ 1 / 2 → (1 / 6 : ℝ) ≤ g₂ s := by
  intro s hs_lo hs_hi
  have hu0 : (0 : ℝ) < u := by linarith
  have ht1_lo : 1 / u ≤ s / 2 := by
    have h2 : (1 / u : ℝ) = (2 / u) / 2 := by ring
    linarith
  have ht3_le_t4 : s / 2 ≤ 1 - 3 * (s / 2) := by linarith
  have ht4_le_half : 1 - 3 * (s / 2) ≤ 1 / 2 := by
    have h2u : (1 / 3 : ℝ) < 2 / u := by
      rw [div_lt_div_iff₀ (by norm_num) hu0]
      linarith
    linarith
  have hsum : s / 2 + s / 2 + s / 2 + (1 - 3 * (s / 2)) = 1 := by ring
  have hpair : s / 2 + s / 2 ≤ 1 / 2 := by linarith
  have hpos := hC4 (s / 2) (s / 2) (s / 2) (1 - 3 * (s / 2))
    ht1_lo le_rfl le_rfl ht3_le_t4 ht4_le_half hsum hpair
  have hss : s / 2 + s / 2 = s := by ring
  rw [hss] at hpos
  linarith

/-- **Théorème `W32-R1b` (Transition de phase exacte en `u = 6`)** :
dès que `u > 6`, l'intervalle `[2/u, 1/3)` est non vide et pour tout `s ∈ [2/u, 1/3)`,
le témoin diagonal `(s/2, s/2, s/2, 1 - 3s/2)` sort de `C₄,bal` (`t₄ > 1/2`),
de sorte que `C₄,split` n'impose plus que `g₂ s ≥ 0` (et non `1/6`). -/
theorem Wflat2_phase_transition_at_six
    {u : ℝ} (hu6 : 6 < u) :
    2 / u < 1 / 3 ∧ ∀ s : ℝ, 2 / u ≤ s → s < 1 / 3 → (1 / 2 : ℝ) < 1 - 3 * (s / 2) := by
  have hu0 : (0 : ℝ) < u := by linarith
  constructor
  · rw [div_lt_div_iff₀ hu0 (by norm_num)]
    linarith
  · intro s _ hs_lt
    linarith

/-! ## 2. `W32-R2` : Identité cubique d'Eisenstein `Ftwist3Cubic` en entiers purs `ℤ[ω]` -/

/-- Prédicat : `(a, b)` représente une racine cubique de l'unité dans `ℤ[ω]` (`1, ω, ω²`) ou `0`. -/
def IsEisensteinCubicVal (a b : ℝ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = -1)

/-- Multiplication d'Eisenstein `(a₁ + b₁ ω)(a₂ + b₂ ω)` avec `ω² + ω + 1 = 0`. -/
def emulRe (a₁ b₁ a₂ b₂ : ℝ) : ℝ := a₁ * a₂ - b₁ * b₂
def emulIm (a₁ b₁ a₂ b₂ : ℝ) : ℝ := a₁ * b₂ + b₁ * a₂ - b₁ * b₂

/-- **Identité tordue cubique d'Eisenstein `Ftwist3Cubic`** (100 % entiers purs, zéro `√3`, zéro `λ`) :
`Ftwist3Cubic a b n = (a n - 2 * b n) * ∑_{d ∣ n, d² < n} μ(d)`
`                     + ∑_{d ∣ n, 1 < d ∧ d² < n} μ(d) * (2 * a (n/d) - b (n/d))`. -/
def Ftwist3Cubic (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (a n - 2 * b n) * (∑ d ∈ n.divisors.filter (fun d => d * d < n),
      (ArithmeticFunction.moebius d : ℝ)) +
  ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d * d < n),
      (ArithmeticFunction.moebius d : ℝ) * (2 * a (n / d) - b (n / d))

/-- Somme globale `SFtwist3Cubic a b u x = ∑_{p ∈ sifted u x} Ftwist3Cubic a b (p + 2)`. -/
def SFtwist3Cubic (a b : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, Ftwist3Cubic a b (p + 2)

/-- Somme d'erreur sur les composites de `sifted u x`. -/
def SFtwist3CubicBad (a b : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - Ftwist3Cubic a b (p + 2))

/-- Hypothèse `HSFtwist3Cubic` : `limsup SFtwist3Cubic / Π₂(K, x) ≤ δ`. -/
def HSFtwist3Cubic (a b : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist3Cubic a b u x ≤ (δ + ε) * Pi2 K x

/-- Hypothèse `HSFtwist3CubicBad` : `limsup SFtwist3CubicBad / Π₂(K, x) ≤ δ`. -/
def HSFtwist3CubicBad (a b : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist3CubicBad a b u x ≤ (δ + ε) * Pi2 K x

/-- Sur un premier `q`, `Ftwist3Cubic a b q = a q - 2 * b q`. -/
theorem Ftwist3Cubic_prime {a b : ℕ → ℝ} {q : ℕ} (hq : q.Prime) :
    Ftwist3Cubic a b q = a q - 2 * b q := by
  unfold Ftwist3Cubic
  have hfilt1 : q.divisors.filter (fun d => d * d < q) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · rfl
      · have := hq.two_le; nlinarith
    · rintro rfl
      exact ⟨⟨one_dvd q, hq.ne_zero⟩, by have := hq.two_le; nlinarith⟩
  have hfilt2 : q.divisors.filter (fun d => 1 < d ∧ d * d < q) = ∅ := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hdvd, _⟩, h1, hsq⟩
    rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · have := hq.two_le; nlinarith
  rw [hfilt1, hfilt2, Finset.sum_singleton, Finset.sum_empty, ArithmeticFunction.moebius_apply_one]
  ring

/-- Sur un premier `q` à valeur cubique d'Eisenstein, `1 - Ftwist3Cubic a b q ≤ 3`. -/
theorem one_sub_Ftwist3Cubic_prime_le_three {a b : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hval : IsEisensteinCubicVal (a q) (b q)) :
    1 - Ftwist3Cubic a b q ≤ 3 := by
  rw [Ftwist3Cubic_prime hq]
  rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), `Ftwist3Cubic a b (q₁ * q₂) = -(2 * a q₂ - b q₂)`
(indépendant de `χ(q₁)` !). -/
theorem Ftwist3Cubic_semiprime {a b : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    Ftwist3Cubic a b (q₁ * q₂) = -(2 * a q₂ - b q₂) := by
  unfold Ftwist3Cubic
  have h1ne : (1 : ℕ) ≠ q₁ := hq1.ne_one.symm
  have hfilt1 : (q₁ * q₂).divisors.filter (fun d => d * d < q₁ * q₂) = {1, q₁} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hsq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨u, v, hu, hv, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd u hu with hu1 | hu2 <;> subst u <;>
      rcases hq2.eq_one_or_self_of_dvd v hv with hv1 | hv2 <;> subst v
      · left; norm_num
      · simp only [one_mul] at hsq; exfalso; nlinarith [hq1.two_le, hq2.two_le]
      · right; norm_num
      · exfalso; nlinarith [hq1.two_le, hq2.two_le]
    · rintro (hd | hd) <;> subst d
      · exact ⟨⟨one_dvd _, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, by nlinarith [hq1.two_le, hq2.two_le]⟩
      · exact ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, by nlinarith [hq1.pos]⟩
  have hfilt2 : (q₁ * q₂).divisors.filter (fun d => 1 < d ∧ d * d < q₁ * q₂) = {q₁} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, h1, hsq⟩
      have hmem : d ∈ ({1, q₁} : Finset ℕ) := by
        rw [← hfilt1]; exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hne⟩, hsq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · omega
      · rfl
    · intro hd; subst d
      exact ⟨⟨dvd_mul_right q₁ q₂, mul_ne_zero hq1.ne_zero hq2.ne_zero⟩, hq1.one_lt, by nlinarith [hq1.pos]⟩
  have hdiv : q₁ * q₂ / q₁ = q₂ := Nat.mul_div_cancel_left q₂ hq1.pos
  rw [hfilt1, hfilt2, Finset.sum_pair h1ne, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq1, hdiv]
  ring

/-- Sur `C₂`, `1 - Ftwist3Cubic = 0` sur **`6/9` (`66,7 %`)** des états (dès que `χ(q₂) ∈ {ω, ω²}`). -/
theorem one_sub_Ftwist3Cubic_semiprime_eq_zero {a b : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂)
    (hgood : (a q₂ = 0 ∧ b q₂ = 1) ∨ (a q₂ = -1 ∧ b q₂ = -1)) :
    1 - Ftwist3Cubic a b (q₁ * q₂) = 0 := by
  rw [Ftwist3Cubic_semiprime hq1 hq2 hlt]
  rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num

/-- Sur un tri-premier équilibré `q₁ < q₂ < q₃ < q₁ q₂`, formule exacte de `Ftwist3Cubic`. -/
theorem Ftwist3Cubic_triprime_bal {a b : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂) :
    Ftwist3Cubic a b (q₁ * q₂ * q₃) =
      -2 * (a (q₁ * q₂ * q₃) - 2 * b (q₁ * q₂ * q₃))
      - (2 * a (q₂ * q₃) - b (q₂ * q₃))
      - (2 * a (q₁ * q₃) - b (q₁ * q₃))
      - (2 * a (q₁ * q₂) - b (q₁ * q₂)) := by
  unfold Ftwist3Cubic
  have hne0 : q₁ * q₂ * q₃ ≠ 0 := mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  have hfilt2 : (q₁ * q₂ * q₃).divisors.filter (fun d => 1 < d ∧ d * d < q₁ * q₂ * q₃) = {q₁, q₂, q₃} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, h1, hsq⟩
      rcases Nat.dvd_mul.mp hdvd with ⟨uv, w, huv, hw, rfl⟩
      rcases Nat.dvd_mul.mp huv with ⟨u, v, hu, hv, rfl⟩
      rcases hq1.eq_one_or_self_of_dvd u hu with hu1 | hu2 <;> subst u <;>
      rcases hq2.eq_one_or_self_of_dvd v hv with hv1 | hv2 <;> subst v <;>
      rcases hq3.eq_one_or_self_of_dvd w hw with hw1 | hw2 <;> subst w
      · omega
      · right; right; norm_num
      · right; left; norm_num
      · exfalso; simp only [one_mul] at hsq
        have : q₁ < q₂ * q₃ := by nlinarith [hq2.two_le, hq3.two_le]
        nlinarith [mul_pos hq2.pos hq3.pos]
      · left; norm_num
      · exfalso; simp only [mul_one] at hsq
        have : q₂ < q₁ * q₃ := by nlinarith [hq1.two_le, hq3.two_le]
        nlinarith [mul_pos hq1.pos hq3.pos]
      · exfalso; simp only [mul_one] at hsq
        nlinarith [mul_pos hq1.pos hq2.pos]
      · exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩, hq1.one_lt,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq2.one_lt,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_left _ _, hne0⟩, hq3.one_lt, by nlinarith [hq3.pos]⟩
  have hfilt1 : (q₁ * q₂ * q₃).divisors.filter (fun d => d * d < q₁ * q₂ * q₃) = {1, q₁, q₂, q₃} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, hsq⟩
      by_cases h1 : d = 1
      · left; exact h1
      · right
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne0)
        have hgt1 : 1 < d := by omega
        have hmem : d ∈ ({q₁, q₂, q₃} : Finset ℕ) := by
          rw [← hfilt2]; exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hne⟩, hgt1, hsq⟩
        simpa using hmem
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨one_dvd _, hne0⟩, by nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_left _ _, hne0⟩, by nlinarith [hq3.pos]⟩
  have hdiv1 : q₁ * q₂ * q₃ / q₁ = q₂ * q₃ := by
    have : q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq1.pos]
  have hdiv2 : q₁ * q₂ * q₃ / q₂ = q₁ * q₃ := by
    have : q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq2.pos]
  have hdiv3 : q₁ * q₂ * q₃ / q₃ = q₁ * q₂ := Nat.mul_div_cancel _ hq3.pos
  rw [hfilt1, hfilt2]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair (ne_of_lt h23)]
  · rw [Finset.sum_insert, Finset.sum_pair (ne_of_lt h23)]
    · rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq1,
          ArithmeticFunction.moebius_apply_prime hq2, ArithmeticFunction.moebius_apply_prime hq3,
          hdiv1, hdiv2, hdiv3]
      push_cast
      ring
    · simp [ne_of_lt h12, ne_of_lt (lt_trans h12 h23)]
  · simp [ne_of_lt h12, ne_of_lt (lt_trans h12 h23)]
  · simp [hq1.ne_one.symm, hq2.ne_one.symm, hq3.ne_one.symm]

/-- **Annulation exacte à `0` ET `1` exception sur `C₃,bal`** (zéro erreur linéaire `O(δ)` !) :
si `(a, b)` est multiplicatif dans `ℤ[ω]` et qu'au moins 2 des 3 facteurs valent `ω = (0, 1)`,
alors **`1 - Ftwist3Cubic a b (q₁ * q₂ * q₃) = 0`** ! -/
theorem one_sub_Ftwist3Cubic_triprime_bal_zero_0_1_exc
    {a b : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂)
    (h12_re : a (q₁ * q₂) = emulRe (a q₁) (b q₁) (a q₂) (b q₂))
    (h12_im : b (q₁ * q₂) = emulIm (a q₁) (b q₁) (a q₂) (b q₂))
    (h13_re : a (q₁ * q₃) = emulRe (a q₁) (b q₁) (a q₃) (b q₃))
    (h13_im : b (q₁ * q₃) = emulIm (a q₁) (b q₁) (a q₃) (b q₃))
    (h23_re : a (q₂ * q₃) = emulRe (a q₂) (b q₂) (a q₃) (b q₃))
    (h23_im : b (q₂ * q₃) = emulIm (a q₂) (b q₂) (a q₃) (b q₃))
    (h123_re : a (q₁ * q₂ * q₃) = emulRe (a (q₁ * q₂)) (b (q₁ * q₂)) (a q₃) (b q₃))
    (h123_im : b (q₁ * q₂ * q₃) = emulIm (a (q₁ * q₂)) (b (q₁ * q₂)) (a q₃) (b q₃))
    (hcases :
      ((a q₁ = 0 ∧ b q₁ = 1) ∧ (a q₂ = 0 ∧ b q₂ = 1) ∧ IsEisensteinCubicVal (a q₃) (b q₃) ∧ ¬(a q₃ = 0 ∧ b q₃ = 0)) ∨
      ((a q₁ = 0 ∧ b q₁ = 1) ∧ (a q₃ = 0 ∧ b q₃ = 1) ∧ IsEisensteinCubicVal (a q₂) (b q₂) ∧ ¬(a q₂ = 0 ∧ b q₂ = 0)) ∨
      ((a q₂ = 0 ∧ b q₂ = 1) ∧ (a q₃ = 0 ∧ b q₃ = 1) ∧ IsEisensteinCubicVal (a q₁) (b q₁) ∧ ¬(a q₁ = 0 ∧ b q₁ = 0))) :
    1 - Ftwist3Cubic a b (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist3Cubic_triprime_bal hq1 hq2 hq3 h12 h23 hbal,
      h123_re, h123_im, h12_re, h12_im, h13_re, h13_im, h23_re, h23_im]
  unfold emulRe emulIm
  rcases hcases with ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩, hv3, hnz3⟩ |
                     ⟨⟨ha1, hb1⟩, ⟨ha3, hb3⟩, hv2, hnz2⟩ |
                     ⟨⟨ha2, hb2⟩, ⟨ha3, hb3⟩, hv1, hnz1⟩
  · rcases hv3 with h0 | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
    · exact absurd h0 hnz3
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
  · rcases hv2 with h0 | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact absurd h0 hnz2
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
  · rcases hv1 with h0 | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · exact absurd h0 hnz1
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
    · rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num

/-- **Inégalité combinatoire universelle `W32-R2`** (sans `λ`, sans erreur `o(Π₂)`) :
`Npos u x ≤ SFtwist3Cubic a b u x + SFtwist3CubicBad a b u x + 3 * Tw u x`. -/
theorem Npos_le_SFtwist3Cubic_add_bad_add_three_Tw {a b : ℕ → ℝ}
    (hvals : ∀ q : ℕ, q.Prime → IsEisensteinCubicVal (a q) (b q))
    (u : ℝ) (x : ℕ) :
    Npos u x ≤ SFtwist3Cubic a b u x + SFtwist3CubicBad a b u x + 3 * Tw u x := by
  have hsplit : Npos u x - SFtwist3Cubic a b u x = ∑ p ∈ sifted u x, (1 - Ftwist3Cubic a b (p + 2)) := by
    unfold Npos SFtwist3Cubic
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : ∑ p ∈ sifted u x, (1 - Ftwist3Cubic a b (p + 2)) =
      (∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist3Cubic a b (p + 2))) +
      SFtwist3CubicBad a b u x := by
    unfold SFtwist3CubicBad
    rw [Finset.sum_filter_add_sum_filter_not]
  have hprime_le :
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist3Cubic a b (p + 2)) ≤ 3 * Tw u x := by
    calc ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist3Cubic a b (p + 2))
        ≤ ∑ _p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (3 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (p + 2).Prime := (Finset.mem_filter.mp hp).2
          exact one_sub_Ftwist3Cubic_prime_le_three hp2 (hvals (p + 2) hp2)
      _ = 3 * Tw u x := by
          unfold Tw
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

private lemma twin_primes_of_Tw_lb_w32 {K u c : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hTw : ∀ᶠ x : ℕ in atTop, c * Pi2 K x ≤ Tw u x) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  intro N
  by_contra hcon
  push Not at hcon
  have hcnt : ∀ x : ℕ, twinCount x ≤ N + 1 := by
    intro x
    calc twinCount x ≤ (Finset.range (N + 1)).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          by_contra hc'
          exact hcon p (by omega) hp.2.1 hp.2.2
      _ = N + 1 := Finset.card_range _
  have hlim := (Pi2_tendsto hK).const_mul_atTop hc
  have hbig := hlim.eventually_ge_atTop ((N : ℝ) + 2)
  obtain ⟨x, hx1, hx2⟩ := (hTw.and hbig).exists
  have h3 := Tw_le_twinCount u x
  have h4 := hcnt x
  have h5 : (twinCount x : ℝ) ≤ N + 1 := by exact_mod_cast h4
  linarith

/-- **Théorème complet `W32-R2` (`Ftwist3Cubic` + Pascadi multi-étapes en `u = 3,99`, budget `1,186`, zéro `λ`, zéro `HC3`)**. -/
theorem twin_primes_of_Ftwist3Cubic_PascadiMulti_bound
    (a b : ℕ → ℝ) (hvals : ∀ q : ℕ, q.Prime → IsEisensteinCubicVal (a q) (b q))
    (K : ℝ) (hK : 0 < K) (δ_F δ_bad : ℝ)
    (hsum : δ_F + δ_bad ≤ 1186 / 1000)
    (hN : HPascMulti K (399 / 100) (Lbound (399 / 100)) (127 / 1000))
    (hF : HSFtwist3Cubic a b K (399 / 100) δ_F)
    (hBad : HSFtwist3CubicBad a b K (399 / 100) δ_bad) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL : (105916 / 100000 : ℝ) ≤ Lbound (399 / 100) := by
    unfold Lbound
    have h1 := log3_lb
    have h2 := log2_ub
    have h3 : (109192 / 100000 : ℝ) ≤ Real.log (149 / 50) := by
      have hr := log_ratio_lb (99 / 199) (by norm_num) (by norm_num) 8
      have e : ((1 + 99 / 199 : ℝ) / (1 - 99 / 199)) = 149 / 50 := by norm_num
      rw [e] at hr
      norm_num [Finset.sum_range_succ] at hr ⊢
      linarith
    have e2 : (2 * (399 / 100 : ℝ) - 5) = 149 / 50 := by norm_num
    rw [e2]
    linarith
  set m : ℝ := Lbound (399 / 100) + 127 / 1000 - (δ_F + δ_bad) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w32 hK (show 0 < m / 6 by positivity) (u := 399 / 100) ?_
  filter_upwards [hN η hη, hF η hη, hBad η hη] with x hNx hFx hBadx
  have hcomb := Npos_le_SFtwist3Cubic_add_bad_add_three_Tw hvals (399 / 100) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (5 * m / 8) * Pi2 K x =
      ((Lbound (399 / 100) + 127 / 1000 - η) - (δ_F + η) - (δ_bad + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

/-! ## 3. `W32-R3` : Pénalité exacte `+6` de `Ftwist2` sur `C₄,bal` à `0` exception -/

private lemma prod_primes_ne_w32 {a b c d : ℕ} (ha : a.Prime) (_hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hac : a ≠ c) (had : a ≠ d) : a * b ≠ c * d := by
  intro h
  have hdvd : a ∣ c * d := ⟨b, h.symm⟩
  rcases ha.dvd_mul.mp hdvd with h1 | h2
  · exact hac ((Nat.prime_dvd_prime_iff_eq ha hc).mp h1)
  · exact had ((Nat.prime_dvd_prime_iff_eq ha hd).mp h2)

/-- **Théorème `W32-R3`** : sur tout quadri-premier sans carré `q₁ < q₂ < q₃ < q₄ < q₁ q₂ q₃`
avec `χ(qᵢ) = -1` (0 exception), `Ftwist2 χ (q₁ * q₂ * q₃ * q₄) = -5` et **`1 - Ftwist2 = 6`**. -/
theorem Ftwist2_quadriprime_zero_exc {χ : ℕ → ℝ} {q₁ q₂ q₃ q₄ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime) (hq4 : q₄.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (hbal4 : q₄ < q₁ * q₂ * q₃)
    (hχmul : χ (q₁ * q₂ * q₃ * q₄) = χ q₁ * χ q₂ * χ q₃ * χ q₄)
    (hχpair : ∀ d ∈ pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄), χ d = 1)
    (h1 : χ q₁ = -1) (h2 : χ q₂ = -1) (h3 : χ q₃ = -1) (h4 : χ q₄ = -1) :
    Ftwist2 χ (q₁ * q₂ * q₃ * q₄) = -5 ∧ 1 - Ftwist2 χ (q₁ * q₂ * q₃ * q₄) = 6 := by
  have hne0 : q₁ * q₂ * q₃ * q₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero) hq4.ne_zero
  have h13 : q₁ < q₃ := lt_trans h12 h23
  have h14 : q₁ < q₄ := lt_trans h13 h34
  have h24 : q₂ < q₄ := lt_trans h23 h34
  have hprimes : primeDivsLtSqrt (q₁ * q₂ * q₃ * q₄) = {q₁, q₂, q₃, q₄} := by
    ext d
    simp only [primeDivsLtSqrt, Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdp, _⟩
      rcases (hdp.dvd_mul.mp hdvd) with h123 | h4d
      · rcases (hdp.dvd_mul.mp h123) with h12d | h3d
        · rcases (hdp.dvd_mul.mp h12d) with h1d | h2d
          · left; exact (Nat.prime_dvd_prime_iff_eq hdp hq1).mp h1d
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hdp hq2).mp h2d
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hdp hq3).mp h3d
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hdp hq4).mp h4d
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _, hne0⟩, hq1,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le, hq4.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _, hne0⟩, hq2,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le, hq4.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq3,
          by nlinarith [hq3.pos, hq1.two_le, hq2.two_le, hq4.two_le]⟩
      · exact ⟨⟨dvd_mul_left _ _, hne0⟩, hq4, by nlinarith [hq4.pos]⟩
  -- Utiliser Wflat2_quadriprime pour obtenir directement (pairDivsLtSqrt n).card = 3 !
  have hwf := Wflat2_quadriprime hq1 hq2 hq3 hq4 h12 h23 h34 hbal4
  unfold Wflat2 at hwf
  rw [hprimes] at hwf
  have hcard_p : ({q₁, q₂, q₃, q₄} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt h34)]
    · simp [ne_of_lt h23, ne_of_lt h24]
    · simp [ne_of_lt h12, ne_of_lt h13, ne_of_lt h14]
  rw [hcard_p] at hwf
  have hcard_pair_real : ((pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄)).card : ℝ) = 3 := by linarith
  have hsum_p : ∑ q ∈ primeDivsLtSqrt (q₁ * q₂ * q₃ * q₄), (2 + χ q) = 4 := by
    rw [hprimes, Finset.sum_insert, Finset.sum_insert, Finset.sum_pair (ne_of_lt h34), h1, h2, h3, h4]
    · norm_num
    · simp [ne_of_lt h23, ne_of_lt h24]
    · simp [ne_of_lt h12, ne_of_lt h13, ne_of_lt h14]
  have hsum_pair : ∑ d ∈ pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄), (1 - 2 * χ d) = -3 := by
    have hcongr : ∑ d ∈ pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄), (1 - 2 * χ d) =
        ∑ _d ∈ pairDivsLtSqrt (q₁ * q₂ * q₃ * q₄), (-1 : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hχpair d hd]; norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_pair_real]
    norm_num
  have hval : Ftwist2 χ (q₁ * q₂ * q₃ * q₄) = -5 := by
    unfold Ftwist2
    rw [hχmul, h1, h2, h3, h4, hsum_p, hsum_pair]
    norm_num
  exact ⟨hval, by linarith⟩

end

#print axioms Wflat2_functional_rigidity_c0_g1
#print axioms Wflat2_functional_rigidity_g2_ge_one_sixth
#print axioms Wflat2_phase_transition_at_six
#print axioms Ftwist3Cubic_prime
#print axioms one_sub_Ftwist3Cubic_prime_le_three
#print axioms Ftwist3Cubic_semiprime
#print axioms one_sub_Ftwist3Cubic_semiprime_eq_zero
#print axioms Ftwist3Cubic_triprime_bal
#print axioms one_sub_Ftwist3Cubic_triprime_bal_zero_0_1_exc
#print axioms Npos_le_SFtwist3Cubic_add_bad_add_three_Tw
#print axioms twin_primes_of_Ftwist3Cubic_PascadiMulti_bound
#print axioms Ftwist2_quadriprime_zero_exc

end TwinSp
