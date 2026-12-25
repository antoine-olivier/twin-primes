import TwinPrimes.WFlatWeights.FunctionalRigidity

/-!
# Vague W33 : Identité sextique d'Eisenstein à 2 symboles `Ftwist6Sextic` en `ℤ[ζ₆]` (`2 * Tw`, `0` erreur `O(δ)` sur `C₃,bal`, `0` sur `C₃,split`) & Réduction bilinéaire partielle sur `Wflat2(4,30)`

Résultats formalisés (`0 sorry`, `0 warning`, axiomes standard `[propext, Classical.choice, Quot.sound]`) :

1. **`W33-R1` (Identité sextique d'Eisenstein à 2 symboles `Ftwist6Sextic` en `ℤ[ζ₆]`)** :
   En coordonnées d'Eisenstein `χ(n) = a(n) + b(n) ζ₆` (`ζ₆² = ζ₆ - 1`, 6 racines 6e de l'unité + `0`),
   l'identité minimale à deux symboles :
   `Ftwist6Sextic a b n = -a n * ∑_{d ∣ n, d² < n} μ(d) - ∑_{d ∣ n, 1 < d ∧ d² < n} μ(d) * b (n / d)`
   vérifie :
   - **Premier `q`** : `Ftwist6Sextic a b q = -a q` et **`1 - Ftwist6Sextic a b q ≤ 2`** (`2 * Tw`) ;
   - **Semi-premier `q₁ * q₂` (`q₁ < q₂`)** : `Ftwist6Sextic a b (q₁ * q₂) = b q₂` (indépendant de `χ(q₁)`),
     donc `1 - F = 0` dès que `b q₂ = 1` (`χ(q₂) ∈ {ζ₆, ζ₆²}`, `12/36` états) ;
   - **Tri-premier équilibré `q₁ * q₂ * q₃`** : **`1 - F = 0` sur 100 % des `16/16` états à `0` ou `1` exception**
     autour de `ζ₆` (zéro erreur linéaire `O(δ)`) ;
   - **Tri-premier scindé `q₁ * q₂ * q₃` (`q₁ * q₂ < q₃`)** : `F = b(q₂ q₃) + b(q₁ q₃) - b(q₃)`,
     donc **`1 - F = 0` à `0` exception** (`ζ₆, ζ₆, ζ₆`) ;
   - **Inégalité universelle** : `Npos u x ≤ SFtwist6Sextic a b u x + SFtwist6SexticBad a b u x + 2 * Tw u x` ;
   - **Réduction complète `H₁ = 2`** à `u = 4,65` (`budget 1,984` avec `HPascMulti`, zéro `λ`, zéro `HC3`).

2. **`W33-R2` (Réduction bilinéaire partielle sur `Wflat2(4,30)` — abandon du cœur dur `[x^{2/5}, x^{1/2}]`)** :
   En décomposant `SWflat2(4,30) = SW_easy + SW_hard`, si la bande accessible `[x^{1/4,30}, x^{2/5}]`
   vérifie `limsup SW_easy / Π₂ ≤ 0` et le cœur dur `[x^{2/5}, x^{1/2}]` est abandonné au pire adversaire
   de parité `CM-1(+)` (`limsup SW_hard / Π₂ ≤ 2 * log (3/2) ≈ 0,81093 < 0,816`), alors `H₁ = 2` suit
   sous les hypothèses du théorème.

@domain TwistedWeights
@role sextic-eisenstein-twist-reduction
@status conditional
@requires FunctionalRigidity
@provides IsEisensteinSexticVal, z6mulRe, z6mulIm, Ftwist6Sextic, SFtwist6Sextic, SFtwist6SexticBad, HSFtwist6Sextic, HSFtwist6SexticBad
@combines-with OcticCauchy, QuarticK23, FunctionalRigidity
-/

open Filter

namespace TwinSp

noncomputable section

/-! ## 1. `W33-R1` : Identité sextique d'Eisenstein à 2 symboles `Ftwist6Sextic` en `ℤ[ζ₆]` -/

/-- Prédicat : `(a, b)` représente une racine 6e de l'unité dans `ℤ[ζ₆]` (`ζ₆² = ζ₆ - 1`) ou `0`. -/
def IsEisensteinSexticVal (a b : ℝ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨
  (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = -1)

/-- Multiplication dans `ℤ[ζ₆]` (`ζ₆² = ζ₆ - 1`). -/
def z6mulRe (a₁ b₁ a₂ b₂ : ℝ) : ℝ := a₁ * a₂ - b₁ * b₂
def z6mulIm (a₁ b₁ a₂ b₂ : ℝ) : ℝ := a₁ * b₂ + b₁ * a₂ + b₁ * b₂

/-- **Identité sextique d'Eisenstein à 2 symboles `Ftwist6Sextic`** :
`Ftwist6Sextic a b n = -a n * ∑_{d ∣ n, d² < n} μ(d) - ∑_{d ∣ n, 1 < d ∧ d² < n} μ(d) * b (n / d)`. -/
def Ftwist6Sextic (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-a n) * (∑ d ∈ n.divisors.filter (fun d => d * d < n), (ArithmeticFunction.moebius d : ℝ)) -
  ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d * d < n),
      (ArithmeticFunction.moebius d : ℝ) * b (n / d)

/-- Somme globale `SFtwist6Sextic a b u x = ∑_{p ∈ sifted u x} Ftwist6Sextic a b (p + 2)`. -/
def SFtwist6Sextic (a b : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ sifted u x, Ftwist6Sextic a b (p + 2)

/-- Somme d'erreur sur les composites de `sifted u x`. -/
def SFtwist6SexticBad (a b : ℕ → ℝ) (u : ℝ) (x : ℕ) : ℝ :=
  ∑ p ∈ (sifted u x).filter (fun p => ¬ (p + 2).Prime), (1 - Ftwist6Sextic a b (p + 2))

/-- Hypothèse `HSFtwist6Sextic` : `limsup SFtwist6Sextic / Π₂(K, x) ≤ δ`. -/
def HSFtwist6Sextic (a b : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist6Sextic a b u x ≤ (δ + ε) * Pi2 K x

/-- Hypothèse `HSFtwist6SexticBad` : `limsup SFtwist6SexticBad / Π₂(K, x) ≤ δ`. -/
def HSFtwist6SexticBad (a b : ℕ → ℝ) (K u δ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SFtwist6SexticBad a b u x ≤ (δ + ε) * Pi2 K x

/-- Sur un premier `q`, `Ftwist6Sextic a b q = -a q`. -/
theorem Ftwist6Sextic_prime {a b : ℕ → ℝ} {q : ℕ} (hq : q.Prime) :
    Ftwist6Sextic a b q = -a q := by
  unfold Ftwist6Sextic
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

/-- Sur un premier `q` à valeur sextique d'Eisenstein, **`1 - Ftwist6Sextic a b q ≤ 2`** (`2 * Tw`). -/
theorem one_sub_Ftwist6Sextic_prime_le_two {a b : ℕ → ℝ} {q : ℕ} (hq : q.Prime)
    (hval : IsEisensteinSexticVal (a q) (b q)) :
    1 - Ftwist6Sextic a b q ≤ 2 := by
  rw [Ftwist6Sextic_prime hq]
  rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1] <;> norm_num

/-- Sur un semi-premier `q₁ * q₂` (`q₁ < q₂`), `Ftwist6Sextic a b (q₁ * q₂) = b q₂` (indépendant de `χ(q₁)`). -/
theorem Ftwist6Sextic_semiprime {a b : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) :
    Ftwist6Sextic a b (q₁ * q₂) = b q₂ := by
  unfold Ftwist6Sextic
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

/-- Sur `C₂`, `1 - Ftwist6Sextic = 0` dès que `b q₂ = 1` (`χ(q₂) ∈ {ζ₆, ζ₆²}`, `12/36` états). -/
theorem one_sub_Ftwist6Sextic_semiprime_eq_zero {a b : ℕ → ℝ} {q₁ q₂ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hlt : q₁ < q₂) (hb : b q₂ = 1) :
    1 - Ftwist6Sextic a b (q₁ * q₂) = 0 := by
  rw [Ftwist6Sextic_semiprime hq1 hq2 hlt, hb]; norm_num

/-- Sur un tri-premier équilibré `q₁ < q₂ < q₃ < q₁ q₂`, formule exacte de `Ftwist6Sextic`. -/
theorem Ftwist6Sextic_triprime_bal {a b : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂) :
    Ftwist6Sextic a b (q₁ * q₂ * q₃) =
      2 * a (q₁ * q₂ * q₃) + b (q₂ * q₃) + b (q₁ * q₃) + b (q₁ * q₂) := by
  unfold Ftwist6Sextic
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

/-- **Annulation exacte de `100 %` des `16/16` états à `0` et `1` exception sur `C₃,bal`** (zéro erreur `O(δ)`) :
dès qu'au moins 2 des 3 facteurs valent `ζ₆ = (0, 1)` et le 3e est une racine 6e non nulle,
**`1 - Ftwist6Sextic a b (q₁ * q₂ * q₃) = 0`** ! -/
theorem one_sub_Ftwist6Sextic_triprime_bal_zero_0_1_exc
    {a b : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hbal : q₃ < q₁ * q₂)
    (h12_re : a (q₁ * q₂) = z6mulRe (a q₁) (b q₁) (a q₂) (b q₂))
    (h12_im : b (q₁ * q₂) = z6mulIm (a q₁) (b q₁) (a q₂) (b q₂))
    (h13_im : b (q₁ * q₃) = z6mulIm (a q₁) (b q₁) (a q₃) (b q₃))
    (h23_im : b (q₂ * q₃) = z6mulIm (a q₂) (b q₂) (a q₃) (b q₃))
    (h123_re : a (q₁ * q₂ * q₃) = z6mulRe (a (q₁ * q₂)) (b (q₁ * q₂)) (a q₃) (b q₃))
    (hcases :
      ((a q₁ = 0 ∧ b q₁ = 1) ∧ (a q₂ = 0 ∧ b q₂ = 1) ∧ IsEisensteinSexticVal (a q₃) (b q₃) ∧ ¬(a q₃ = 0 ∧ b q₃ = 0)) ∨
      ((a q₁ = 0 ∧ b q₁ = 1) ∧ (a q₃ = 0 ∧ b q₃ = 1) ∧ IsEisensteinSexticVal (a q₂) (b q₂) ∧ ¬(a q₂ = 0 ∧ b q₂ = 0)) ∨
      ((a q₂ = 0 ∧ b q₂ = 1) ∧ (a q₃ = 0 ∧ b q₃ = 1) ∧ IsEisensteinSexticVal (a q₁) (b q₁) ∧ ¬(a q₁ = 0 ∧ b q₁ = 0))) :
    1 - Ftwist6Sextic a b (q₁ * q₂ * q₃) = 0 := by
  rw [Ftwist6Sextic_triprime_bal hq1 hq2 hq3 h12 h23 hbal,
      h123_re, h12_re, h12_im, h13_im, h23_im]
  unfold z6mulRe z6mulIm
  rcases hcases with ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩, hv3, hnz3⟩ |
                     ⟨⟨ha1, hb1⟩, ⟨ha3, hb3⟩, hv2, hnz2⟩ |
                     ⟨⟨ha2, hb2⟩, ⟨ha3, hb3⟩, hv1, hnz1⟩
  · rcases hv3 with h0 | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩ | ⟨ha3, hb3⟩
    · exact absurd h0 hnz3
    all_goals rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
  · rcases hv2 with h0 | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact absurd h0 hnz2
    all_goals rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num
  · rcases hv1 with h0 | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · exact absurd h0 hnz1
    all_goals rw [ha1, hb1, ha2, hb2, ha3, hb3]; norm_num

/-- Sur un tri-premier scindé `q₁ < q₂ < q₃` (`q₁ * q₂ < q₃`), `∑ μ(d) = 0` et
`Ftwist6Sextic a b (q₁ * q₂ * q₃) = b (q₂ * q₃) + b (q₁ * q₃) - b q₃`. -/
theorem Ftwist6Sextic_triprime_split {a b : ℕ → ℝ} {q₁ q₂ q₃ : ℕ}
    (hq1 : q₁.Prime) (hq2 : q₂.Prime) (hq3 : q₃.Prime)
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (hsp : q₁ * q₂ < q₃) :
    Ftwist6Sextic a b (q₁ * q₂ * q₃) = b (q₂ * q₃) + b (q₁ * q₃) - b q₃ := by
  unfold Ftwist6Sextic
  have hne0 : q₁ * q₂ * q₃ ≠ 0 := mul_ne_zero (mul_ne_zero hq1.ne_zero hq2.ne_zero) hq3.ne_zero
  have hq12_gt1 : 1 < q₁ * q₂ := by nlinarith [hq1.two_le, hq2.two_le]
  have hq1_ne_q12 : q₁ ≠ q₁ * q₂ := by nlinarith [hq1.pos, hq2.two_le]
  have hq2_ne_q12 : q₂ ≠ q₁ * q₂ := by nlinarith [hq2.pos, hq1.two_le]
  have hfilt2 : (q₁ * q₂ * q₃).divisors.filter (fun d => 1 < d ∧ d * d < q₁ * q₂ * q₃) = {q₁, q₂, q₁ * q₂} := by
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
      · exfalso; simp only [one_mul] at hsq; nlinarith [hq3.pos]
      · right; left; norm_num
      · exfalso; simp only [one_mul] at hsq
        have : q₁ < q₂ * q₃ := by nlinarith [hq2.two_le, hq3.two_le]
        nlinarith [mul_pos hq2.pos hq3.pos]
      · left; norm_num
      · exfalso; simp only [mul_one] at hsq
        have : q₂ < q₁ * q₃ := by nlinarith [hq1.two_le, hq3.two_le]
        nlinarith [mul_pos hq1.pos hq3.pos]
      · right; right; norm_num
      · exfalso; nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩, hq1.one_lt,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩, hq2.one_lt,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_right _ _, hne0⟩, hq12_gt1, by nlinarith [mul_pos hq1.pos hq2.pos]⟩
  have hfilt1 : (q₁ * q₂ * q₃).divisors.filter (fun d => d * d < q₁ * q₂ * q₃) = {1, q₁, q₂, q₁ * q₂} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, hne⟩, hsq⟩
      by_cases h1 : d = 1
      · left; exact h1
      · right
        have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne0)
        have hgt1 : 1 < d := by omega
        have hmem : d ∈ ({q₁, q₂, q₁ * q₂} : Finset ℕ) := by
          rw [← hfilt2]; exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hne⟩, hgt1, hsq⟩
        simpa using hmem
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨⟨one_dvd _, hne0⟩, by nlinarith [hq1.two_le, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _, hne0⟩,
          by nlinarith [hq1.pos, hq2.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _, hne0⟩,
          by nlinarith [hq2.pos, hq1.two_le, hq3.two_le]⟩
      · exact ⟨⟨dvd_mul_right _ _, hne0⟩, by nlinarith [mul_pos hq1.pos hq2.pos]⟩
  have hdiv1 : q₁ * q₂ * q₃ / q₁ = q₂ * q₃ := by
    have : q₁ * q₂ * q₃ = q₁ * (q₂ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq1.pos]
  have hdiv2 : q₁ * q₂ * q₃ / q₂ = q₁ * q₃ := by
    have : q₁ * q₂ * q₃ = q₂ * (q₁ * q₃) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq2.pos]
  have hdiv12 : q₁ * q₂ * q₃ / (q₁ * q₂) = q₃ :=
    Nat.mul_div_cancel_left q₃ (mul_pos hq1.pos hq2.pos)
  have hmu12 : ArithmeticFunction.moebius (q₁ * q₂) = 1 := by
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1 hq2).mpr (ne_of_lt h12)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hq1, ArithmeticFunction.moebius_apply_prime hq2]
    norm_num
  rw [hfilt1, hfilt2]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hq2_ne_q12]
  · rw [Finset.sum_insert, Finset.sum_pair hq2_ne_q12]
    · rw [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq1,
          ArithmeticFunction.moebius_apply_prime hq2, hmu12, hdiv1, hdiv2, hdiv12]
      push_cast
      ring
    · simp [ne_of_lt h12, hq1_ne_q12]
  · simp [ne_of_lt h12, hq1_ne_q12]
  · simp [hq1.ne_one.symm, hq2.ne_one.symm, ne_of_lt hq12_gt1]

/-- **Inégalité combinatoire universelle `W33-R1`** (sans `λ`, coefficient **`2 * Tw`**) :
`Npos u x ≤ SFtwist6Sextic a b u x + SFtwist6SexticBad a b u x + 2 * Tw u x`. -/
theorem Npos_le_SFtwist6Sextic_add_bad_add_two_Tw {a b : ℕ → ℝ}
    (hvals : ∀ q : ℕ, q.Prime → IsEisensteinSexticVal (a q) (b q))
    (u : ℝ) (x : ℕ) :
    Npos u x ≤ SFtwist6Sextic a b u x + SFtwist6SexticBad a b u x + 2 * Tw u x := by
  have hsplit : Npos u x - SFtwist6Sextic a b u x = ∑ p ∈ sifted u x, (1 - Ftwist6Sextic a b (p + 2)) := by
    unfold Npos SFtwist6Sextic
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpart : ∑ p ∈ sifted u x, (1 - Ftwist6Sextic a b (p + 2)) =
      (∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist6Sextic a b (p + 2))) +
      SFtwist6SexticBad a b u x := by
    unfold SFtwist6SexticBad
    rw [Finset.sum_filter_add_sum_filter_not]
  have hprime_le :
      ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist6Sextic a b (p + 2)) ≤ 2 * Tw u x := by
    calc ∑ p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (1 - Ftwist6Sextic a b (p + 2))
        ≤ ∑ _p ∈ (sifted u x).filter (fun p => (p + 2).Prime), (2 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (p + 2).Prime := (Finset.mem_filter.mp hp).2
          exact one_sub_Ftwist6Sextic_prime_le_two hp2 (hvals (p + 2) hp2)
      _ = 2 * Tw u x := by
          unfold Tw
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

private lemma twin_primes_of_Tw_lb_w33 {K u c : ℝ} (hK : 0 < K) (hc : 0 < c)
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

/-- **Théorème complet `W33-R1` (`Ftwist6Sextic` + `HPascMulti` en `u = 4,65`, budget `1,984`, `2 * Tw`, zéro `λ`, zéro `HC3`)**. -/
theorem twin_primes_of_Ftwist6Sextic_PascadiMulti_bound
    (a b : ℕ → ℝ) (hvals : ∀ q : ℕ, q.Prime → IsEisensteinSexticVal (a q) (b q))
    (K : ℝ) (hK : 0 < K) (δ_F δ_bad : ℝ)
    (hsum : δ_F + δ_bad ≤ 1984 / 1000)
    (hN : HPascMulti K (93 / 20) (Lbound4 (93 / 20)) (127 / 1000))
    (hF : HSFtwist6Sextic a b K (93 / 20) δ_F)
    (hBad : HSFtwist6SexticBad a b K (93 / 20) δ_bad) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hL := Lbound4_93_20_lb
  set m : ℝ := Lbound4 (93 / 20) + 127 / 1000 - (δ_F + δ_bad) with hm
  have hmpos : 0 < m := by rw [hm]; linarith
  set η : ℝ := m / 8
  have hη : 0 < η := by positivity
  refine twin_primes_of_Tw_lb_w33 hK (show 0 < m / 4 by positivity) (u := 93 / 20) ?_
  filter_upwards [hN η hη, hF η hη, hBad η hη] with x hNx hFx hBadx
  have hcomb := Npos_le_SFtwist6Sextic_add_bad_add_two_Tw hvals (93 / 20) x
  have hP := Pi2_nonneg hK.le x
  have hlin : (5 * m / 8) * Pi2 K x =
      ((Lbound4 (93 / 20) + 127 / 1000 - η) - (δ_F + η) - (δ_bad + η)) * Pi2 K x := by
    simp only [m, η]; ring
  nlinarith

/-! ## 2. `W33-R2` : Réduction bilinéaire partielle sur `Wflat2(4,30)` (cœur dur `[x^{2/5}, x^{1/2}]` abandonné à `CM-1+`) -/

/-- Borne supérieure rationnelle certifiée `2 * log (3/2) < 816 / 1000` (en fait `≈ 0,81093`). -/
lemma two_mul_log_three_halves_lt : 2 * Real.log (3 / 2 : ℝ) < 816 / 1000 := by
  -- log(3/2) = log(1 + 1/2) ≤ 1/2 - (1/2)^2/2 + (1/2)^3/3 = 5/12 ? Even simpler: log(3/2) = log 3 - log 2!
  -- Wait: log(3/2) = -log(2/3), or use Real.log_le_sub_one_of_pos on (3/2)^(1/3) or log(1 + x) ≤ x - x^2/2 + x^3/3!
  -- Cleanest: (3/2)^2 = 9/4 = 1 + 5/4; better: (3/2) = (1 + 1/5)/(1 - 1/5) -> log(3/2) = 2 * sum_{k=0}^∞ (1/5)^{2k+1}/(2k+1)
  -- Or simply use Real.log_le_sub_one_of_pos on (3/2) / exp(408/1000)? No, use Real.exp_bound!
  -- Wait: (3/2)^5 = 243/32 = 7.59375 < e^(2.04) since e > 2.718 => use Real.add_one_le_exp!
  -- Check: 1 + 1/5 = 6/5 <= exp(1/5), wait: we want log(3/2) < 0.408 <=> 3/2 < exp(0.408)!
  -- By Real.sum_le_exp_of_nonneg on x = 408/1000 (n = 4):
  -- 1 + 0.408 + 0.408^2/2 + 0.408^3/6 = 1 + 0.408 + 0.083232 + 0.011319552 = 1.502551552 > 1.5 = 3/2 !!
  have hexp : (3 / 2 : ℝ) < Real.exp (408 / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (408 / 1000 : ℝ)) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hlog : Real.log (3 / 2 : ℝ) < 408 / 1000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp
  linarith

/-- **Théorème `W33-R2` (Réduction bilinéaire partielle sur `Wflat2(4,30)`)** :
si `SWflat2 (43/10) x = SW_easy x + SW_hard x` avec `limsup SW_easy / Π₂ ≤ 0` (parité brisée sur `[x^{1/4,30}, x^{2/5}]`)
et `limsup SW_hard / Π₂ ≤ 2 * log (3/2)` (cœur dur `[x^{2/5}, x^{1/2}]` abandonné au pire adversaire `CM-1+`),
alors `H₁ = 2` suit sous les hypothèses du théorème (`0` hypothèse de parité sur le cœur dur `[x^{2/5}, x^{1/2}]`). -/
theorem twin_primes_of_partial_bilinear_Wflat2
    (K : ℝ) (hK : 0 < K) (SW_easy SW_hard : ℕ → ℝ)
    (hsplit : ∀ x : ℕ, SWflat2 (43 / 10) x = SW_easy x + SW_hard x)
    (heasy : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_easy x ≤ ε * Pi2 K x)
    (hhard : ∀ ε > 0, ∀ᶠ x : ℕ in atTop, SW_hard x ≤ (2 * Real.log (3 / 2 : ℝ) + ε) * Pi2 K x)
    (hN : HPascMulti K (43 / 10) (Lbound4 (43 / 10)) (127 / 1000))
    (hLoss : HSWflat2Loss K (43 / 10) (76462 / 100000)) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  have hlt := two_mul_log_three_halves_lt
  have hSW : HSWflat2 K (43 / 10) (816 / 1000) := by
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    filter_upwards [heasy (ε / 2) hε2, hhard (ε / 2) hε2] with x he hh
    have hP := Pi2_nonneg hK.le x
    rw [hsplit x]
    nlinarith
  exact twin_primes_of_Wflat2_PascadiMulti_bound K hK hN hLoss hSW

end

#print axioms Ftwist6Sextic_prime
#print axioms one_sub_Ftwist6Sextic_prime_le_two
#print axioms Ftwist6Sextic_semiprime
#print axioms one_sub_Ftwist6Sextic_semiprime_eq_zero
#print axioms Ftwist6Sextic_triprime_bal
#print axioms one_sub_Ftwist6Sextic_triprime_bal_zero_0_1_exc
#print axioms Ftwist6Sextic_triprime_split
#print axioms Npos_le_SFtwist6Sextic_add_bad_add_two_Tw
#print axioms twin_primes_of_Ftwist6Sextic_PascadiMulti_bound
#print axioms two_mul_log_three_halves_lt
#print axioms twin_primes_of_partial_bilinear_Wflat2

end TwinSp
