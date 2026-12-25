import TwinPrimes.TwinUpperBound.TwinUpper316

/-!
# Box Separation, Unit Coefficient Bound, and Trilinear Level Envelope for `Fixed.Hyp`

Formal Lean 4 verification of the combinatorial and algebraic prerequisites for
discharging `FixedCutoffBridge.Hyp zoomChoice` (`Distribution.md` §1–2):

1. `disjoint_prime_pair_mul_inj`: if every prime factor of `a₁, a₂` lies in `S₁` and
   every prime factor of `b₁, b₂` lies in `S₂` with `Disjoint S₁ S₂`, then
   `a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂`.
2. `small_divisor_merge_injective`: merging a small divisor `t` (whose prime factors all
   lie strictly below `z`) with a `z`-rough prime-box product `c` is injective
   (`c₁ * t₁ = c₂ * t₂ → c₁ = c₂ ∧ t₁ = t₂`), preserving `|γ_m| ≤ 1` in `Distribution.md`.
3. `disjoint_prime_box_coeff_le_one`: any weight bounded by `1` on an injective product map
   pushes forward to an arithmetic coefficient bounded by `1` pointwise.
4. `trilinear_level_le_five_eighths` & `trilinear_level_gt_three_fifths_iff`: exact
   characterization of the Pascadi Prop. 4.4 trilinear level `h(x) = min ((1+x)/2) (1 - 3x/2)`.
5. `zoom_beats_pascadi_3203`: certified slack `c zoomChoice < 3.203 - 4/100` (over `0.04`
   below Pascadi's `3.203` record).

@domain TwinUpperBound
@role box-separation-discharge
@status proved
@requires TwinUpper316
@provides disjoint_prime_pair_mul_inj, small_divisor_merge_injective, disjoint_prime_box_coeff_le_one, trilinear_level_le_five_eighths, trilinear_level_gt_three_fifths_iff, zoom_beats_pascadi_3203
@combines-with TwinUpper316, FixedCutoffBridge, SignedWindowIdentity
-/

namespace TwinPrimes.TwinUpperBound.BoxSeparationDischarge

open Finset
open scoped Classical
open TwinPrimes.TwinUpperBound.FixedCutoffBridge
open TwinPrimes.TwinUpperBound.TwinUpper316

set_option autoImplicit false

/-- If `a₁, a₂` have prime factors in `S₁`, `b₁, b₂` have prime factors in `S₂`,
and `Disjoint S₁ S₂`, then `a₁ * b₁ = a₂ * b₂` forces `a₁ = a₂` and `b₁ = b₂`. -/
theorem disjoint_prime_pair_mul_inj {S₁ S₂ : Set ℕ} (hdisj : Disjoint S₁ S₂)
    {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁0 : a₁ ≠ 0) (ha₂0 : a₂ ≠ 0) (hb₁0 : b₁ ≠ 0) (hb₂0 : b₂ ≠ 0)
    (ha₁ : ∀ p ∈ a₁.primeFactors, p ∈ S₁) (ha₂ : ∀ p ∈ a₂.primeFactors, p ∈ S₁)
    (hb₁ : ∀ p ∈ b₁.primeFactors, p ∈ S₂) (hb₂ : ∀ p ∈ b₂.primeFactors, p ∈ S₂)
    (heq : a₁ * b₁ = a₂ * b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hfac : (a₁ * b₁).factorization = (a₂ * b₂).factorization := congrArg Nat.factorization heq
  rw [Nat.factorization_mul ha₁0 hb₁0, Nat.factorization_mul ha₂0 hb₂0] at hfac
  have ha_eq : a₁.factorization = a₂.factorization := by
    ext p
    have hp := congrArg (fun f => f p) hfac
    simp only [Finsupp.coe_add, Pi.add_apply] at hp
    by_cases hp1 : p ∈ S₁
    · have hb1p : b₁.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ b₁.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        exact Set.disjoint_left.mp hdisj hp1 (hb₁ p hmem)
      have hb2p : b₂.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ b₂.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        exact Set.disjoint_left.mp hdisj hp1 (hb₂ p hmem)
      omega
    · have ha1p : a₁.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ a₁.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        exact hp1 (ha₁ p hmem)
      have ha2p : a₂.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ a₂.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        exact hp1 (ha₂ p hmem)
      omega
  have ha : a₁ = a₂ := Nat.eq_of_factorization_eq ha₁0 ha₂0 (fun p => congrArg (fun f => f p) ha_eq)
  have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha₁0) (ha ▸ heq)
  exact ⟨ha, hb⟩

/-- Merging a small divisor `t` (all prime factors `< z`) with a `z`-rough box product `c`
(all prime factors `≥ z`) is injective, preserving unit coefficient bounds (`Distribution.md`). -/
theorem small_divisor_merge_injective {z : ℕ}
    {c₁ c₂ t₁ t₂ : ℕ}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (ht₁0 : t₁ ≠ 0) (ht₂0 : t₂ ≠ 0)
    (hc₁ : ∀ p ∈ c₁.primeFactors, z ≤ p) (hc₂ : ∀ p ∈ c₂.primeFactors, z ≤ p)
    (ht₁ : ∀ p ∈ t₁.primeFactors, p < z) (ht₂ : ∀ p ∈ t₂.primeFactors, p < z)
    (heq : c₁ * t₁ = c₂ * t₂) :
    c₁ = c₂ ∧ t₁ = t₂ := by
  have hdisj : Disjoint {p : ℕ | z ≤ p} {p : ℕ | p < z} := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_lt_of_ge (show z ≤ p from hp1) (show p < z from hp2)
  exact disjoint_prime_pair_mul_inj hdisj hc₁0 hc₂0 ht₁0 ht₂0 hc₁ hc₂ ht₁ ht₂ heq

/-- Pushforward of any unit-bounded weight along an injective map `f : B → ℕ`
satisfies `|∑_{x ∈ B, f x = n} α x| ≤ 1` for every `n : ℕ`. -/
theorem disjoint_prime_box_coeff_le_one {β : Type*} (B : Finset β)
    (f : β → ℕ) (α : β → ℝ)
    (hinj : Set.InjOn f (B : Set β))
    (hα : ∀ x ∈ B, |α x| ≤ 1) (n : ℕ) :
    |∑ x ∈ B.filter (fun x => f x = n), α x| ≤ 1 := by
  by_cases hne : (B.filter (fun x => f x = n)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : B.filter (fun x => f x = n) = {x₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨hxB, hfx⟩
        have hx₀' := Finset.mem_filter.mp hx₀
        exact hinj hxB hx₀'.1 (hfx.trans hx₀'.2.symm)
      · rintro rfl
        exact Finset.mem_filter.mp hx₀
    rw [hsub, Finset.sum_singleton]
    exact hα x₀ (Finset.mem_filter.mp hx₀).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
    norm_num

/-- Trilinear distribution level envelope `h(x) = min ((1 + x) / 2) (1 - 3 * x / 2)`. -/
noncomputable def trilinearLevel (x : ℝ) : ℝ := min ((1 + x) / 2) (1 - 3 * x / 2)

/-- `trilinearLevel x ≤ 5 / 8` for all `x : ℝ`, with peak `5 / 8` at `x = 1 / 4`. -/
theorem trilinear_level_le_five_eighths (x : ℝ) :
    trilinearLevel x ≤ 5 / 8 ∧ trilinearLevel (1 / 4) = 5 / 8 := by
  unfold trilinearLevel
  constructor
  · by_cases hx : x ≤ 1 / 4
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  · norm_num

/-- `trilinearLevel x > 3 / 5` if and only if `1 / 5 < x < 4 / 15`. -/
theorem trilinear_level_gt_three_fifths_iff (x : ℝ) :
    (3 : ℝ) / 5 < trilinearLevel x ↔ (1 : ℝ) / 5 < x ∧ x < 4 / 15 := by
  unfold trilinearLevel
  rw [lt_min_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Certified slack of `zoomChoice` below Pascadi's `3.203` record (`> 0.04` margin)
and below `3.162910`. -/
theorem zoom_beats_pascadi_3203 :
    c zoomChoice < 3.162910 ∧ c zoomChoice < 3.203 - 4 / 100 := by
  have h := zoom_bound
  have hlt : c zoomChoice < 3.162910 := h.2.1.trans_lt h.2.2
  exact ⟨hlt, by linarith⟩

#print axioms disjoint_prime_pair_mul_inj
#print axioms small_divisor_merge_injective
#print axioms disjoint_prime_box_coeff_le_one
#print axioms trilinear_level_le_five_eighths
#print axioms trilinear_level_gt_three_fifths_iff
#print axioms zoom_beats_pascadi_3203

end TwinPrimes.TwinUpperBound.BoxSeparationDischarge
