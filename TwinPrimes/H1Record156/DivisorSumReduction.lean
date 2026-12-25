import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Centered Prime-Divisibility Character and Discrepancy-Reduction Core (§2.2, §3, §5, §6)

Faithful, axiom-free formalization (`0 sorry`, `0` external axioms, `0 native_decide`)
of the algebraic sieve-character and discrepancy-reduction core of Sections 2.2, 3, 5,
and 6 of Jihao Liu (`liuxiv:2612.0029v6`):

1. **Centered prime-divisibility character `chiP`** (Set-up 2.2, p. 6; §3):
   `chiP p n = (1 - if p ∣ n then p else 0) / (p - 1)`.
   Proved for `2 ≤ p`:
   - `chiP_of_dvd`, `chiP_zero : chiP p 0 = -1`
   - `chiP_of_not_dvd : ¬ p ∣ n → chiP p n = 1 / (p - 1)`
   - `chiP_periodic : chiP p (n + p) = chiP p n` and `chiP_mod`
   - `chiP_abs_le_one : |chiP p n| ≤ 1`
   - `chiP_sum_range_eq_zero : ∑ r ∈ Finset.range p, chiP p r = 0`
   - `chiP_sq_sum_range : ∑ r ∈ Finset.range p, (chiP p r) ^ 2 = p / (p - 1)`
   - `coprime_indicator_eq_chiP` (`1_{p ∤ n} = (1 - 1 / p) * (1 + χ_p(n))`) and
     multiplicative divisor character `chiD` (`chiD_empty`, `chiD_insert`, `chiD_abs_le_one`).
2. **Discrepancy `Delta_q` linearity & decomposition** (Definition 5.13, pp. 42–43;
   Proposition 6.3 / Theorem 6.7):
   - `discrepancy a S q c phi_q`
   - `discrepancy_zero`, `discrepancy_add`, `discrepancy_smul`, `discrepancy_sum`
   - `abs_discrepancy_sum_le`
   - `weighted_discrepancy_sum_le`, `abs_weighted_discrepancy_sum_le`, and
     `weighted_discrepancy_sum_le_of_bounds` (triangle inequality preserved under
     nonnegative modulus weights `w q ≥ 0`).

@domain H1Record156
@role divisor-sum-reduction
@status proved
@requires none
@provides chiP, chiP_of_dvd, chiP_zero, chiP_of_not_dvd, chiP_periodic, chiP_mod, chiP_abs_le_one, chiP_sum_range_eq_zero, chiP_sq_sum_range, coprime_indicator_eq_chiP, chiD, chiD_empty, chiD_insert, chiD_abs_le_one, discrepancy, discrepancy_zero, discrepancy_add, discrepancy_smul, discrepancy_sum, abs_discrepancy_sum_le, weighted_discrepancy_sum_le, abs_weighted_discrepancy_sum_le, weighted_discrepancy_sum_le_of_bounds
@combines-with TwinPrimes.H1Record156
-/

set_option autoImplicit false

namespace TwinPrimes.H1Record156

open scoped BigOperators

noncomputable section

/-! ## 1. Centered Prime-Divisibility Character `χ_p` (Set-up 2.2 & §3) -/

/-- Centered prime-divisibility character `χ_p(n) = (1 - p · 1_{p ∣ n}) / (p - 1)`
(Jihao Liu, `liuxiv:2612.0029v6`, Set-up 2.2, p. 6). -/
def chiP (p n : ℕ) : ℝ :=
  (1 - if p ∣ n then (p : ℝ) else 0) / ((p : ℝ) - 1)

private lemma sub_one_ne_zero_of_two_le {p : ℕ} (hp : 2 ≤ p) : (p : ℝ) - 1 ≠ 0 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith

private lemma sub_one_pos_of_two_le {p : ℕ} (hp : 2 ≤ p) : 0 < (p : ℝ) - 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith

private lemma not_dvd_of_pos_lt {p r : ℕ} (hr0 : 0 < r) (hrp : r < p) : ¬ p ∣ r := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · omega
  · rw [Nat.mul_succ] at hk
    omega

/-- Value of `χ_p(n)` when `p ∣ n`: `χ_p(n) = -1` for `2 ≤ p`. -/
theorem chiP_of_dvd {p n : ℕ} (hp : 2 ≤ p) (hn : p ∣ n) : chiP p n = -1 := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hp
  unfold chiP
  simp only [hn, ↓reduceIte]
  field_simp [hp1]
  ring

/-- Value of `χ_p` at `0`: `χ_p(0) = -1` for `2 ≤ p`. -/
theorem chiP_zero (p : ℕ) (hp : 2 ≤ p) : chiP p 0 = -1 :=
  chiP_of_dvd hp (dvd_zero p)

/-- Value of `χ_p(n)` when `¬ p ∣ n`: `χ_p(n) = 1 / (p - 1)`. -/
theorem chiP_of_not_dvd (p n : ℕ) (hn : ¬ p ∣ n) : chiP p n = 1 / ((p : ℝ) - 1) := by
  unfold chiP
  simp only [hn, ↓reduceIte, sub_zero]

/-- Periodicity of `χ_p`: `χ_p(n + p) = χ_p(n)`. -/
theorem chiP_periodic (p n : ℕ) : chiP p (n + p) = chiP p n := by
  unfold chiP
  have hdvd : p ∣ n + p ↔ p ∣ n := by
    constructor
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · have hp0 : p = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hp0; subst hn0
        exact dvd_refl 0
      · rw [Nat.mul_succ] at hk
        exact ⟨k, by omega⟩
    · exact fun h => dvd_add h (dvd_refl p)
  simp only [hdvd]

/-- Residue invariance of `χ_p`: `χ_p(n % p) = χ_p(n)`. -/
theorem chiP_mod (p n : ℕ) : chiP p (n % p) = chiP p n := by
  unfold chiP
  have hdvd : p ∣ n % p ↔ p ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  simp only [hdvd]

/-- Pointwise bound `|χ_p(n)| ≤ 1` for `2 ≤ p`. -/
theorem chiP_abs_le_one (p n : ℕ) (hp : 2 ≤ p) : |chiP p n| ≤ 1 := by
  by_cases hn : p ∣ n
  · rw [chiP_of_dvd hp hn]
    norm_num
  · rw [chiP_of_not_dvd p n hn]
    have hp1_ge : (1 : ℝ) ≤ (p : ℝ) - 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hp1_pos : 0 < (p : ℝ) - 1 := sub_one_pos_of_two_le hp
    rw [abs_of_pos (one_div_pos.mpr hp1_pos), div_le_one hp1_pos]
    exact hp1_ge

/-- Zero-sum property over a full residue system mod `p`:
`∑ r ∈ Finset.range p, χ_p(r) = 0` for `2 ≤ p`. -/
theorem chiP_sum_range_eq_zero (p : ℕ) (hp : 2 ≤ p) :
    ∑ r ∈ Finset.range p, chiP p r = 0 := by
  have hp_pos : 0 < p := by omega
  have hp0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_pos
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hp
  rw [← Finset.add_sum_erase (Finset.range p) (chiP p) hp0, chiP_zero p hp]
  have hsum :
      ∑ r ∈ (Finset.range p).erase 0, chiP p r =
        ∑ _r ∈ (Finset.range p).erase 0, (1 / ((p : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hr
    exact chiP_of_not_dvd p r (not_dvd_of_pos_lt (Nat.pos_of_ne_zero hr.1) hr.2)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp0, Finset.card_range]
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hcast]
  field_simp [hp1]
  ring

/-- Second-moment identity over a full residue system mod `p`:
`∑ r ∈ Finset.range p, (χ_p(r)) ^ 2 = p / (p - 1)` for `2 ≤ p`. -/
theorem chiP_sq_sum_range (p : ℕ) (hp : 2 ≤ p) :
    ∑ r ∈ Finset.range p, (chiP p r) ^ 2 = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp_pos : 0 < p := by omega
  have hp0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_pos
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hp
  rw [← Finset.add_sum_erase (Finset.range p) (fun r => (chiP p r) ^ 2) hp0, chiP_zero p hp]
  have hsum :
      ∑ r ∈ (Finset.range p).erase 0, (chiP p r) ^ 2 =
        ∑ _r ∈ (Finset.range p).erase 0, (1 / ((p : ℝ) - 1)) ^ 2 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hr
    rw [chiP_of_not_dvd p r (not_dvd_of_pos_lt (Nat.pos_of_ne_zero hr.1) hr.2)]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp0, Finset.card_range]
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hcast]
  field_simp [hp1]
  ring

/-- Exact prime-coprimality indicator identity (Set-up 2.2, p. 6):
`1_{p ∤ n} = (1 - 1 / p) * (1 + χ_p(n))` for `2 ≤ p`. -/
theorem coprime_indicator_eq_chiP (p n : ℕ) (hp : 2 ≤ p) :
    (if p ∣ n then (0 : ℝ) else 1) = (1 - 1 / (p : ℝ)) * (1 + chiP p n) := by
  have hp0 : (p : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_one_ne_zero_of_two_le hp
  by_cases hn : p ∣ n
  · simp only [hn, ↓reduceIte]
    rw [chiP_of_dvd hp hn]
    ring
  · simp only [hn, ↓reduceIte]
    rw [chiP_of_not_dvd p n hn]
    field_simp [hp0, hp1]
    ring

/-- Multiplicative character `χ_D(n) = ∏ p ∈ D, χ_p(n)` attached to a squarefree
set of primes `D`. -/
def chiD (D : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ D, chiP p n

/-- Normalization `χ_∅(n) = 1`. -/
theorem chiD_empty (n : ℕ) : chiD ∅ n = 1 := by
  unfold chiD
  exact Finset.prod_empty

/-- Multiplicative step `χ_{insert p D}(n) = χ_p(n) * χ_D(n)` when `p ∉ D`. -/
theorem chiD_insert {p : ℕ} {D : Finset ℕ} (hp : p ∉ D) (n : ℕ) :
    chiD (insert p D) n = chiP p n * chiD D n := by
  unfold chiD
  exact Finset.prod_insert hp

/-- Pointwise bound `|χ_D(n)| ≤ 1` when `2 ≤ p` for all `p ∈ D`. -/
theorem chiD_abs_le_one (D : Finset ℕ) (n : ℕ) (hD : ∀ p ∈ D, 2 ≤ p) :
    |chiD D n| ≤ 1 := by
  induction D using Finset.induction_on with
  | empty =>
    rw [chiD_empty]
    norm_num
  | @insert p D hp ih =>
    rw [chiD_insert hp, abs_mul]
    have hp2 : 2 ≤ p := hD p (Finset.mem_insert_self p D)
    have hD2 : ∀ q ∈ D, 2 ≤ q := fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have h1 : |chiP p n| ≤ 1 := chiP_abs_le_one p n hp2
    have h2 : |chiD D n| ≤ 1 := ih hD2
    calc
      |chiP p n| * |chiD D n| ≤ |chiP p n| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |chiP p n| := mul_one _
      _ ≤ 1 := h1

/-! ## 2. Discrepancy `Δ_q` Linearity and Weighted Decomposition (Def. 5.13, Prop. 6.3, Thm. 6.7) -/

/-- Congruence discrepancy `Δ_q(a; S, c, φ(q))`
(Jihao Liu, `liuxiv:2612.0029v6`, Definition 5.13, pp. 42–43). -/
def discrepancy (a : ℕ → ℝ) (S : Finset ℕ) (q c : ℕ) (phi_q : ℝ) : ℝ :=
  (∑ n ∈ S.filter (fun n => n % q = c % q), a n) -
    (∑ n ∈ S.filter (fun n => Nat.Coprime n q), a n) / phi_q

/-- Discrepancy of the zero sequence is `0`. -/
theorem discrepancy_zero (S : Finset ℕ) (q c : ℕ) (phi_q : ℝ) :
    discrepancy (fun _ => 0) S q c phi_q = 0 := by
  unfold discrepancy
  simp

/-- Additivity of `discrepancy` in the sequence `a`. -/
theorem discrepancy_add (a b : ℕ → ℝ) (S : Finset ℕ) (q c : ℕ) (phi_q : ℝ) :
    discrepancy (fun n => a n + b n) S q c phi_q =
      discrepancy a S q c phi_q + discrepancy b S q c phi_q := by
  unfold discrepancy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div]
  ring

/-- Homogeneity of `discrepancy` under scalar multiplication of the sequence `a`. -/
theorem discrepancy_smul (r : ℝ) (a : ℕ → ℝ) (S : Finset ℕ) (q c : ℕ) (phi_q : ℝ) :
    discrepancy (fun n => r * a n) S q c phi_q = r * discrepancy a S q c phi_q := by
  unfold discrepancy
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Finite-sum linearity of `discrepancy` across a decomposition `∑ k ∈ K, a k n`. -/
theorem discrepancy_sum {ι : Type*} (K : Finset ι) (a : ι → ℕ → ℝ)
    (S : Finset ℕ) (q c : ℕ) (phi_q : ℝ) :
    discrepancy (fun n => ∑ k ∈ K, a k n) S q c phi_q =
      ∑ k ∈ K, discrepancy (a k) S q c phi_q := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [discrepancy_zero]
  | @insert k K hk ih =>
    have hfun :
        (fun n => ∑ j ∈ insert k K, a j n) = (fun n => a k n + ∑ j ∈ K, a j n) := by
      ext n
      exact Finset.sum_insert hk
    rw [hfun, discrepancy_add, ih, Finset.sum_insert hk]

/-- Triangle inequality for `discrepancy` under finite sequence decomposition `∑ k ∈ K, a k n`. -/
theorem abs_discrepancy_sum_le {ι : Type*} (K : Finset ι) (a : ι → ℕ → ℝ)
    (S : Finset ℕ) (q c : ℕ) (phi_q : ℝ) :
    |discrepancy (fun n => ∑ k ∈ K, a k n) S q c phi_q| ≤
      ∑ k ∈ K, |discrepancy (a k) S q c phi_q| := by
  rw [discrepancy_sum]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Equidistribution weighted-sum triangle inequality across moduli `q ∈ G` with
nonnegative weights `w q ≥ 0` and decomposition `∑ k ∈ K, a k n`
(Definition 5.13 & Proposition 6.3 / Theorem 6.7 reduction step). -/
theorem weighted_discrepancy_sum_le {ι : Type*} (G : Finset ℕ) (K : Finset ι)
    (w : ℕ → ℝ) (c : ℕ → ℕ) (phi : ℕ → ℝ) (a : ι → ℕ → ℝ) (S : Finset ℕ)
    (hw : ∀ q ∈ G, 0 ≤ w q) :
    ∑ q ∈ G, w q * |discrepancy (fun n => ∑ k ∈ K, a k n) S q (c q) (phi q)| ≤
      ∑ k ∈ K, ∑ q ∈ G, w q * |discrepancy (a k) S q (c q) (phi q)| := by
  calc
    ∑ q ∈ G, w q * |discrepancy (fun n => ∑ k ∈ K, a k n) S q (c q) (phi q)|
        ≤ ∑ q ∈ G, w q * ∑ k ∈ K, |discrepancy (a k) S q (c q) (phi q)| := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact mul_le_mul_of_nonneg_left
            (abs_discrepancy_sum_le K a S q (c q) (phi q)) (hw q hq)
    _ = ∑ q ∈ G, ∑ k ∈ K, w q * |discrepancy (a k) S q (c q) (phi q)| := by
          refine Finset.sum_congr rfl fun q _ => ?_
          exact Finset.mul_sum K _ (w q)
    _ = ∑ k ∈ K, ∑ q ∈ G, w q * |discrepancy (a k) S q (c q) (phi q)| :=
          Finset.sum_comm

/-- Absolute-value form of the weighted modulus sum bound for `0 ≤ w q`. -/
theorem abs_weighted_discrepancy_sum_le {ι : Type*} (G : Finset ℕ) (K : Finset ι)
    (w : ℕ → ℝ) (c : ℕ → ℕ) (phi : ℕ → ℝ) (a : ι → ℕ → ℝ) (S : Finset ℕ)
    (hw : ∀ q ∈ G, 0 ≤ w q) :
    |∑ q ∈ G, w q * discrepancy (fun n => ∑ k ∈ K, a k n) S q (c q) (phi q)| ≤
      ∑ k ∈ K, ∑ q ∈ G, w q * |discrepancy (a k) S q (c q) (phi q)| := by
  calc
    |∑ q ∈ G, w q * discrepancy (fun n => ∑ k ∈ K, a k n) S q (c q) (phi q)|
        ≤ ∑ q ∈ G, |w q * discrepancy (fun n => ∑ k ∈ K, a k n) S q (c q) (phi q)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ G, w q * |discrepancy (fun n => ∑ k ∈ K, a k n) S q (c q) (phi q)| := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [abs_mul, abs_of_nonneg (hw q hq)]
    _ ≤ ∑ k ∈ K, ∑ q ∈ G, w q * |discrepancy (a k) S q (c q) (phi q)| :=
          weighted_discrepancy_sum_le G K w c phi a S hw

/-- Component-wise reduction bound: if each component `a k` satisfies the weighted
equidistribution bound `∑ q ∈ G, w q * |Δ_q(a k)| ≤ E k`, then the decomposed
sequence `∑ k ∈ K, a k` satisfies `∑ q ∈ G, w q * |Δ_q| ≤ ∑ k ∈ K, E k`. -/
theorem weighted_discrepancy_sum_le_of_bounds {ι : Type*} (G : Finset ℕ) (K : Finset ι)
    (w : ℕ → ℝ) (c : ℕ → ℕ) (phi : ℕ → ℝ) (a : ι → ℕ → ℝ) (S : Finset ℕ)
    (E : ι → ℝ) (hw : ∀ q ∈ G, 0 ≤ w q)
    (hE : ∀ k ∈ K, ∑ q ∈ G, w q * |discrepancy (a k) S q (c q) (phi q)| ≤ E k) :
    ∑ q ∈ G, w q * |discrepancy (fun n => ∑ k ∈ K, a k n) S q (c q) (phi q)| ≤
      ∑ k ∈ K, E k :=
  (weighted_discrepancy_sum_le G K w c phi a S hw).trans (Finset.sum_le_sum hE)

end

#print axioms chiP_sum_range_eq_zero
#print axioms chiP_sq_sum_range

end TwinPrimes.H1Record156
