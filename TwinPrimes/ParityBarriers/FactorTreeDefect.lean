import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# 2-adic Factor Tree Defect and Cramer Cofactor Rigidity

Formalizes the 2-adic factor tree defects `Δ_2^+` and `Δ_2^-` on integers
`n ≡ 1 (mod 4)` and the Cramer cofactor rigidity bound:

1. **Odd prime 2-adic valuations (`v2_succ_ge_one_of_odd_prime`,
   `v2_pred_ge_one_of_odd_prime`, `v2_succ_eq_one_of_mod4_one`)**:
   every odd prime `p` satisfies `1 ≤ v_2(p + 1)` and `1 ≤ v_2(p - 1)`, while
   `n ≡ 1 (mod 4)` forces `v_2(n + 1) = 1`.
2. **Factor tree defect bound and twin characterization (`Delta2Plus`, `Delta2Minus`,
   `tree_defect_le_one_sub_bigOmega`, `twin_iff_zero_tree_defect_mod4`)**:
   defining `Δ_2^+(n) = v_2(n + 1) - ∑_{p ∈ Ω(n)} v_2(p + 1)` and
   `Δ_2^-(m) = v_2(m - 1) - ∑_{p ∈ Ω(m)} v_2(p - 1)`, every `n ≥ 2` with
   `n ≡ 1 (mod 4)` satisfies `Δ_2^+(n) ≤ 1 - Ω(n)` and `Δ_2^-(n + 2) ≤ 1 - Ω(n + 2)`,
   so `Δ_2^+(n) = 0 ∧ Δ_2^-(n + 2) = 0 ↔ n.Prime ∧ (n + 2).Prime`.
3. **Cramer cofactor rigidity (`cramer_cofactor_rigidity`)**:
   cross-multiplying `d₁ p + 2 = e₁ q` and `d₂ p + 2 = e₂ q` with `0 < e₁, e₂`
   and `2 max(e₁, e₂) < p` forces `(e₂ d₁ - e₁ d₂) p = 2(e₁ - e₂)`, hence
   `d₁ = d₂ ∧ e₁ = e₂`.

Scope: pure elementary number theory and integer arithmetic; zero analytic hypotheses,
`0 sorry`, `0 native_decide`, standard axioms only.

@domain ParityBarriers
@role factor-tree-defect-and-rigidity
@status verified
@requires Mathlib.Data.Nat.MaxPowDiv, Mathlib.Data.Nat.Factors, Mathlib.Data.Nat.Prime.Basic, Mathlib.Tactic
@provides Delta2Plus, Delta2Minus, v2_succ_ge_one_of_odd_prime, v2_pred_ge_one_of_odd_prime, v2_succ_eq_one_of_mod4_one, tree_defect_le_one_sub_bigOmega, twin_iff_zero_tree_defect_mod4, cramer_cofactor_rigidity
@combines-with TwinPrimes.ParityBarriers.CarrySquare, TwinPrimes.ParityBarriers.SignedTrees
-/

namespace TwinPrimes.ParityBarriers.FactorTreeDefect

/-- 2-adic factor tree defect for `n + 1`:
`Δ_2^+(n) = v_2(n + 1) - ∑_{p ∈ primeFactorsList(n)} v_2(p + 1)`. -/
def Delta2Plus (n : ℕ) : ℤ :=
  (padicValNat 2 (n + 1) : ℤ) -
    (n.primeFactorsList.map (fun p => (padicValNat 2 (p + 1) : ℤ))).sum

/-- 2-adic factor tree defect for `n - 1`:
`Δ_2^-(n) = v_2(n - 1) - ∑_{p ∈ primeFactorsList(n)} v_2(p - 1)`. -/
def Delta2Minus (n : ℕ) : ℤ :=
  (padicValNat 2 (n - 1) : ℤ) -
    (n.primeFactorsList.map (fun p => (padicValNat 2 (p - 1) : ℤ))).sum

/-- Every odd prime `p` satisfies `1 ≤ v_2(p + 1)`. -/
theorem v2_succ_ge_one_of_odd_prime {p : ℕ} (_hp : p.Prime) (hodd : p % 2 = 1) :
    1 ≤ padicValNat 2 (p + 1) := by
  rw [← Nat.pow_dvd_iff_le_padicValNat (by norm_num) (by omega), pow_one]
  exact ⟨(p + 1) / 2, by omega⟩

/-- Every odd prime `p` satisfies `1 ≤ v_2(p - 1)`. -/
theorem v2_pred_ge_one_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) :
    1 ≤ padicValNat 2 (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  rw [← Nat.pow_dvd_iff_le_padicValNat (by norm_num) (by omega), pow_one]
  exact ⟨(p - 1) / 2, by omega⟩

/-- Every integer `n ≡ 1 (mod 4)` satisfies `v_2(n + 1) = 1`. -/
theorem v2_succ_eq_one_of_mod4_one {n : ℕ} (hn : n % 4 = 1) :
    padicValNat 2 (n + 1) = 1 := by
  apply le_antisymm
  · by_contra hgt
    have h2 : 2 ≤ padicValNat 2 (n + 1) := by omega
    have hdvd : 2 ^ 2 ∣ n + 1 :=
      (Nat.pow_dvd_iff_le_padicValNat (by norm_num) (by omega)).mpr h2
    rcases hdvd with ⟨k, hk⟩
    omega
  · rw [← Nat.pow_dvd_iff_le_padicValNat (by norm_num) (by omega), pow_one]
    exact ⟨(n + 1) / 2, by omega⟩

private lemma length_le_sum_map {L : List ℕ} {f : ℕ → ℤ}
    (hf : ∀ p ∈ L, (1 : ℤ) ≤ f p) :
    (L.length : ℤ) ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have hp := hf p (by simp)
    have hps := ih (fun q hq => hf q (by simp [hq]))
    linarith

private lemma prime_of_primeFactorsList_length_le_one {m : ℕ}
    (hm : 2 ≤ m) (hlen : m.primeFactorsList.length ≤ 1) : m.Prime := by
  rcases hL : m.primeFactorsList with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hL, List.prod_nil] at hprod
    omega
  · have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
    have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [hL, List.prod_singleton] at hprod
    rwa [← hprod]
  · rw [hL] at hlen
    simp at hlen

/-- For `n ≡ 1 (mod 4)` (`n ≥ 2`), both 2-adic factor tree defects are bounded above
by `1 - Ω(·)`: `Δ_2^+(n) ≤ 1 - Ω(n)` and `Δ_2^-(n + 2) ≤ 1 - Ω(n + 2)`. -/
theorem tree_defect_le_one_sub_bigOmega {n : ℕ} (hn4 : n % 4 = 1) (_hn2 : 2 ≤ n) :
    Delta2Plus n ≤ 1 - (n.primeFactorsList.length : ℤ) ∧
    Delta2Minus (n + 2) ≤ 1 - ((n + 2).primeFactorsList.length : ℤ) := by
  have hv2 : padicValNat 2 (n + 1) = 1 := v2_succ_eq_one_of_mod4_one hn4
  constructor
  · unfold Delta2Plus
    have hsum : (n.primeFactorsList.length : ℤ) ≤
        (n.primeFactorsList.map (fun p => (padicValNat 2 (p + 1) : ℤ))).sum := by
      refine length_le_sum_map fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactorsList hp
      have hodd : p % 2 = 1 := by
        by_contra hne
        have h2p : 2 ∣ p := ⟨p / 2, by omega⟩
        have h2n : 2 ∣ n := dvd_trans h2p hdvd
        rcases h2n with ⟨k, hk⟩
        omega
      exact_mod_cast v2_succ_ge_one_of_odd_prime hprime hodd
    rw [hv2, Nat.cast_one]
    linarith
  · unfold Delta2Minus
    have hsub : n + 2 - 1 = n + 1 := by omega
    have hsum : ((n + 2).primeFactorsList.length : ℤ) ≤
        ((n + 2).primeFactorsList.map (fun p => (padicValNat 2 (p - 1) : ℤ))).sum := by
      refine length_le_sum_map fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
      have hdvd : p ∣ n + 2 := Nat.dvd_of_mem_primeFactorsList hp
      have hodd : p % 2 = 1 := by
        by_contra hne
        have h2p : 2 ∣ p := ⟨p / 2, by omega⟩
        have h2n : 2 ∣ n + 2 := dvd_trans h2p hdvd
        rcases h2n with ⟨k, hk⟩
        omega
      exact_mod_cast v2_pred_ge_one_of_odd_prime hprime hodd
    rw [hsub, hv2, Nat.cast_one]
    linarith

/-- For `n ≡ 1 (mod 4)` (`n ≥ 2`), `(n, n + 2)` is a twin prime pair if and only if
both 2-adic factor tree defects vanish: `Δ_2^+(n) = 0 ∧ Δ_2^-(n + 2) = 0`. -/
theorem twin_iff_zero_tree_defect_mod4 {n : ℕ} (hn4 : n % 4 = 1) (hn2 : 2 ≤ n) :
    Delta2Plus n = 0 ∧ Delta2Minus (n + 2) = 0 ↔ n.Prime ∧ (n + 2).Prime := by
  constructor
  · rintro ⟨hplus, hminus⟩
    obtain ⟨hb1, hb2⟩ := tree_defect_le_one_sub_bigOmega hn4 hn2
    have hlen1 : n.primeFactorsList.length ≤ 1 := by omega
    have hlen2 : (n + 2).primeFactorsList.length ≤ 1 := by omega
    exact ⟨prime_of_primeFactorsList_length_le_one hn2 hlen1,
           prime_of_primeFactorsList_length_le_one (by omega) hlen2⟩
  · rintro ⟨hp, hq⟩
    constructor
    · unfold Delta2Plus
      rw [Nat.primeFactorsList_prime hp]
      simp
    · unfold Delta2Minus
      rw [Nat.primeFactorsList_prime hq]
      simp

/-- Cramer cofactor rigidity: if `d₁ p + 2 = e₁ q` and `d₂ p + 2 = e₂ q` in `ℕ`
with `0 < e₁, e₂` and `2 max(e₁, e₂) < p`, then `(e₂ d₁ - e₁ d₂) p = 2(e₁ - e₂)`
forces `d₁ = d₂` and `e₁ = e₂`. -/
theorem cramer_cofactor_rigidity
    {d₁ d₂ e₁ e₂ p q : ℕ}
    (h1 : d₁ * p + 2 = e₁ * q)
    (h2 : d₂ * p + 2 = e₂ * q)
    (_hcop1 : Nat.Coprime d₁ e₁)
    (_hcop2 : Nat.Coprime d₂ e₂)
    (he1 : 0 < e₁) (he2 : 0 < e₂)
    (hp : 2 * max e₁ e₂ < p) :
    d₁ = d₂ ∧ e₁ = e₂ := by
  have hz1 : (d₁ : ℤ) * p + 2 = e₁ * q := by exact_mod_cast h1
  have hz2 : (d₂ : ℤ) * p + 2 = e₂ * q := by exact_mod_cast h2
  have hcross : ((e₂ : ℤ) * d₁ - (e₁ : ℤ) * d₂) * p = 2 * ((e₁ : ℤ) - e₂) := by
    have hq : (e₂ : ℤ) * (d₁ * p + 2) = e₁ * (d₂ * p + 2) := by
      rw [hz1, hz2]
      ring
    linarith
  have hk0 : (e₂ : ℤ) * d₁ - (e₁ : ℤ) * d₂ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((e₂ : ℤ) * d₁ - (e₁ : ℤ) * d₂) * p ≤ -1 * p := by nlinarith
      rw [hcross] at hle
      omega
    · have hge : 1 * p ≤ ((e₂ : ℤ) * d₁ - (e₁ : ℤ) * d₂) * p := by nlinarith
      rw [hcross] at hge
      omega
  have he_eq_z : (e₁ : ℤ) = e₂ := by
    rw [hk0, zero_mul] at hcross
    omega
  have he_eq : e₁ = e₂ := by exact_mod_cast he_eq_z
  have hd_eq_z : (d₁ : ℤ) = d₂ := by
    rw [he_eq_z] at hk0
    nlinarith
  exact ⟨by exact_mod_cast hd_eq_z, he_eq⟩

#print axioms v2_succ_ge_one_of_odd_prime
#print axioms v2_pred_ge_one_of_odd_prime
#print axioms v2_succ_eq_one_of_mod4_one
#print axioms tree_defect_le_one_sub_bigOmega
#print axioms twin_iff_zero_tree_defect_mod4
#print axioms cramer_cofactor_rigidity

end TwinPrimes.ParityBarriers.FactorTreeDefect
