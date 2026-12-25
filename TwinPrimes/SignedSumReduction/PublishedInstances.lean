import TwinPrimes.SignedSumReduction.SignedSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Instances publiées du théorème central (Wu 2004, Lichtman 2025)

Les bornes de logarithmes (L(u) ≥ …) sont PROUVÉES ici (séries de Mathlib + `norm_num`).
Seule l'intégrale I₃(u) (dilogarithmique, sans forme close dans Mathlib) reste une hypothèse
numérique nommée `hI3num` (vérifiée numériquement en haute précision externe).

@domain SignedSumReduction
@role published-sp-reduction-instances
@status conditional
@requires SignedSum
@provides log_ratio_lb, log3_lb, log_67_25_lb, log_68_25_lb, log2_ub, twin_primes_of_Wu_Sp_bound, twin_primes_of_Lichtman_Sp_bound
@combines-with Lambda2, Definition, SignedSum
-/

namespace TwinSp

/-- Série de log((1+x)/(1-x)) tronquée : minorant (termes ≥ 0). -/
lemma log_ratio_lb (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, 2 * (1 / (2 * (k : ℝ) + 1)) * x ^ (2 * k + 1)
      ≤ Real.log ((1 + x) / (1 - x)) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hx1⟩)
  rw [← Real.log_div (by linarith) (by linarith)] at h
  exact sum_le_hasSum (Finset.range n) (fun i _ => by positivity) h

lemma log3_lb : (1098612 / 1000000 : ℝ) ≤ Real.log 3 := by
  have h := log_ratio_lb (1 / 2) (by norm_num) (by norm_num) 10
  have e : ((1 + 1 / 2 : ℝ) / (1 - 1 / 2)) = 3 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma log_67_25_lb : (9858167 / 10000000 : ℝ) ≤ Real.log (67 / 25) := by
  have h := log_ratio_lb (21 / 46) (by norm_num) (by norm_num) 10
  have e : ((1 + 21 / 46 : ℝ) / (1 - 21 / 46)) = 67 / 25 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma log_68_25_lb : (1000631 / 1000000 : ℝ) ≤ Real.log (68 / 25) := by
  have h := log_ratio_lb (43 / 93) (by norm_num) (by norm_num) 10
  have e : ((1 + 43 / 93 : ℝ) / (1 - 43 / 93)) = 68 / 25 := by norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith

lemma log2_ub : Real.log 2 ≤ 6931471808 / 10000000000 := by
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

/-- **Instance Wu 2004 (Lemme 7, κ = 7/2), u = 3,84, δ = 0,066.**
Hypothèses : H1 (BFI), H2 (Pascadi), H3 (Wu), H4 (borne S_p, OUVERTE), numérique `hI3num`. -/
theorem twin_primes_of_Wu_Sp_bound
    (K : ℝ) (hK : 0 < K)
    (hBFI : HBFI K) (hPasc : HPasc K (96 / 25)) (hC3 : HC3 K (96 / 25) (7 / 2))
    (hSp : HSp K (96 / 25) (33 / 500))
    (hI3num : I3 (96 / 25) ≤ 11151 / 100000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_hypotheses K hK (96 / 25) (7 / 2) (33 / 500) (11151 / 100000)
    (by norm_num) (by norm_num) hBFI hPasc hC3 hSp (by norm_num) hI3num ?_
  have h1 := log3_lb
  have h2 := log_67_25_lb
  have h3 := log2_ub
  unfold Lbound
  have e : (2 * (96 / 25 : ℝ) - 5) = 67 / 25 := by norm_num
  rw [e]
  linarith

/-- **Instance Lichtman (Prop 6.3, arXiv:2109.02851, κ = 3,36448), u = 3,86, δ = 0,0972.**
(Le seuil exact est 0,0972342 ; l'arrondi supérieur 0,097235 n'est pas certifié par Lean.) -/
theorem twin_primes_of_Lichtman_Sp_bound
    (K : ℝ) (hK : 0 < K)
    (hBFI : HBFI K) (hPasc : HPasc K (193 / 50)) (hC3 : HC3 K (193 / 50) (10514 / 3125))
    (hSp : HSp K (193 / 50) (243 / 2500))
    (hI3num : I3 (193 / 50) ≤ 1158217 / 10000000) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ (p + 2).Prime := by
  refine twin_primes_of_hypotheses K hK (193 / 50) (10514 / 3125) (243 / 2500)
    (1158217 / 10000000) (by norm_num) (by norm_num) hBFI hPasc hC3 hSp (by norm_num)
    hI3num ?_
  have h1 := log3_lb
  have h2 := log_68_25_lb
  have h3 := log2_ub
  unfold Lbound
  have e : (2 * (193 / 50 : ℝ) - 5) = 68 / 25 := by norm_num
  rw [e]
  linarith

end TwinSp

#print axioms TwinSp.twin_primes_of_Wu_Sp_bound
#print axioms TwinSp.twin_primes_of_Lichtman_Sp_bound
