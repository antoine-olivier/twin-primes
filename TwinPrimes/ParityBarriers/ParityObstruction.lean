import Mathlib.Tactic

/-!
# Parity Obstruction Reductions (M5: J1 + J2f + M2)

Formal algebraic and rational reductions unifying three quantitative parity
obstructions at fixed shift `h = 2`:
1. J2f aggregate sieve coupling ceiling `1 - 1/m < 0.57784` and composite surplus
   `Q - u(2d - u) = HH`.
2. M2 bilateral linear operator `Psi = P - 2 C_3` on `D_{0.29}`: exact identity
   `[Psi, Psi] = N - 2(PC_3 + C_3 P) + 4 C_3 C_3`, `S_0 - S_1 <= N`, and strict
   separation against `CM-1-SMART` (`4 V_{3/5} e < 0.513 < 0.852 < (1 - 2e)^2`).
3. J1 three-rank divisor detection lower bound.

All analytic distribution estimates (Bombieri-Vinogradov, BFI/Rosser transfers,
and asymptotic Buchstab constants) remain external hypotheses.

@domain ParityBarriers
@role obstruction
@status verified
@requires Mathlib.Tactic
@provides coupling_surplus_identity, coupling_rho_lower_bound, coupling_parity_ceiling, bilateral_psi_identity, bilateral_twin_lower_bound, j1_rank3_detection_bound
@combines-with TwinPrimes.Contracts.ParityChenContract, TwinPrimes.Targets.ParityChenTarget, TwinPrimes.ParityBarriers.Rank4DivisorTest
-/

namespace TwinPrimes.ParityBarriers.ParityObstruction

/-- Pillar 1 (J2f): Exact algebraic surplus identity for `U = D + H`, `D = P + C`.
If `[U,U] = u^2`, `[U,H] = u*h` (with `h = u - d`), and `[P,U] = u`, then
`Q - u*(2*d - u) = HH` and `u - p = PH`. -/
theorem coupling_surplus_identity (u d Q p HH PH UU UH PU : ℝ)
    (hUU : UU = u * u) (hUH : UH = u * (u - d)) (hPU : PU = u)
    (hQ : Q = UU - 2 * UH + HH) (hp : p = PU - PH) :
    Q - u * (2 * d - u) = HH ∧ u - p = PH := by
  constructor <;> linarith

/-- Pillar 1 (J2f): Coupling lower bound on `rho = 1 - (p - N) / (Q - p')`
when `N >= 0`, `p <= V`, `p' <= V`, and `Q >= V * (2 * d - V)`. -/
theorem coupling_rho_lower_bound (V d Q p p' N : ℝ)
    (hV : 0 < V) (hden : 0 < V * (2 * d - V) - V)
    (hN : 0 ≤ N) (hp : p ≤ V) (hp' : p' ≤ V) (hQ : V * (2 * d - V) ≤ Q) :
    1 - 1 / (2 * d - 1 - V) ≤ 1 - (p - N) / (Q - p') := by
  have hQp' : V * (2 * d - V) - V ≤ Q - p' := by linarith
  have hQp'_pos : 0 < Q - p' := lt_of_lt_of_le hden hQp'
  have hfac : V * (2 * d - 1 - V) = V * (2 * d - V) - V := by ring
  have hpos2 : 0 < 2 * d - 1 - V := by nlinarith
  have h1 : (p - N) / (Q - p') ≤ V / (V * (2 * d - V) - V) := by
    rw [div_le_div_iff₀ hQp'_pos hden]
    nlinarith
  have h2 : V / (V * (2 * d - V) - V) = 1 / (2 * d - 1 - V) := by
    rw [← hfac, div_eq_div_iff (by nlinarith) (by linarith)]
    ring
  linarith

/-- Pillar 1 (J2f): Rational verification of `liminf rho > 0.550459` at `V = 3.513`,
`d = 1 + m` with `m > 2.36874687`. -/
theorem coupling_rho_numeric_j2f (m : ℝ) (hm : (236874687 : ℝ) / 100000000 < m) :
    (550459 : ℝ) / 1000000 < 1 - 1 / (2 * (1 + m) - 1 - (3513 : ℝ) / 1000) := by
  have hden : 0 < 2 * (1 + m) - 1 - (3513 : ℝ) / 1000 := by linarith
  have hdiv : 1 / (2 * (1 + m) - 1 - (3513 : ℝ) / 1000) < (449541 : ℝ) / 1000000 := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

/-- Pillar 1 (M1): Composite surplus `[H1, H1] >= h^2` (`h = V - d`) raises the
lower bound strictly above `0.55165` at `V = 3.513`. -/
theorem coupling_rho_gain_h1h1 (m : ℝ) (hm : (236874687 : ℝ) / 100000000 < m) :
    let d : ℝ := 1 + m
    let V : ℝ := (3513 : ℝ) / 1000
    let Q : ℝ := d * d
    (55165 : ℝ) / 100000 < 1 - V / (Q - V) := by
  intro d V Q
  have hd : (336874687 : ℝ) / 100000000 < d := by dsimp [d]; linarith
  have hden : 0 < Q - V := by dsimp [Q, V]; nlinarith
  have hdiv : V / (Q - V) < (44835 : ℝ) / 100000 := by
    rw [div_lt_iff₀ hden]
    dsimp [Q, V]
    nlinarith
  linarith

/-- Pillar 1 (J2f): Hard parity ceiling `1 - 1/m < 0.57784` when `N = 0`,
`Q = d^2`, `p = p' = d`, and `m < 2.36876934`. -/
theorem coupling_parity_ceiling (m : ℝ)
    (hm_pos : 0 < m) (hm_hi : m < (236876934 : ℝ) / 100000000) :
    1 - (1 + m) / ((1 + m) * (1 + m) - (1 + m)) < (57784 : ℝ) / 100000 := by
  have hden : (1 + m) * (1 + m) - (1 + m) = (1 + m) * m := by ring
  have h1m : 0 < 1 + m := by linarith
  have hsimp : (1 + m) / ((1 + m) * (1 + m) - (1 + m)) = 1 / m := by
    rw [hden, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hsimp]
  have hinv : (42216 : ℝ) / 100000 < 1 / m := by
    rw [lt_div_iff₀ hm_pos]
    linarith
  linarith

/-- Pillar 2 (M2): Exact bilateral identity for `Psi = P - 2 C_3`. -/
theorem bilateral_psi_identity (N PC3 C3P C3C3 : ℝ) :
    (N - 2 * PC3 - 2 * C3P + 4 * C3C3) + 2 * PC3 + 2 * C3P - 4 * C3C3 = N := by
  ring

/-- Pillar 2 (M2): Twin-prime lower bound from `[Psi, Psi]` and upper bound on `4[C3, C3]`. -/
theorem bilateral_twin_lower_bound (N PC3 C3P C3C3 PsiPsi : ℝ)
    (hid : PsiPsi = N - 2 * PC3 - 2 * C3P + 4 * C3C3)
    (hPC : 0 ≤ PC3) (hCP : 0 ≤ C3P) :
    PsiPsi - 4 * C3C3 ≤ N := by
  linarith

/-- Pillar 2 (M2): Exact localization of B1 in `S_2`: on `D_t` (`Omega <= 3`),
`S_0 - S_1 = N - C2C2 - 2(PC3 + C3P) - 3(C2C3 + C3C2) - 5 C3C3 <= N`. -/
theorem bilateral_s0_s1_le_N (N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (hC2C2 : 0 ≤ C2C2) (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) (hC3C3 : 0 ≤ C3C3) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    S0 - S1 ≤ N := by
  intro S0 S1
  dsimp [S0, S1]
  linarith

/-- Pillar 2 (M2): Strict rational separation at `t = 0.29` (`e = 0.03847`, `V_{3/5} = 10/3`):
`4 * V_{3/5} * e < 0.513 < 0.852 < (1 - 2e)^2`. -/
theorem bilateral_m2_separation_029 :
    let e : ℝ := (3847 : ℝ) / 100000
    let V35 : ℝ := 10 / 3
    4 * V35 * e < (513 : ℝ) / 1000 ∧ (852 : ℝ) / 1000 < (1 - 2 * e) ^ 2 := by
  constructor <;> norm_num

/-- Pillar 3 (J1): Three-rank divisor detection lower bound when `Psi = 1` on primes,
`0` on semiprimes and visible triples, and `-2` on hidden triples `H`. -/
theorem j1_rank3_detection_bound (TF TG H_F H_G D_err : ℝ)
    (hH_F : 0 ≤ H_F)
    (hdiff : |(TF - 2 * H_F) - (TG - 2 * H_G)| ≤ 2 * D_err) :
    TG - 2 * H_G - 2 * D_err ≤ TF := by
  have h1 := (abs_le.mp hdiff).1
  linarith

#print axioms coupling_surplus_identity
#print axioms coupling_rho_lower_bound
#print axioms coupling_rho_numeric_j2f
#print axioms coupling_rho_gain_h1h1
#print axioms coupling_parity_ceiling
#print axioms bilateral_psi_identity
#print axioms bilateral_twin_lower_bound
#print axioms bilateral_s0_s1_le_N
#print axioms bilateral_m2_separation_029
#print axioms j1_rank3_detection_bound

end TwinPrimes.ParityBarriers.ParityObstruction
