import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Conjugate M2 Bilateral Form `L_{2/3}` on `D_{0.29}`

Formalizes the exact real-algebraic elimination of the `[C_3, C_3]` term in the
M2 bilateral framework on `D_{0.29}` (squarefree integers with all prime factors
`p ≥ n^{0.29}`, hence `Ω(n) ≤ 3`, partitioned into four nonnegative classes
`P`, `C2_bas` (`p₁ ≤ n^{0.42}`), `C2_haut` (`n^{0.42} < p₁ ≤ n^{1/2}`), and `C3`):

- Elementary M2 linear operator: `Ψ = P - 2 C3` (`1 - ∑_{p ≤ n^{1/2}} 1`).
- Low-prime observable: `Σ = C2_bas + 3 C3` (`∑_{p ≤ n^{0.42}} 1`, since all three
  prime factors of `C3 ∈ D_{0.29}` satisfy `p₃ ≤ n^{1 - 2·0.29} = n^{0.42}`).
- Conjugate pair at parameter `λ = 2/3`:
  - `Ψ_+ = Ψ + (2/3) Σ = P + (2/3) C2_bas` (`C3`-free!)
  - `Ψ_- = Ψ - (2/3) Σ = P - (2/3) C2_bas - 4 C3`
- Symmetrized conjugate bilinear form:
  `L_{2/3} = (1/2) ([Ψ_+, Ψ_-] + [Ψ_-, Ψ_+]) = [Ψ, Ψ] - (4/9) [Σ, Σ]`
  satisfies `L_{2/3} ≤ N` with **identically zero `[C3, C3]` coefficient** (and zero
  dependence on `C2_haut`), and `λ = 2/3` is the unique positive parameter canceling
  the `[C3, C3]` coefficient `4 - 9 λ²`.

Scope: pure real algebraic identities and inequalities; zero analytic hypotheses,
`0 sorry`, `0 native_decide`, standard axioms only.

@domain ParityBarriers
@role reduction
@status verified
@requires Mathlib.Data.Real.Basic, Mathlib.Tactic.Linarith, Mathlib.Tactic.Ring, Mathlib.Tactic.NormNum
@provides m2Psi, lowSigma, psiPlus, psiMinus, conjugateFormPointwise, conjugateFormBilateral, psiPlus_eq, psiMinus_eq, conjugate_c3c3_vanishes_iff, conjugate_L23_pointwise_identity, conjugate_L23_pointwise_le_N, conjugate_L23_self_le_sq, conjugate_L23_bilateral_identity, conjugate_L23_bilateral_le_N, bilateral_five_ninths_S2_le_N
@combines-with TwinPrimes.ParityBarriers.ParityObstruction, TwinPrimes.ParityBarriers.MobiusDegreeObstruction
-/

namespace TwinPrimes.ParityBarriers.ConjugateBilateral

/-- M2 linear operator `Ψ = P - 2 C3` on `D_{0.29}` (independent of `C2_bas`, `C2_haut`). -/
def m2Psi (P _C2_bas _C2_haut C3 : ℝ) : ℝ :=
  P - 2 * C3

/-- Low-prime divisor count `Σ = C2_bas + 3 C3` (`p ≤ n^{0.42}`) on `D_{0.29}`. -/
def lowSigma (_P C2_bas _C2_haut C3 : ℝ) : ℝ :=
  C2_bas + 3 * C3

/-- Upper conjugate operator `Ψ_+ = Ψ + (2/3) Σ = P + (2/3) C2_bas` (`C3`-free). -/
noncomputable def psiPlus (P C2_bas C2_haut C3 : ℝ) : ℝ :=
  m2Psi P C2_bas C2_haut C3 + (2 / 3 : ℝ) * lowSigma P C2_bas C2_haut C3

/-- Lower conjugate operator `Ψ_- = Ψ - (2/3) Σ = P - (2/3) C2_bas - 4 C3`. -/
noncomputable def psiMinus (P C2_bas C2_haut C3 : ℝ) : ℝ :=
  m2Psi P C2_bas C2_haut C3 - (2 / 3 : ℝ) * lowSigma P C2_bas C2_haut C3

/-- Symmetrized conjugate bilinear form `L_{2/3}` evaluated pointwise on two 4-tuples
`(P, C2_bas, C2_haut, C3)` and `(P', C2_bas', C2_haut', C3')`. -/
noncomputable def conjugateFormPointwise (P C2_bas C2_haut C3 P' C2_bas' C2_haut' C3' : ℝ) : ℝ :=
  (psiPlus P C2_bas C2_haut C3 * psiMinus P' C2_bas' C2_haut' C3'
   + psiMinus P C2_bas C2_haut C3 * psiPlus P' C2_bas' C2_haut' C3') / 2

/-- Summed correlation form `L_{2/3} = [Ψ, Ψ] - (4/9) [Σ, Σ]` on bilateral correlations. -/
noncomputable def conjugateFormBilateral (N C2bC2b PC3 C3P C2bC3 C3C2b C3C3 : ℝ) : ℝ :=
  (N - 2 * PC3 - 2 * C3P + 4 * C3C3)
  - (4 / 9 : ℝ) * (C2bC2b + 3 * C2bC3 + 3 * C3C2b + 9 * C3C3)

/-! ### Exact cancellation of `C3` in `Ψ_+` and uniqueness of `λ = 2/3` -/

theorem psiPlus_eq (P C2_bas C2_haut C3 : ℝ) :
    psiPlus P C2_bas C2_haut C3 = P + (2 / 3 : ℝ) * C2_bas := by
  unfold psiPlus m2Psi lowSigma
  ring

theorem psiMinus_eq (P C2_bas C2_haut C3 : ℝ) :
    psiMinus P C2_bas C2_haut C3 = P - (2 / 3 : ℝ) * C2_bas - 4 * C3 := by
  unfold psiMinus m2Psi lowSigma
  ring

/-- In the one-parameter family `[Ψ, Ψ] - λ² [Σ, Σ]`, the `[C3, C3]` coefficient is
`4 - 9 λ²`, which vanishes if and only if `λ = 2/3` or `λ = -2/3`. -/
theorem conjugate_c3c3_vanishes_iff (lam : ℝ) :
    4 - 9 * lam ^ 2 = 0 ↔ lam = 2 / 3 ∨ lam = -(2 / 3) := by
  constructor
  · intro h
    have hfac : (2 - 3 * lam) * (2 + 3 * lam) = 4 - 9 * lam ^ 2 := by ring
    rw [← hfac] at h
    rcases mul_eq_zero.mp h with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-! ### Pointwise conjugate bilinear form `L_{2/3}` -/

/-- Exact pointwise expansion of `L_{2/3}`: equals `[Ψ, Ψ] - (4/9) [Σ, Σ]` and has
identically zero `C3 * C3'` term and zero `C2_haut` dependence. -/
theorem conjugate_L23_pointwise_identity
    (P C2_bas C2_haut C3 P' C2_bas' C2_haut' C3' : ℝ) :
    conjugateFormPointwise P C2_bas C2_haut C3 P' C2_bas' C2_haut' C3' =
      P * P' - (4 / 9 : ℝ) * (C2_bas * C2_bas')
      - 2 * (P * C3' + C3 * P')
      - (4 / 3 : ℝ) * (C2_bas * C3' + C3 * C2_bas') := by
  unfold conjugateFormPointwise psiPlus psiMinus m2Psi lowSigma
  ring

/-- Pointwise inequality `L_{2/3} ≤ N` (where `N = P * P'`) for any nonnegative
real weights `P, C2_bas, C2_haut, C3, P', C2_bas', C2_haut', C3' ≥ 0`, with zero
`[C3, C3]` term. -/
theorem conjugate_L23_pointwise_le_N
    {P C2_bas C2_haut C3 P' C2_bas' C2_haut' C3' : ℝ}
    (hP : 0 ≤ P) (hC2b : 0 ≤ C2_bas) (_hC2h : 0 ≤ C2_haut) (hC3 : 0 ≤ C3)
    (hP' : 0 ≤ P') (hC2b' : 0 ≤ C2_bas') (_hC2h' : 0 ≤ C2_haut') (hC3' : 0 ≤ C3') :
    conjugateFormPointwise P C2_bas C2_haut C3 P' C2_bas' C2_haut' C3' ≤ P * P' := by
  rw [conjugate_L23_pointwise_identity]
  have h1 : 0 ≤ C2_bas * C2_bas' := mul_nonneg hC2b hC2b'
  have h2 : 0 ≤ P * C3' := mul_nonneg hP hC3'
  have h3 : 0 ≤ C3 * P' := mul_nonneg hC3 hP'
  have h4 : 0 ≤ C2_bas * C3' := mul_nonneg hC2b hC3'
  have h5 : 0 ≤ C3 * C2_bas' := mul_nonneg hC3 hC2b'
  linarith

/-- Self-paired specialization on a single nonnegative tuple `(P, C2_bas, C2_haut, C3) ∈ ℝ_{≥ 0}^4`:
`L_{2/3} ≤ P²` with zero `C3²` term. -/
theorem conjugate_L23_self_le_sq
    {P C2_bas C2_haut C3 : ℝ}
    (hP : 0 ≤ P) (hC2b : 0 ≤ C2_bas) (hC2h : 0 ≤ C2_haut) (hC3 : 0 ≤ C3) :
    conjugateFormPointwise P C2_bas C2_haut C3 P C2_bas C2_haut C3 ≤ P ^ 2 := by
  have h := conjugate_L23_pointwise_le_N hP hC2b hC2h hC3 hP hC2b hC2h hC3
  have hsq : P * P = P ^ 2 := (sq P).symm
  linarith

/-! ### Summed bilateral correlation form `L_{2/3} ≤ N` -/

/-- Exact correlation-level identity: `L_{2/3} = [Ψ, Ψ] - (4/9) [Σ, Σ]` cancels
`4 C3C3 - (4/9) * (9 C3C3) = 0` identically (zero `[C3, C3]` term!). -/
theorem conjugate_L23_bilateral_identity (N C2bC2b PC3 C3P C2bC3 C3C2b C3C3 : ℝ) :
    conjugateFormBilateral N C2bC2b PC3 C3P C2bC3 C3C2b C3C3 =
      N - (4 / 9 : ℝ) * C2bC2b - 2 * (PC3 + C3P) - (4 / 3 : ℝ) * (C2bC3 + C3C2b) := by
  unfold conjugateFormBilateral
  ring

/-- **Bilateral conjugate bound (`L_{2/3} ≤ N`, zero `[C3, C3]` term)**:
for all nonnegative correlation entries `C2bC2b, PC3, C3P, C2bC3, C3C2b ≥ 0`
(and *arbitrary* `C3C3 : ℝ`, since its coefficient is identically `0`),
`L_{2/3} ≤ N`. -/
theorem conjugate_L23_bilateral_le_N
    (N C2bC2b PC3 C3P C2bC3 C3C2b C3C3 : ℝ)
    (hC2bC2b : 0 ≤ C2bC2b) (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2bC3 : 0 ≤ C2bC3) (hC3C2b : 0 ≤ C3C2b) :
    conjugateFormBilateral N C2bC2b PC3 C3P C2bC3 C3C2b C3C3 ≤ N := by
  rw [conjugate_L23_bilateral_identity]
  linarith

/-- **Five-ninths `S2` lower bound (`N ≥ (5/9) S2 - (S1 - S0)`, zero `[C3, C3]` and zero `S2_bas`)**:
on `D_{0.29}` where `ν ∈ {0, 1, 3}`, `9 (S1 - S0 + N) - 5 S2 = 4 C2C2 + 18 (PC3 + C3P) + 12 (C2C3 + C3C2) ≥ 0`.
Any twin-free model (`N = 0`) matching `(S0, S1)` obeys `S2 ≤ (9/5)(S1 - S0)`. -/
theorem bilateral_five_ninths_S2_le_N
    (N PC2 C2P C2C2 PC3 C3P C2C3 C3C2 C3C3 : ℝ)
    (hC2C2 : 0 ≤ C2C2) (hPC3 : 0 ≤ PC3) (hC3P : 0 ≤ C3P)
    (hC2C3 : 0 ≤ C2C3) (hC3C2 : 0 ≤ C3C2) :
    let S0 := N + PC2 + C2P + C2C2 + PC3 + C3P + C2C3 + C3C2 + C3C3
    let S1 := PC2 + C2P + 2 * C2C2 + 3 * PC3 + 3 * C3P + 4 * C2C3 + 4 * C3C2 + 6 * C3C3
    let S2 := C2C2 + 3 * C2C3 + 3 * C3C2 + 9 * C3C3
    (5 / 9 : ℝ) * S2 - (S1 - S0) ≤ N := by
  dsimp only
  linarith

#print axioms psiPlus_eq
#print axioms psiMinus_eq
#print axioms conjugate_c3c3_vanishes_iff
#print axioms conjugate_L23_pointwise_identity
#print axioms conjugate_L23_pointwise_le_N
#print axioms conjugate_L23_self_le_sq
#print axioms conjugate_L23_bilateral_identity
#print axioms conjugate_L23_bilateral_le_N
#print axioms bilateral_five_ninths_S2_le_N

end TwinPrimes.ParityBarriers.ConjugateBilateral
