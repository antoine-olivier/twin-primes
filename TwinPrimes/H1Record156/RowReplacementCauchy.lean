import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Row-Replacement Cauchy–Schwarz, Weighted Shell Bounds, Abel Summation, and Price Splitting

Formalizes the exact Cauchy–Schwarz, completion-of-the-square, and Abel shell-summation
inequalities of Sections 9 and 11 of Jihao Liu (`liuxiv:2612.0029v6`):

1. **Weighted AM-GM / completion of the square (Proposition 9.11 core)**:
   - `two_mul_ge_neg_weighted_sq`: `-(w * a^2) - b^2 / w ≤ 2 * a * b` for `0 < w`.
   - `prop_9_11_algebraic`: `-(wstar * normXiSq) - (1 / wstar) * ∑ α ∈ S, d α * normZSq α ≤ 2 * ∑ α ∈ S, M α`
     from the Cauchy–Schwarz bound `|∑ α ∈ S, M α| ≤ √(∑ α ∈ S, d α * normZSq α) * √normXiSq`.
   - `prop_9_11_disjoint_shells`: derives the same conclusion from per-shell Cauchy bounds and
     disjointness `∑ α ∈ S, normXi α ≤ normXiSq`.
2. **Weighted shell Cauchy–Schwarz across rows `S_1..S_81` (Proposition 11.4)**:
   - `prop_11_4`: summing row bounds weighted by `w` with `∑ j, w j = 1 - wstar`.
3. **Abel summation by parts on shells (Definition–Proposition 11.6)**:
   - `varrho`: `if b < N then 1 / q b - 1 / q (b + 1) else 1 / q N`.
   - `varrho_nonneg`: nonnegativity for positive monotone nondecreasing `q` on `[a, N]`.
   - `sum_varrho_Icc` & `abel_shell_telescoping`: exact telescoping identity
     `∑ b ∈ Icc a N, varrho q N b * (∑ k ∈ Icc a b, g k) = ∑ k ∈ Icc a N, (1 / q k) * g k`.
   - `prop_11_6_lower_bound` & `prop_11_6_sqrt_q_bound`: shell quadratic lower bounds.
4. **Price functional and splitting `ϖ̃ = ϖ + d` (Definition–Lemma 11.7 & Corollary 11.8)**:
   - `P_functional`: `cross - qNormSq - varpiNormSq`.
   - `cor_11_8_split` & `cor_11_8_split_expanded`: exact price-splitting identities on `Icc 1 3189`.

@domain H1Record156
@role row-replacement-cauchy-abel-summation
@status proved
@requires none
@provides two_mul_ge_neg_weighted_sq, prop_9_11_algebraic, prop_9_11_disjoint_shells, prop_11_4, varrho, varrho_nonneg, sum_varrho_Icc, abel_shell_telescoping, prop_11_6_lower_bound, prop_11_6_sqrt_q_bound, P_functional, cor_11_8_split, cor_11_8_split_expanded, lem_11_7_P_functional_nonneg_of_prop_11_6
@combines-with none
-/

namespace TwinPrimes.H1Record156

open scoped BigOperators

/-! ## 1. Weighted AM-GM / completion of the square (Proposition 9.11 core) -/

/-- Completion-of-the-square / weighted AM-GM inequality:
for `0 < w`, `-(w * a ^ 2) - b ^ 2 / w ≤ 2 * a * b`. -/
theorem two_mul_ge_neg_weighted_sq (w a b : ℝ) (hw : 0 < w) :
    -(w * a ^ 2) - b ^ 2 / w ≤ 2 * a * b := by
  have hsq : 0 ≤ (w * a + b) ^ 2 / w := div_nonneg (sq_nonneg _) hw.le
  have heq : (w * a + b) ^ 2 / w = 2 * a * b - (-(w * a ^ 2) - b ^ 2 / w) := by
    field_simp [hw.ne']
    ring
  linarith

/-- Symmetric absolute-value form of `two_mul_ge_neg_weighted_sq`:
if `|m| ≤ a * b` and `0 < w`, then `-(w * a ^ 2) - b ^ 2 / w ≤ 2 * m`. -/
theorem two_mul_ge_neg_weighted_sq_abs (w a b m : ℝ) (hw : 0 < w) (hm : |m| ≤ a * b) :
    -(w * a ^ 2) - b ^ 2 / w ≤ 2 * m := by
  have hneg : -(w * (-a) ^ 2) - b ^ 2 / w ≤ 2 * (-a) * b :=
    two_mul_ge_neg_weighted_sq w (-a) b hw
  have hm_ge : -(a * b) ≤ m := (abs_le.mp hm).1
  have hsq : (-a) ^ 2 = a ^ 2 := neg_sq a
  rw [hsq] at hneg
  linarith

/-- Proposition 9.11 (algebraic core):
given `|∑ α ∈ S, M α| ≤ √(∑ α ∈ S, d α * normZSq α) * √normXiSq`,
completion of the square with weight `wstar > 0` yields
`-(wstar * normXiSq) - (1 / wstar) * ∑ α ∈ S, d α * normZSq α ≤ 2 * ∑ α ∈ S, M α`. -/
theorem prop_9_11_algebraic {ι : Type*} (S : Finset ι) (wstar normXiSq : ℝ)
    (M d normZSq : ι → ℝ) (hw : 0 < wstar) (hXi : 0 ≤ normXiSq)
    (hd : ∀ α ∈ S, 0 ≤ d α) (hz : ∀ α ∈ S, 0 ≤ normZSq α)
    (hCS : |∑ α ∈ S, M α| ≤ Real.sqrt (∑ α ∈ S, d α * normZSq α) * Real.sqrt normXiSq) :
    -(wstar * normXiSq) - (1 / wstar) * ∑ α ∈ S, d α * normZSq α ≤ 2 * ∑ α ∈ S, M α := by
  have hsum_nonneg : 0 ≤ ∑ α ∈ S, d α * normZSq α :=
    Finset.sum_nonneg fun α hα => mul_nonneg (hd α hα) (hz α hα)
  have hbound := two_mul_ge_neg_weighted_sq_abs wstar (Real.sqrt normXiSq)
    (Real.sqrt (∑ α ∈ S, d α * normZSq α)) (∑ α ∈ S, M α) hw
    (by rw [mul_comm]; exact hCS)
  rw [Real.sq_sqrt hXi, Real.sq_sqrt hsum_nonneg] at hbound
  have hdiv : (∑ α ∈ S, d α * normZSq α) / wstar =
      (1 / wstar) * ∑ α ∈ S, d α * normZSq α := by ring
  rw [hdiv] at hbound
  exact hbound

/-- Proposition 9.11 (disjoint-shell Cauchy–Schwarz derivation):
deduces the `prop_9_11_algebraic` bound from shell-wise Cauchy bounds
`|M α| ≤ √(d α * normZSq α) * √(normXi α)` and total energy bound
`∑ α ∈ S, normXi α ≤ normXiSq`. -/
theorem prop_9_11_disjoint_shells {ι : Type*} (S : Finset ι) (wstar normXiSq : ℝ)
    (M d normZSq normXi : ι → ℝ) (hw : 0 < wstar)
    (hd : ∀ α ∈ S, 0 ≤ d α) (hz : ∀ α ∈ S, 0 ≤ normZSq α)
    (hXi_nonneg : ∀ α ∈ S, 0 ≤ normXi α)
    (hXi_sum : ∑ α ∈ S, normXi α ≤ normXiSq)
    (hbound : ∀ α ∈ S, |M α| ≤ Real.sqrt (d α * normZSq α) * Real.sqrt (normXi α)) :
    -(wstar * normXiSq) - (1 / wstar) * ∑ α ∈ S, d α * normZSq α ≤ 2 * ∑ α ∈ S, M α := by
  have hXi : 0 ≤ normXiSq :=
    le_trans (Finset.sum_nonneg hXi_nonneg) hXi_sum
  have htri : |∑ α ∈ S, M α| ≤ ∑ α ∈ S, |M α| := Finset.abs_sum_le_sum_abs _ _
  have hsum_abs : ∑ α ∈ S, |M α| ≤
      ∑ α ∈ S, Real.sqrt (d α * normZSq α) * Real.sqrt (normXi α) :=
    Finset.sum_le_sum hbound
  have hcs_sq :
      (∑ α ∈ S, Real.sqrt (d α * normZSq α) * Real.sqrt (normXi α)) ^ 2 ≤
        (∑ α ∈ S, (Real.sqrt (d α * normZSq α)) ^ 2) *
          (∑ α ∈ S, (Real.sqrt (normXi α)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S
      (fun α => Real.sqrt (d α * normZSq α))
      (fun α => Real.sqrt (normXi α))
  have hsq_eq1 :
      ∑ α ∈ S, (Real.sqrt (d α * normZSq α)) ^ 2 = ∑ α ∈ S, d α * normZSq α := by
    refine Finset.sum_congr rfl fun α hα => ?_
    exact Real.sq_sqrt (mul_nonneg (hd α hα) (hz α hα))
  have hsq_eq2 : ∑ α ∈ S, (Real.sqrt (normXi α)) ^ 2 = ∑ α ∈ S, normXi α := by
    refine Finset.sum_congr rfl fun α hα => ?_
    exact Real.sq_sqrt (hXi_nonneg α hα)
  have hsum_d_nonneg : 0 ≤ ∑ α ∈ S, d α * normZSq α :=
    Finset.sum_nonneg fun α hα => mul_nonneg (hd α hα) (hz α hα)
  have hcs_prod :
      (∑ α ∈ S, Real.sqrt (d α * normZSq α) * Real.sqrt (normXi α)) ^ 2 ≤
        (∑ α ∈ S, d α * normZSq α) * normXiSq := by
    rw [hsq_eq1, hsq_eq2] at hcs_sq
    exact le_trans hcs_sq (mul_le_mul_of_nonneg_left hXi_sum hsum_d_nonneg)
  have hcs :
      ∑ α ∈ S, Real.sqrt (d α * normZSq α) * Real.sqrt (normXi α) ≤
        Real.sqrt (∑ α ∈ S, d α * normZSq α) * Real.sqrt normXiSq := by
    rw [← Real.sqrt_mul hsum_d_nonneg]
    exact Real.le_sqrt_of_sq_le hcs_prod
  exact prop_9_11_algebraic S wstar normXiSq M d normZSq hw hXi hd hz
    (le_trans htri (le_trans hsum_abs hcs))

/-! ## 2. Proposition 11.4: weighted shell Cauchy–Schwarz across rows -/

/-- Proposition 11.4 (weighted shell Cauchy–Schwarz across rows `S₁..Sₙ`, e.g. `n = 81`):
if `∑ j, w j = 1 - wstar` with `0 ≤ w j` and each row satisfies
`-(w i) * X - c i * Z i ≤ 2 * α i * M i`, then summing gives
`-(1 - wstar) * X - ∑ i, c i * Z i ≤ 2 * ∑ i, α i * M i`. -/
theorem prop_11_4 {n : ℕ} (wstar X : ℝ) (w α M c Z : Fin n → ℝ)
    (_hw_nonneg : ∀ j : Fin n, 0 ≤ w j)
    (hw_sum : ∑ j : Fin n, w j = 1 - wstar)
    (hrow : ∀ i : Fin n, -(w i) * X - c i * Z i ≤ 2 * α i * M i) :
    -(1 - wstar) * X - ∑ i : Fin n, c i * Z i ≤ 2 * ∑ i : Fin n, α i * M i := by
  have hsum :
      ∑ i : Fin n, (-(w i) * X - c i * Z i) ≤ ∑ i : Fin n, 2 * α i * M i :=
    Finset.sum_le_sum fun i _ => hrow i
  have hlhs :
      ∑ i : Fin n, (-(w i) * X - c i * Z i) =
        -(1 - wstar) * X - ∑ i : Fin n, c i * Z i := by
    rw [Finset.sum_sub_distrib]
    have hwX : ∑ i : Fin n, -(w i) * X = -(1 - wstar) * X := by
      have h1 : ∀ i : Fin n, -(w i) * X = -(w i * X) := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_neg_distrib,
        ← Finset.sum_mul, hw_sum]
      ring
    rw [hwX]
  have hrhs : ∑ i : Fin n, 2 * α i * M i = 2 * ∑ i : Fin n, α i * M i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hlhs, hrhs] at hsum
  exact hsum

/-! ## 3. Abel summation by parts on shells (Definition–Proposition 11.6) -/

/-- Abel difference weight `ϱ_b` for shell scaling sequence `q` truncated at `N`:
`ϱ_b = 1 / q b - 1 / q (b + 1)` for `b < N`, and `ϱ_N = 1 / q N`. -/
noncomputable def varrho (q : ℕ → ℝ) (N b : ℕ) : ℝ :=
  if b < N then 1 / q b - 1 / q (b + 1) else 1 / q N

/-- Nonnegativity of `varrho q N b` for `b ∈ [a, N]` when `q` is positive and
monotone nondecreasing on `[a, N]`. -/
theorem varrho_nonneg (q : ℕ → ℝ) (a N : ℕ)
    (hq_pos : ∀ k ∈ Finset.Icc a N, 0 < q k)
    (hq_mono : ∀ k ∈ Finset.Icc a N, k < N → q k ≤ q (k + 1)) :
    ∀ b ∈ Finset.Icc a N, 0 ≤ varrho q N b := by
  intro b hb
  have hba : a ≤ b := (Finset.mem_Icc.mp hb).1
  have hbN : b ≤ N := (Finset.mem_Icc.mp hb).2
  unfold varrho
  split_ifs with hlt
  · have hqb_pos : 0 < q b := hq_pos b hb
    have hqb_le : q b ≤ q (b + 1) := hq_mono b hb hlt
    have hinv : 1 / q (b + 1) ≤ 1 / q b := one_div_le_one_div_of_le hqb_pos hqb_le
    linarith
  · have hN : N ∈ Finset.Icc a N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    exact div_nonneg zero_le_one (hq_pos N hN).le

/-- Exact tail sum of `varrho`: for `k ≤ N`, `∑ b ∈ Icc k N, varrho q N b = 1 / q k`. -/
theorem sum_varrho_Icc (q : ℕ → ℝ) (k N : ℕ) (hk : k ≤ N) :
    ∑ b ∈ Finset.Icc k N, varrho q N b = 1 / q k := by
  suffices h : ∀ d k : ℕ, N - k = d → k ≤ N →
      ∑ b ∈ Finset.Icc k N, varrho q N b = 1 / q k from
    h (N - k) k rfl hk
  intro d
  induction d with
  | zero =>
    intro k hd hkN
    have hk_eq : k = N := by omega
    subst hk_eq
    simp [varrho]
  | succ d ih =>
    intro k hd hkN
    have hk_lt : k < N := by omega
    have hinsert : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
      ext b
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k ∉ Finset.Icc (k + 1) N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hinsert, Finset.sum_insert hnotmem]
    have hhead : varrho q N k = 1 / q k - 1 / q (k + 1) := by
      simp [varrho, hk_lt]
    have htail : ∑ b ∈ Finset.Icc (k + 1) N, varrho q N b = 1 / q (k + 1) :=
      ih (k + 1) (by omega) (by omega)
    rw [hhead, htail]
    ring

/-- Exact Abel summation-by-parts telescoping identity on shells `Icc a N`:
`∑ b ∈ Icc a N, varrho q N b * (∑ k ∈ Icc a b, g k) = ∑ k ∈ Icc a N, (1 / q k) * g k`. -/
theorem abel_shell_telescoping (q g : ℕ → ℝ) (a N : ℕ) :
    ∑ b ∈ Finset.Icc a N, varrho q N b * (∑ k ∈ Finset.Icc a b, g k) =
      ∑ k ∈ Finset.Icc a N, (1 / q k) * g k := by
  have hrow : ∀ b ∈ Finset.Icc a N,
      varrho q N b * (∑ k ∈ Finset.Icc a b, g k) =
        ∑ k ∈ Finset.Icc a N, (if k ≤ b then varrho q N b * g k else 0) := by
    intro b hb
    have hbN : b ≤ N := (Finset.mem_Icc.mp hb).2
    rw [Finset.mul_sum]
    have hfilter : Finset.Icc a b = (Finset.Icc a N).filter (· ≤ b) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [hfilter, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hak : a ≤ k := (Finset.mem_Icc.mp hk).1
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  have hfilter : (Finset.Icc a N).filter (fun b => k ≤ b) = Finset.Icc k N := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hsum_f :
      ∑ b ∈ (Finset.Icc a N).filter (fun b => k ≤ b), varrho q N b * g k =
        ∑ b ∈ Finset.Icc a N, (if k ≤ b then varrho q N b * g k else 0) :=
    Finset.sum_filter _ _
  rw [← hsum_f, hfilter, ← Finset.sum_mul, sum_varrho_Icc q k N hkN]

/-- Cancellation form of `abel_shell_telescoping` for `q k * f k` when `q ≠ 0` on `Icc a N`. -/
theorem abel_shell_telescoping_scaled (q f : ℕ → ℝ) (a N : ℕ)
    (hq_ne : ∀ k ∈ Finset.Icc a N, q k ≠ 0) :
    ∑ b ∈ Finset.Icc a N, varrho q N b * (∑ k ∈ Finset.Icc a b, q k * f k) =
      ∑ k ∈ Finset.Icc a N, f k := by
  rw [abel_shell_telescoping]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne := hq_ne k hk
  rw [← mul_assoc, one_div_mul_cancel hne, one_mul]

/-- Cancellation form of `abel_shell_telescoping` for `q k ^ 2 * f k` when `q ≠ 0` on `Icc a N`. -/
theorem abel_shell_telescoping_sq_scaled (q f : ℕ → ℝ) (a N : ℕ)
    (hq_ne : ∀ k ∈ Finset.Icc a N, q k ≠ 0) :
    ∑ b ∈ Finset.Icc a N, varrho q N b * (∑ k ∈ Finset.Icc a b, q k ^ 2 * f k) =
      ∑ k ∈ Finset.Icc a N, q k * f k := by
  rw [abel_shell_telescoping]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne := hq_ne k hk
  calc (1 / q k) * (q k ^ 2 * f k)
      = ((1 / q k) * q k) * (q k * f k) := by ring
    _ = q k * f k := by rw [one_div_mul_cancel hne, one_mul]

/-- Definition–Proposition 11.6 (`1 / q` shell quadratic lower bound):
combining prefix quadratic bounds across `b ∈ Icc a N` via weights `varrho q N b ≥ 0`. -/
theorem prop_11_6_lower_bound {ι : Type*} (L : Finset ι) (q gSq m : ℕ → ℝ)
    (V : ℕ → ι → ℝ) (zSq : ι → ℝ) (a N : ℕ)
    (hq_pos : ∀ k ∈ Finset.Icc a N, 0 < q k)
    (hq_mono : ∀ k ∈ Finset.Icc a N, k < N → q k ≤ q (k + 1))
    (hprefix : ∀ b ∈ Finset.Icc a N,
      -(∑ k ∈ Finset.Icc a b, gSq k) - ∑ ℓ ∈ L, V b ℓ * zSq ℓ ≤
        2 * ∑ k ∈ Finset.Icc a b, m k) :
    -(∑ k ∈ Finset.Icc a N, (1 / q k) * gSq k) -
      ∑ ℓ ∈ L, (∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ) * zSq ℓ ≤
        2 * ∑ k ∈ Finset.Icc a N, (1 / q k) * m k := by
  have hvarrho := varrho_nonneg q a N hq_pos hq_mono
  have hweighted :
      ∑ b ∈ Finset.Icc a N,
        varrho q N b * (-(∑ k ∈ Finset.Icc a b, gSq k) - ∑ ℓ ∈ L, V b ℓ * zSq ℓ) ≤
      ∑ b ∈ Finset.Icc a N,
        varrho q N b * (2 * ∑ k ∈ Finset.Icc a b, m k) :=
    Finset.sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hprefix b hb) (hvarrho b hb)
  have hlhs_expand :
      ∑ b ∈ Finset.Icc a N,
        varrho q N b * (-(∑ k ∈ Finset.Icc a b, gSq k) - ∑ ℓ ∈ L, V b ℓ * zSq ℓ) =
      -(∑ b ∈ Finset.Icc a N, varrho q N b * (∑ k ∈ Finset.Icc a b, gSq k)) -
        ∑ ℓ ∈ L, (∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ) * zSq ℓ := by
    have hsplit : ∀ b ∈ Finset.Icc a N,
        varrho q N b * (-(∑ k ∈ Finset.Icc a b, gSq k) - ∑ ℓ ∈ L, V b ℓ * zSq ℓ) =
          -(varrho q N b * (∑ k ∈ Finset.Icc a b, gSq k)) -
            ∑ ℓ ∈ L, (varrho q N b * V b ℓ) * zSq ℓ := by
      intro b _
      rw [mul_sub, mul_neg]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    have h1 :
        (∑ b ∈ Finset.Icc a N, -(varrho q N b * (∑ k ∈ Finset.Icc a b, gSq k)) : ℝ) =
          -(∑ b ∈ Finset.Icc a N, varrho q N b * (∑ k ∈ Finset.Icc a b, gSq k)) := by
      simp [Finset.sum_neg_distrib]
    have h2 :
        (∑ b ∈ Finset.Icc a N, ∑ ℓ ∈ L, (varrho q N b * V b ℓ) * zSq ℓ : ℝ) =
          ∑ ℓ ∈ L, (∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ) * zSq ℓ := by
      calc (∑ b ∈ Finset.Icc a N, ∑ ℓ ∈ L, (varrho q N b * V b ℓ) * zSq ℓ : ℝ)
          = ∑ ℓ ∈ L, ∑ b ∈ Finset.Icc a N, (varrho q N b * V b ℓ) * zSq ℓ :=
            Finset.sum_comm
        _ = ∑ ℓ ∈ L, (∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ) * zSq ℓ := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, h1, h2]
  have hrhs_expand :
      ∑ b ∈ Finset.Icc a N, varrho q N b * (2 * ∑ k ∈ Finset.Icc a b, m k) =
        2 * ∑ b ∈ Finset.Icc a N, varrho q N b * (∑ k ∈ Finset.Icc a b, m k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hlhs_expand, abel_shell_telescoping] at hweighted
  rw [hrhs_expand, abel_shell_telescoping] at hweighted
  exact hweighted

/-- Definition–Proposition 11.6 (`‖√q g‖²` lower bound):
combining prefix quadratic bounds on the `q`-scaled shells `q_k g|_k` via `varrho` yields
`-(∑ k ∈ Icc a N, q k * gSq k) - ∑ ℓ ∈ L, (∑ b ∈ Icc a N, varrho q N b * V b ℓ) * zSq ℓ ≤ 2 * ∑ k ∈ Icc a N, m k`. -/
theorem prop_11_6_sqrt_q_bound {ι : Type*} (L : Finset ι) (q gSq m : ℕ → ℝ)
    (V : ℕ → ι → ℝ) (zSq : ι → ℝ) (a N : ℕ)
    (hq_pos : ∀ k ∈ Finset.Icc a N, 0 < q k)
    (hq_mono : ∀ k ∈ Finset.Icc a N, k < N → q k ≤ q (k + 1))
    (hprefix : ∀ b ∈ Finset.Icc a N,
      -(∑ k ∈ Finset.Icc a b, q k ^ 2 * gSq k) - ∑ ℓ ∈ L, V b ℓ * zSq ℓ ≤
        2 * ∑ k ∈ Finset.Icc a b, q k * m k) :
    -(∑ k ∈ Finset.Icc a N, q k * gSq k) -
      ∑ ℓ ∈ L, (∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ) * zSq ℓ ≤
        2 * ∑ k ∈ Finset.Icc a N, m k := by
  have h := prop_11_6_lower_bound L q (fun k => q k ^ 2 * gSq k) (fun k => q k * m k)
    V zSq a N hq_pos hq_mono hprefix
  have hq_ne : ∀ k ∈ Finset.Icc a N, q k ≠ 0 := fun k hk => (hq_pos k hk).ne'
  have hg :
      ∑ k ∈ Finset.Icc a N, (1 / q k) * (q k ^ 2 * gSq k) =
        ∑ k ∈ Finset.Icc a N, q k * gSq k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne := hq_ne k hk
    calc (1 / q k) * (q k ^ 2 * gSq k)
        = ((1 / q k) * q k) * (q k * gSq k) := by ring
      _ = q k * gSq k := by rw [one_div_mul_cancel hne, one_mul]
  have hm :
      ∑ k ∈ Finset.Icc a N, (1 / q k) * (q k * m k) =
        ∑ k ∈ Finset.Icc a N, m k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne := hq_ne k hk
    rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
  rw [hg, hm] at h
  exact h

/-! ## 4. Definition–Lemma 11.7 & Corollary 11.8: price splitting `ϖ̃ = ϖ + d` -/

/-- Quadratic-form price functional `P` of Definition–Lemma 11.7:
`P_functional cross qNormSq varpiNormSq = cross - qNormSq - varpiNormSq`. -/
def P_functional (cross qNormSq varpiNormSq : ℝ) : ℝ :=
  cross - qNormSq - varpiNormSq

/-- General finite-index price splitting identity for `ϖ̃ = ϖ + d`. -/
theorem price_splitting {ι : Type*} (L : Finset ι) (cross qNormSq : ℝ)
    (varpiTilde varpi d zSq : ι → ℝ)
    (hsplit : ∀ ℓ ∈ L, varpiTilde ℓ = varpi ℓ + d ℓ) :
    P_functional cross qNormSq (∑ ℓ ∈ L, varpiTilde ℓ * zSq ℓ) =
      P_functional cross qNormSq (∑ ℓ ∈ L, varpi ℓ * zSq ℓ) -
        ∑ ℓ ∈ L, d ℓ * zSq ℓ := by
  have hsum :
      ∑ ℓ ∈ L, varpiTilde ℓ * zSq ℓ =
        (∑ ℓ ∈ L, varpi ℓ * zSq ℓ) + ∑ ℓ ∈ L, d ℓ * zSq ℓ := by
    have hterm : ∀ ℓ ∈ L, varpiTilde ℓ * zSq ℓ = varpi ℓ * zSq ℓ + d ℓ * zSq ℓ := by
      intro ℓ hℓ
      rw [hsplit ℓ hℓ, add_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  unfold P_functional
  rw [hsum]
  ring

/-- Corollary 11.8 (price splitting `ϖ̃_ℓ = ϖ_ℓ + d_ℓ` on `ℓ ∈ Finset.Icc 1 3189`). -/
theorem cor_11_8_split (cross qNormSq : ℝ) (varpiTilde varpi d zSq : ℕ → ℝ)
    (hsplit : ∀ ℓ ∈ Finset.Icc 1 3189, varpiTilde ℓ = varpi ℓ + d ℓ) :
    P_functional cross qNormSq (∑ ℓ ∈ Finset.Icc 1 3189, varpiTilde ℓ * zSq ℓ) =
      P_functional cross qNormSq (∑ ℓ ∈ Finset.Icc 1 3189, varpi ℓ * zSq ℓ) -
        ∑ ℓ ∈ Finset.Icc 1 3189, d ℓ * zSq ℓ :=
  price_splitting (Finset.Icc 1 3189) cross qNormSq varpiTilde varpi d zSq hsplit

/-- Expanded form of Corollary 11.8:
`cross - qNormSq - ∑ ℓ ∈ Icc 1 3189, (varpi ℓ + d ℓ) * zSq ℓ = P_functional cross qNormSq (∑ ℓ ∈ Icc 1 3189, varpi ℓ * zSq ℓ) - ∑ ℓ ∈ Icc 1 3189, d ℓ * zSq ℓ`. -/
theorem cor_11_8_split_expanded (cross qNormSq : ℝ) (varpi d zSq : ℕ → ℝ) :
    cross - qNormSq - ∑ ℓ ∈ Finset.Icc 1 3189, (varpi ℓ + d ℓ) * zSq ℓ =
      P_functional cross qNormSq (∑ ℓ ∈ Finset.Icc 1 3189, varpi ℓ * zSq ℓ) -
        ∑ ℓ ∈ Finset.Icc 1 3189, d ℓ * zSq ℓ :=
  cor_11_8_split cross qNormSq (fun ℓ => varpi ℓ + d ℓ) varpi d zSq (fun _ _ => rfl)

/-- Coupling Definition–Proposition 11.6 with Definition–Lemma 11.7 on `Finset.Icc 1 3189`:
when `∑ b ∈ Icc a N, varrho q N b * V b ℓ ≤ varpi ℓ` and `0 ≤ zSq ℓ`,
the shell quadratic lower bound `-Q - V ≤ 2 * M` rearranges to
`0 ≤ P_functional (2 * ∑ k, m k) (-(∑ k, q k * gSq k)) (-(∑ ℓ, varpi ℓ * zSq ℓ))`
(i.e. `0 ≤ 2 * M + Q + V`). -/
theorem lem_11_7_P_functional_nonneg_of_prop_11_6 (q gSq m varpi zSq : ℕ → ℝ)
    (V : ℕ → ℕ → ℝ) (a N : ℕ)
    (hq_pos : ∀ k ∈ Finset.Icc a N, 0 < q k)
    (hq_mono : ∀ k ∈ Finset.Icc a N, k < N → q k ≤ q (k + 1))
    (hz_nonneg : ∀ ℓ ∈ Finset.Icc 1 3189, 0 ≤ zSq ℓ)
    (hvarpi : ∀ ℓ ∈ Finset.Icc 1 3189,
      ∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ ≤ varpi ℓ)
    (hprefix : ∀ b ∈ Finset.Icc a N,
      -(∑ k ∈ Finset.Icc a b, q k ^ 2 * gSq k) - ∑ ℓ ∈ Finset.Icc 1 3189, V b ℓ * zSq ℓ ≤
        2 * ∑ k ∈ Finset.Icc a b, q k * m k) :
    0 ≤ P_functional
      (2 * ∑ k ∈ Finset.Icc a N, m k)
      (-(∑ k ∈ Finset.Icc a N, q k * gSq k))
      (-(∑ ℓ ∈ Finset.Icc 1 3189, varpi ℓ * zSq ℓ)) := by
  have hbound := prop_11_6_sqrt_q_bound (Finset.Icc 1 3189) q gSq m V zSq a N
    hq_pos hq_mono hprefix
  have hvarpi_sum :
      ∑ ℓ ∈ Finset.Icc 1 3189, (∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ) * zSq ℓ ≤
        ∑ ℓ ∈ Finset.Icc 1 3189, varpi ℓ * zSq ℓ :=
    Finset.sum_le_sum fun ℓ hℓ =>
      mul_le_mul_of_nonneg_right (hvarpi ℓ hℓ) (hz_nonneg ℓ hℓ)
  unfold P_functional
  linarith

/-- Lower-bound form coupling Definition–Proposition 11.6 with `P_functional` on `Finset.Icc 1 3189`:
for any main term `main`, `P_functional main Q V ≤ main + 2 * ∑ k, m k`. -/
theorem lem_11_7_P_functional_le_add_of_prop_11_6 (main : ℝ) (q gSq m varpi zSq : ℕ → ℝ)
    (V : ℕ → ℕ → ℝ) (a N : ℕ)
    (hq_pos : ∀ k ∈ Finset.Icc a N, 0 < q k)
    (hq_mono : ∀ k ∈ Finset.Icc a N, k < N → q k ≤ q (k + 1))
    (hz_nonneg : ∀ ℓ ∈ Finset.Icc 1 3189, 0 ≤ zSq ℓ)
    (hvarpi : ∀ ℓ ∈ Finset.Icc 1 3189,
      ∑ b ∈ Finset.Icc a N, varrho q N b * V b ℓ ≤ varpi ℓ)
    (hprefix : ∀ b ∈ Finset.Icc a N,
      -(∑ k ∈ Finset.Icc a b, q k ^ 2 * gSq k) - ∑ ℓ ∈ Finset.Icc 1 3189, V b ℓ * zSq ℓ ≤
        2 * ∑ k ∈ Finset.Icc a b, q k * m k) :
    P_functional main
      (∑ k ∈ Finset.Icc a N, q k * gSq k)
      (∑ ℓ ∈ Finset.Icc 1 3189, varpi ℓ * zSq ℓ) ≤
        main + 2 * ∑ k ∈ Finset.Icc a N, m k := by
  have h0 := lem_11_7_P_functional_nonneg_of_prop_11_6 q gSq m varpi zSq V a N
    hq_pos hq_mono hz_nonneg hvarpi hprefix
  unfold P_functional at h0 ⊢
  linarith

#print axioms two_mul_ge_neg_weighted_sq
#print axioms two_mul_ge_neg_weighted_sq_abs
#print axioms prop_9_11_algebraic
#print axioms prop_9_11_disjoint_shells
#print axioms prop_11_4
#print axioms varrho_nonneg
#print axioms sum_varrho_Icc
#print axioms abel_shell_telescoping
#print axioms abel_shell_telescoping_scaled
#print axioms abel_shell_telescoping_sq_scaled
#print axioms prop_11_6_lower_bound
#print axioms prop_11_6_sqrt_q_bound
#print axioms price_splitting
#print axioms cor_11_8_split
#print axioms cor_11_8_split_expanded
#print axioms lem_11_7_P_functional_nonneg_of_prop_11_6
#print axioms lem_11_7_P_functional_le_add_of_prop_11_6

end TwinPrimes.H1Record156
