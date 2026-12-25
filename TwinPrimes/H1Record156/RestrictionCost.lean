import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# H1 = 2 (Record 156): Restriction Cost Bound (Proposition 13.4 & Section 16, Step 2)

Formalizes Proposition 13.4 (`part_06`, p. 131) and Section 16 Step 2 (Equation (16.5)) of
Jihao Liu (`liuxiv:2612.0029v6`):

1. **Exact algebraic identity of Proposition 13.4** (`prop_13_4_identity`, plus the abstract
   real inner-product space form `prop_13_4_identity_inner`):
   For `G = F - B`, `Z = U - C`, `Θ_F = EU - q EF`, and `Θ_U = EF - ϖ EU`,
   `P(F, U) - P(G, Z) = 2⟨EB, Θ_F⟩ + 2⟨EC, Θ_U⟩ + ⟨q EB, EB⟩ + ⟨ϖ EC, EC⟩ - 2⟨EB, EC⟩`.
2. **Upper bound of Proposition 13.4** (`prop_13_4_bound`, `neg_two_inner_le_norm_sub_sq`,
   and `prop_13_4_inner_bound`):
   Given `⟨EB, Θ_F⟩ ≤ √(34 * Y * mB * SF)`, `⟨EC, Θ_U⟩ ≤ √(34 * X' * mC * SU)`,
   `⟨q EB, EB⟩ ≤ (1216 / 1000) * mB`, `⟨ϖ EC, EC⟩ ≤ (1466 / 1000) * mC`, and
   `-2⟨EB, EC⟩ ≤ (105 / 100) * mBC`,
   `P(F, U) - P(G, Z) ≤ 2 * √(34 * Y * mB * SF) + 2 * √(34 * X' * mC * SU) + (1216/1000) * mB + (1466/1000) * mC + (105/100) * mBC`.
3. **Exact numerical proof of Equation (16.5)** (`eq_16_5_numeric`, `eq_16_5_bound`, and
   `prop_13_4_eq_16_5`):
   With `Y = 2866 / 10000`, `X' = 1523279 / 5795000`, and
   `0 ≤ mB ≤ 273207 / 10^11`, `0 ≤ mC ≤ 97232 / 10^11`, `0 ≤ mBC ≤ 228444 / 10^11`,
   `0 ≤ SF ≤ 110175 / 10^11`, `0 ≤ SU ≤ 8331 / 10^11`,
   the Proposition 13.4 restriction cost is `≤ 19679649802718 / 10^18`.

@domain H1Record156
@role restriction-cost-bound
@status proved
@requires none
@provides Y_val, Xp_val, mB_bound, mC_bound, mBC_bound, SF_bound, SU_bound, loss16_5, prop_13_4_identity, prop_13_4_identity_inner, neg_two_inner_le_norm_sub_sq, prop_13_4_bound, prop_13_4_inner_bound, eq_16_5_numeric, eq_16_5_bound, prop_13_4_eq_16_5
@combines-with ShellCorrectionBound
-/

namespace TwinPrimes.H1Record156

noncomputable section

/-! ## 1. Parameters for Section 16, Step 2 (Equation (16.5)) -/

/-- Parameter `Y = 2866 / 10000` in Proposition 13.4 / Section 16 Step 2. -/
def Y_val : ℝ := 2866 / 10000

/-- Parameter `X' = 1523279 / 5795000` in Proposition 13.4 / Section 16 Step 2. -/
def Xp_val : ℝ := 1523279 / 5795000

/-- Upper bound `mB ≤ 273207 / 10^11`. -/
def mB_bound : ℝ := 273207 / 10 ^ 11

/-- Upper bound `mC ≤ 97232 / 10^11`. -/
def mC_bound : ℝ := 97232 / 10 ^ 11

/-- Upper bound `mBC ≤ 228444 / 10^11`. -/
def mBC_bound : ℝ := 228444 / 10 ^ 11

/-- Upper bound `SF ≤ 110175 / 10^11`. -/
def SF_bound : ℝ := 110175 / 10 ^ 11

/-- Upper bound `SU ≤ 8331 / 10^11`. -/
def SU_bound : ℝ := 8331 / 10 ^ 11

/-- Equation (16.5) total restriction cost bound: `19679649802718 / 10^18`. -/
def loss16_5 : ℝ := 19679649802718 / 10 ^ 18

/-! ## 2. Exact algebraic identity and upper bound of Proposition 13.4 -/

/-- Exact algebraic identity of Proposition 13.4 (`part_06`, p. 131) in terms of the
expanded bilinear inner-product values (`G = F - B`, `Z = U - C`):
`P(F,U) - P(G,Z) = 2⟨EB, EU - qEF⟩ + 2⟨EC, EF - ϖEU⟩ + ⟨qEB, EB⟩ + ⟨ϖEC, EC⟩ - 2⟨EB, EC⟩`. -/
theorem prop_13_4_identity
    (ip_EF_EU ip_EF_EC ip_EB_EU ip_EB_EC
     ip_qEF_EF ip_qEF_EB ip_qEB_EB
     ip_varpiEU_EU ip_varpiEU_EC ip_varpiEC_EC : ℝ) :
    (2 * ip_EF_EU - ip_qEF_EF - ip_varpiEU_EU) -
      (2 * (ip_EF_EU - ip_EF_EC - ip_EB_EU + ip_EB_EC) -
        (ip_qEF_EF - 2 * ip_qEF_EB + ip_qEB_EB) -
        (ip_varpiEU_EU - 2 * ip_varpiEU_EC + ip_varpiEC_EC)) =
      2 * (ip_EB_EU - ip_qEF_EB) + 2 * (ip_EF_EC - ip_varpiEU_EC) +
        ip_qEB_EB + ip_varpiEC_EC - 2 * ip_EB_EC := by
  ring

/-- Abstract real inner-product space form of Proposition 13.4 for symmetric operators `q, ϖ`. -/
theorem prop_13_4_identity_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EF EB EU EC : H) (q varpi : H →ₗ[ℝ] H)
    (hq_symm : ∀ x y, inner ℝ (q x) y = inner ℝ x (q y))
    (hvarpi_symm : ∀ x y, inner ℝ (varpi x) y = inner ℝ x (varpi y)) :
    (2 * inner ℝ EF EU - inner ℝ (q EF) EF - inner ℝ (varpi EU) EU) -
      (2 * inner ℝ (EF - EB) (EU - EC) - inner ℝ (q (EF - EB)) (EF - EB) -
        inner ℝ (varpi (EU - EC)) (EU - EC)) =
      2 * inner ℝ EB (EU - q EF) + 2 * inner ℝ EC (EF - varpi EU) +
        inner ℝ (q EB) EB + inner ℝ (varpi EC) EC - 2 * inner ℝ EB EC := by
  have h1 : inner ℝ (EF - EB) (EU - EC) =
      inner ℝ EF EU - inner ℝ EF EC - inner ℝ EB EU + inner ℝ EB EC := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hq_eb_ef : inner ℝ (q EB) EF = inner ℝ (q EF) EB := by
    rw [hq_symm, real_inner_comm]
  have h2 : inner ℝ (q (EF - EB)) (EF - EB) =
      inner ℝ (q EF) EF - 2 * inner ℝ (q EF) EB + inner ℝ (q EB) EB := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hq_eb_ef]
    ring
  have hv_ec_eu : inner ℝ (varpi EC) EU = inner ℝ (varpi EU) EC := by
    rw [hvarpi_symm, real_inner_comm]
  have h3 : inner ℝ (varpi (EU - EC)) (EU - EC) =
      inner ℝ (varpi EU) EU - 2 * inner ℝ (varpi EU) EC + inner ℝ (varpi EC) EC := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hv_ec_eu]
    ring
  have h4 : inner ℝ EB (EU - q EF) = inner ℝ EB EU - inner ℝ (q EF) EB := by
    rw [inner_sub_right, real_inner_comm (q EF) EB]
  have h5 : inner ℝ EC (EF - varpi EU) = inner ℝ EF EC - inner ℝ (varpi EU) EC := by
    rw [inner_sub_right, real_inner_comm EF EC, real_inner_comm (varpi EU) EC]
  rw [h1, h2, h3, h4, h5]
  ring

/-- Polarization identity and upper bound `-2⟨EB, EC⟩ = ‖EB - EC‖² - ‖EB‖² - ‖EC‖² ≤ ‖EB - EC‖²`. -/
theorem neg_two_inner_le_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EB EC : H) :
    -2 * inner ℝ EB EC = ‖EB - EC‖ ^ 2 - ‖EB‖ ^ 2 - ‖EC‖ ^ 2 ∧
      -2 * inner ℝ EB EC ≤ ‖EB - EC‖ ^ 2 := by
  have hpol : -2 * inner ℝ EB EC = ‖EB - EC‖ ^ 2 - ‖EB‖ ^ 2 - ‖EC‖ ^ 2 := by
    rw [norm_sub_sq_real EB EC]
    ring
  refine ⟨hpol, ?_⟩
  have hB : 0 ≤ ‖EB‖ ^ 2 := sq_nonneg _
  have hC : 0 ≤ ‖EC‖ ^ 2 := sq_nonneg _
  linarith

/-- Upper bound of Proposition 13.4 from Cauchy–Schwarz, diagonal, and cross-term bounds. -/
theorem prop_13_4_bound
    (ip_EF_EU ip_EF_EC ip_EB_EU ip_EB_EC
     ip_qEF_EF ip_qEF_EB ip_qEB_EB
     ip_varpiEU_EU ip_varpiEU_EC ip_varpiEC_EC
     Y Xp mB mC mBC SF SU : ℝ)
    (h1 : ip_EB_EU - ip_qEF_EB ≤ Real.sqrt (34 * Y * mB * SF))
    (h2 : ip_EF_EC - ip_varpiEU_EC ≤ Real.sqrt (34 * Xp * mC * SU))
    (h3 : ip_qEB_EB ≤ (1216 / 1000) * mB)
    (h4 : ip_varpiEC_EC ≤ (1466 / 1000) * mC)
    (h5 : -2 * ip_EB_EC ≤ (105 / 100) * mBC) :
    (2 * ip_EF_EU - ip_qEF_EF - ip_varpiEU_EU) -
      (2 * (ip_EF_EU - ip_EF_EC - ip_EB_EU + ip_EB_EC) -
        (ip_qEF_EF - 2 * ip_qEF_EB + ip_qEB_EB) -
        (ip_varpiEU_EU - 2 * ip_varpiEU_EC + ip_varpiEC_EC)) ≤
      2 * Real.sqrt (34 * Y * mB * SF) + 2 * Real.sqrt (34 * Xp * mC * SU) +
        (1216 / 1000) * mB + (1466 / 1000) * mC + (105 / 100) * mBC := by
  rw [prop_13_4_identity]
  linarith

/-- Inner-product-space upper bound of Proposition 13.4 using `‖EB - EC‖² ≤ 1.05 * mBC`. -/
theorem prop_13_4_inner_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EF EB EU EC : H) (q varpi : H →ₗ[ℝ] H)
    (hq_symm : ∀ x y, inner ℝ (q x) y = inner ℝ x (q y))
    (hvarpi_symm : ∀ x y, inner ℝ (varpi x) y = inner ℝ x (varpi y))
    (Y Xp mB mC mBC SF SU : ℝ)
    (h1 : inner ℝ EB (EU - q EF) ≤ Real.sqrt (34 * Y * mB * SF))
    (h2 : inner ℝ EC (EF - varpi EU) ≤ Real.sqrt (34 * Xp * mC * SU))
    (h3 : inner ℝ (q EB) EB ≤ (1216 / 1000) * mB)
    (h4 : inner ℝ (varpi EC) EC ≤ (1466 / 1000) * mC)
    (h5 : ‖EB - EC‖ ^ 2 ≤ (105 / 100) * mBC) :
    (2 * inner ℝ EF EU - inner ℝ (q EF) EF - inner ℝ (varpi EU) EU) -
      (2 * inner ℝ (EF - EB) (EU - EC) - inner ℝ (q (EF - EB)) (EF - EB) -
        inner ℝ (varpi (EU - EC)) (EU - EC)) ≤
      2 * Real.sqrt (34 * Y * mB * SF) + 2 * Real.sqrt (34 * Xp * mC * SU) +
        (1216 / 1000) * mB + (1466 / 1000) * mC + (105 / 100) * mBC := by
  have hid := prop_13_4_identity_inner EF EB EU EC q varpi hq_symm hvarpi_symm
  have hpol : -2 * inner ℝ EB EC ≤ (105 / 100) * mBC :=
    (neg_two_inner_le_norm_sub_sq EB EC).2.trans h5
  linarith

/-! ## 3. Exact numerical proof of Equation (16.5) -/

/-- Exact rational verification of Equation (16.5) at the upper-bound parameters. -/
theorem eq_16_5_numeric :
    2 * Real.sqrt (34 * Y_val * mB_bound * SF_bound) +
      2 * Real.sqrt (34 * Xp_val * mC_bound * SU_bound) +
      (1216 / 1000) * mB_bound + (1466 / 1000) * mC_bound + (105 / 100) * mBC_bound ≤
    loss16_5 := by
  have h1 : Real.sqrt (34 * Y_val * mB_bound * SF_bound) ≤ (541582961040034 : ℝ) / 10 ^ 20 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [Y_val, mB_bound, SF_bound]⟩
  have h2 : Real.sqrt (34 * Xp_val * mC_bound * SU_bound) ≤ (85085517095843 : ℝ) / 10 ^ 20 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [Xp_val, mC_bound, SU_bound]⟩
  have hlin :
      2 * ((541582961040034 : ℝ) / 10 ^ 20) +
        2 * ((85085517095843 : ℝ) / 10 ^ 20) +
        (1216 / 1000) * mB_bound + (1466 / 1000) * mC_bound + (105 / 100) * mBC_bound ≤
      loss16_5 := by
    norm_num [mB_bound, mC_bound, mBC_bound, loss16_5]
  linarith

/-- Exact numerical proof of Equation (16.5) for arbitrary `mB, mC, mBC, SF, SU` in range. -/
theorem eq_16_5_bound (mB mC mBC SF SU : ℝ)
    (hmB0 : 0 ≤ mB) (hmB : mB ≤ 273207 / 10 ^ 11)
    (hmC0 : 0 ≤ mC) (hmC : mC ≤ 97232 / 10 ^ 11)
    (hmBC0 : 0 ≤ mBC) (hmBC : mBC ≤ 228444 / 10 ^ 11)
    (hSF0 : 0 ≤ SF) (hSF : SF ≤ 110175 / 10 ^ 11)
    (hSU0 : 0 ≤ SU) (hSU : SU ≤ 8331 / 10 ^ 11) :
    2 * Real.sqrt (34 * (2866 / 10000) * mB * SF) +
      2 * Real.sqrt (34 * (1523279 / 5795000) * mC * SU) +
      (1216 / 1000) * mB + (1466 / 1000) * mC + (105 / 100) * mBC ≤
    (19679649802718 : ℝ) / 10 ^ 18 := by
  have _ := hmBC0
  have hmB' : mB ≤ mB_bound := hmB
  have hmC' : mC ≤ mC_bound := hmC
  have hmBC' : mBC ≤ mBC_bound := hmBC
  have hmBSF : mB * SF ≤ mB_bound * SF_bound :=
    mul_le_mul hmB hSF hSF0 (le_trans hmB0 hmB)
  have hrad1 : 34 * (2866 / 10000) * mB * SF ≤ 34 * Y_val * mB_bound * SF_bound := by
    calc 34 * (2866 / 10000) * mB * SF
        = (34 * Y_val) * (mB * SF) := by simp only [Y_val]; ring
      _ ≤ (34 * Y_val) * (mB_bound * SF_bound) :=
          mul_le_mul_of_nonneg_left hmBSF (by norm_num [Y_val])
      _ = 34 * Y_val * mB_bound * SF_bound := by ring
  have hmCSU : mC * SU ≤ mC_bound * SU_bound :=
    mul_le_mul hmC hSU hSU0 (le_trans hmC0 hmC)
  have hrad2 : 34 * (1523279 / 5795000) * mC * SU ≤ 34 * Xp_val * mC_bound * SU_bound := by
    calc 34 * (1523279 / 5795000) * mC * SU
        = (34 * Xp_val) * (mC * SU) := by simp only [Xp_val]; ring
      _ ≤ (34 * Xp_val) * (mC_bound * SU_bound) :=
          mul_le_mul_of_nonneg_left hmCSU (by norm_num [Xp_val])
      _ = 34 * Xp_val * mC_bound * SU_bound := by ring
  have hsq1 : Real.sqrt (34 * (2866 / 10000) * mB * SF) ≤
      Real.sqrt (34 * Y_val * mB_bound * SF_bound) :=
    Real.sqrt_le_sqrt hrad1
  have hsq2 : Real.sqrt (34 * (1523279 / 5795000) * mC * SU) ≤
      Real.sqrt (34 * Xp_val * mC_bound * SU_bound) :=
    Real.sqrt_le_sqrt hrad2
  have hnum : 2 * Real.sqrt (34 * Y_val * mB_bound * SF_bound) +
      2 * Real.sqrt (34 * Xp_val * mC_bound * SU_bound) +
      (1216 / 1000) * mB_bound + (1466 / 1000) * mC_bound + (105 / 100) * mBC_bound ≤
      (19679649802718 : ℝ) / 10 ^ 18 :=
    eq_16_5_numeric
  linarith

/-- Combined Proposition 13.4 + Equation (16.5) restriction cost bound in an inner-product space. -/
theorem prop_13_4_eq_16_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (EF EB EU EC : H) (q varpi : H →ₗ[ℝ] H)
    (hq_symm : ∀ x y, inner ℝ (q x) y = inner ℝ x (q y))
    (hvarpi_symm : ∀ x y, inner ℝ (varpi x) y = inner ℝ x (varpi y))
    (mB mC mBC SF SU : ℝ)
    (hmB0 : 0 ≤ mB) (hmB : mB ≤ 273207 / 10 ^ 11)
    (hmC0 : 0 ≤ mC) (hmC : mC ≤ 97232 / 10 ^ 11)
    (hmBC0 : 0 ≤ mBC) (hmBC : mBC ≤ 228444 / 10 ^ 11)
    (hSF0 : 0 ≤ SF) (hSF : SF ≤ 110175 / 10 ^ 11)
    (hSU0 : 0 ≤ SU) (hSU : SU ≤ 8331 / 10 ^ 11)
    (h1 : inner ℝ EB (EU - q EF) ≤ Real.sqrt (34 * (2866 / 10000) * mB * SF))
    (h2 : inner ℝ EC (EF - varpi EU) ≤ Real.sqrt (34 * (1523279 / 5795000) * mC * SU))
    (h3 : inner ℝ (q EB) EB ≤ (1216 / 1000) * mB)
    (h4 : inner ℝ (varpi EC) EC ≤ (1466 / 1000) * mC)
    (h5 : ‖EB - EC‖ ^ 2 ≤ (105 / 100) * mBC) :
    (2 * inner ℝ EF EU - inner ℝ (q EF) EF - inner ℝ (varpi EU) EU) -
      (2 * inner ℝ (EF - EB) (EU - EC) - inner ℝ (q (EF - EB)) (EF - EB) -
        inner ℝ (varpi (EU - EC)) (EU - EC)) ≤
      (19679649802718 : ℝ) / 10 ^ 18 :=
  (prop_13_4_inner_bound EF EB EU EC q varpi hq_symm hvarpi_symm
    (2866 / 10000) (1523279 / 5795000) mB mC mBC SF SU h1 h2 h3 h4 h5).trans
    (eq_16_5_bound mB mC mBC SF SU hmB0 hmB hmC0 hmC hmBC0 hmBC hSF0 hSF hSU0 hSU)

end

#print axioms eq_16_5_bound

end TwinPrimes.H1Record156
