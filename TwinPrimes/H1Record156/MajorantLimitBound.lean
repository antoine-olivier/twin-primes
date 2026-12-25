import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# H1 Record 156 — Majorant Limit Bound (Sections 15–16)

Formalizes the exact rational majorant constants, Section 16 Step 3 deletion
bounds (Equations (16.6) and (16.7)), and the Poisson-summed frequency upper
bound (Propositions 15.5, 15.10, 15.11) from Jihao Liu (`liuxiv:2612.0029v6`,
pp. 186–206).

@domain H1Record156
@role certificate
@status unconditional
@requires Mathlib.Data.Real.Basic, Mathlib.Tactic
@provides cB_upper, cC_upper, cBC_upper, D0_upper_192, deletion_16_6_upper, aliasing_upper, tail192_upper, eq_16_6_exact_int, eq_16_6_bound, eq_16_7_bound, poisson_frequency_upper_bound
@combines-with TwinPrimes.H1Record156
-/

noncomputable section

namespace TwinPrimes.H1Record156

/-- Upper bound on the `B`-block deletion coefficient `c_B` (Eq. (16.6)). -/
def cB_upper : ℝ := 4741397767397687 / 10 ^ 14

/-- Upper bound on the `C`-block deletion coefficient `c_C` (Eq. (16.6)). -/
def cC_upper : ℝ := 6392829712585109 / 10 ^ 14

/-- Upper bound on the `BC`-block deletion coefficient `c_{BC}` (Eq. (16.6)). -/
def cBC_upper : ℝ := 4867273075863209 / 10 ^ 14

/-- Upper bound on the `192`-frequency majorant main term `D_0` (Eq. (16.7), Prop. 15.11). -/
def D0_upper_192 : ℝ := 954978513403983774 / 10 ^ 18

/-- Upper bound on the total deletion contribution in Equation (16.6). -/
def deletion_16_6_upper : ℝ := 302887000899400 / 10 ^ 18

/-- Upper bound on the aliasing error term (Proposition 15.10). -/
def aliasing_upper : ℝ := 679067 / 10 ^ 12

/-- Upper bound on the `192`-frequency tail sum (Proposition 15.10). -/
def tail192_upper : ℝ := 3486944 / 10 ^ 12

/-- Exact scaled integer inequality underlying Equation (16.6). -/
theorem eq_16_6_exact_int :
    (4741397767397687 : ℚ) * 273207 + 6392829712585109 * 97232 + 4867273075863209 * 228444 ≤
      302887000899400 * 10 ^ 7 := by
  norm_num

#print axioms eq_16_6_exact_int

/-- Deletion contribution upper bound (Equation (16.6)). -/
theorem eq_16_6_bound (cB cC cBC mB mC mBC : ℝ)
    (hcB0 : 0 ≤ cB) (hcB : cB ≤ cB_upper)
    (hcC0 : 0 ≤ cC) (hcC : cC ≤ cC_upper)
    (hcBC0 : 0 ≤ cBC) (hcBC : cBC ≤ cBC_upper)
    (hmB0 : 0 ≤ mB) (hmB : mB ≤ 273207 / 10 ^ 11)
    (hmC0 : 0 ≤ mC) (hmC : mC ≤ 97232 / 10 ^ 11)
    (hmBC0 : 0 ≤ mBC) (hmBC : mBC ≤ 228444 / 10 ^ 11) :
    cB * mB + cC * mC + cBC * mBC ≤ deletion_16_6_upper := by
  have hB : cB * mB ≤ cB_upper * (273207 / 10 ^ 11) :=
    mul_le_mul hcB hmB hmB0 (hcB0.trans hcB)
  have hC : cC * mC ≤ cC_upper * (97232 / 10 ^ 11) :=
    mul_le_mul hcC hmC hmC0 (hcC0.trans hcC)
  have hBC : cBC * mBC ≤ cBC_upper * (228444 / 10 ^ 11) :=
    mul_le_mul hcBC hmBC hmBC0 (hcBC0.trans hcBC)
  have hsum : cB * mB + cC * mC + cBC * mBC ≤
      cB_upper * (273207 / 10 ^ 11) + cC_upper * (97232 / 10 ^ 11) +
        cBC_upper * (228444 / 10 ^ 11) :=
    add_le_add (add_le_add hB hC) hBC
  have hrat :
      cB_upper * (273207 / 10 ^ 11) + cC_upper * (97232 / 10 ^ 11) +
        cBC_upper * (228444 / 10 ^ 11) ≤ deletion_16_6_upper := by
    norm_num [cB_upper, cC_upper, cBC_upper, deletion_16_6_upper]
  exact hsum.trans hrat

#print axioms eq_16_6_bound

/-- Combined majorant limit bound (Equation (16.7)). -/
theorem eq_16_7_bound (D0 cB cC cBC mB mC mBC : ℝ)
    (hD0 : D0 ≤ D0_upper_192)
    (hcB0 : 0 ≤ cB) (hcB : cB ≤ cB_upper)
    (hcC0 : 0 ≤ cC) (hcC : cC ≤ cC_upper)
    (hcBC0 : 0 ≤ cBC) (hcBC : cBC ≤ cBC_upper)
    (hmB0 : 0 ≤ mB) (hmB : mB ≤ 273207 / 10 ^ 11)
    (hmC0 : 0 ≤ mC) (hmC : mC ≤ 97232 / 10 ^ 11)
    (hmBC0 : 0 ≤ mBC) (hmBC : mBC ≤ 228444 / 10 ^ 11) :
    D0 + cB * mB + cC * mC + cBC * mBC ≤ D0_upper_192 + deletion_16_6_upper := by
  have h16_6 := eq_16_6_bound cB cC cBC mB mC mBC
    hcB0 hcB hcC0 hcC hcBC0 hcBC hmB0 hmB hmC0 hmC hmBC0 hmBC
  linarith

#print axioms eq_16_7_bound

/-- Poisson-summed frequency upper bound (Propositions 15.5 and 15.10). -/
theorem poisson_frequency_upper_bound
    (D0 normFSq freq192 tailSum aliasErr F_up freq_up : ℝ)
    (hdecomp : D0 = normFSq + freq192 + tailSum - aliasErr)
    (hF : normFSq ≤ F_up)
    (hfreq : freq192 ≤ freq_up)
    (htail : |tailSum| ≤ tail192_upper)
    (halias : |aliasErr| ≤ aliasing_upper) :
    D0 ≤ F_up + freq_up + tail192_upper + aliasing_upper := by
  have htail_le : tailSum ≤ tail192_upper := (abs_le.mp htail).2
  have halias_ge : -aliasing_upper ≤ aliasErr := (abs_le.mp halias).1
  linarith

#print axioms poisson_frequency_upper_bound

end TwinPrimes.H1Record156
