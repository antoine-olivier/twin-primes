import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# H1 ≤ 156 Parameters, C-Rows, and Shell Classification (Set-up 2.2, Def. 2.5, §11.2)

Faithful formalization (`0 sorry`, `0` external axioms, `0 native_decide`) of the
exact rational parameters, real coercions, sieve C-rows, and shell classification
from Jihao Liu (`liuxiv:2612.0029v6`, Set-up 2.2, Definition 2.5, and
Construction-Proposition 11.3, pp. 111–112).

Verified results:
1. Exact rational constants (`rhoQ`, `YQ`, `numShells`, `innerShells`, `hStepQ`,
   `XprimeQ`, `XQ`, `P0Q`, `X0Q`, `AstarQ`, `OstarQ`, `thetaIQ`, `thetaOQ`,
   `eps0Q`, `tau94Q`, `T81Q`) and their coercions to `ℝ`.
2. Exact rational identities and bounds (`hStepQ_eq`, `XprimeQ_eq`, `X0Q_eq`,
   `tau94Q_lt_XprimeQ`, `XprimeQ_lt_XQ`, `P0Q_div_hStepQ_bounds`,
   `shell_6566_gt_541220`).
3. Structure `SieveRow` (`T`, `a`, `zeta`, and `I := 1 - a - zeta`), definitions of
   the five rows `C1`–`C5`, proofs of `0 < r.I` and `1 / 2 < r.T` for all five
   C-rows, and `T81Q < C1.T`.
4. Inductive `RowClass` (`free | S (i : ℕ) | C (i : ℕ) | endRow`),
   `classifyShell (b l : ℕ) : RowClass` for `s = l + b` at Liu's exact
   breakpoints `6379, 6460, 6464, 6478, 6492, 6520, 6566`, branch
   characterizations, and shell level inequalities.

@domain H1Record156
@role parameters-rows-shell-classification
@status proved
@requires none
@provides rhoQ, YQ, numShells, innerShells, hStepQ, XprimeQ, XQ, P0Q, X0Q, AstarQ, OstarQ, thetaIQ, thetaOQ, eps0Q, tau94Q, T81Q, hStepQ_eq, XprimeQ_eq, X0Q_eq, tau94Q_lt_XprimeQ, XprimeQ_lt_XQ, P0Q_div_hStepQ_bounds, shell_6566_gt_541220, SieveRow, C1, C2, C3, C4, C5, cRows_I_pos, cRows_T_gt_half, T81Q_lt_C1_T, RowClass, classifyShell, classifyShell_endRow_iff_gt_541220
@combines-with H1Record156
-/

namespace TwinPrimes.H1Record156

/-! ## 1. Exact rational parameters (`ℚ`) and real coercions (`ℝ`) -/

/-- Parameter `ρ = 0.14825`. -/
def rhoQ : ℚ := 14825 / 100000

/-- Support endpoint `Y = 0.2866`. -/
def YQ : ℚ := 2866 / 10000

/-- Total number of shells `3477`. -/
def numShells : ℕ := 3477

/-- Number of inner shells `3189`. -/
def innerShells : ℕ := 3189

/-- Shell width `h = Y / 3477`. -/
def hStepQ : ℚ := YQ / 3477

/-- Inner cutoff `X' = 3189 * h`. -/
def XprimeQ : ℚ := 3189 * hStepQ

/-- Parameter `X = 0.26292`. -/
def XQ : ℚ := 26292 / 100000

/-- Initial level `P₀ = 0.525858`. -/
def P0Q : ℚ := 525858 / 1000000

/-- Difference `X₀ = P₀ - X`. -/
def X0Q : ℚ := P0Q - XQ

/-- Parameter `A_* = 0.1798`. -/
def AstarQ : ℚ := 1798 / 10000

/-- Parameter `O_* = 0.2`. -/
def OstarQ : ℚ := 2 / 10

/-- Parameter `θ_I = 0.2133`. -/
def thetaIQ : ℚ := 2133 / 10000

/-- Parameter `θ_O = 0.23698`. -/
def thetaOQ : ℚ := 23698 / 100000

/-- Parameter `ε₀ = 0.000002`. -/
def eps0Q : ℚ := 2 / 1000000

/-- Parameter `τ₉₄ = 0.2628609`. -/
def tau94Q : ℚ := 2628609 / 10000000

/-- Upper threshold `T₈₁ = 0.532481` of the 81st `S`-row. -/
def T81Q : ℚ := 532481 / 10 ^ 6

/-- Real coercion of `rhoQ`. -/
noncomputable def rhoR : ℝ := (rhoQ : ℝ)

/-- Real coercion of `YQ`. -/
noncomputable def YR : ℝ := (YQ : ℝ)

/-- Real coercion of `hStepQ`. -/
noncomputable def hStepR : ℝ := (hStepQ : ℝ)

/-- Real coercion of `XprimeQ`. -/
noncomputable def XprimeR : ℝ := (XprimeQ : ℝ)

/-- Real coercion of `XQ`. -/
noncomputable def XR : ℝ := (XQ : ℝ)

/-- Real coercion of `P0Q`. -/
noncomputable def P0R : ℝ := (P0Q : ℝ)

/-- Real coercion of `X0Q`. -/
noncomputable def X0R : ℝ := (X0Q : ℝ)

/-- Real coercion of `AstarQ`. -/
noncomputable def AstarR : ℝ := (AstarQ : ℝ)

/-- Real coercion of `OstarQ`. -/
noncomputable def OstarR : ℝ := (OstarQ : ℝ)

/-- Real coercion of `thetaIQ`. -/
noncomputable def thetaIR : ℝ := (thetaIQ : ℝ)

/-- Real coercion of `thetaOQ`. -/
noncomputable def thetaOR : ℝ := (thetaOQ : ℝ)

/-- Real coercion of `eps0Q`. -/
noncomputable def eps0R : ℝ := (eps0Q : ℝ)

/-- Real coercion of `tau94Q`. -/
noncomputable def tau94R : ℝ := (tau94Q : ℝ)

/-- Real coercion of `T81Q`. -/
noncomputable def T81R : ℝ := (T81Q : ℝ)

/-! ## 2. Exact rational identities and bounds -/

theorem hStepQ_pos : 0 < hStepQ := by
  norm_num [hStepQ, YQ]

theorem hStepR_pos : 0 < hStepR := by
  unfold hStepR
  exact_mod_cast hStepQ_pos

theorem hStepQ_eq : hStepQ = 1433 / 17385000 := by
  norm_num [hStepQ, YQ]

theorem XprimeQ_eq : XprimeQ = 1523279 / 5795000 := by
  norm_num [XprimeQ, hStepQ, YQ]

theorem X0Q_eq : X0Q = 262938 / 1000000 := by
  norm_num [X0Q, P0Q, XQ]

theorem tau94Q_lt_XprimeQ : tau94Q < XprimeQ := by
  norm_num [tau94Q, XprimeQ, hStepQ, YQ]

theorem tau94R_lt_XprimeR : tau94R < XprimeR := by
  unfold tau94R XprimeR
  exact_mod_cast tau94Q_lt_XprimeQ

theorem XprimeQ_lt_XQ : XprimeQ < XQ := by
  norm_num [XprimeQ, hStepQ, YQ, XQ]

theorem XprimeR_lt_XR : XprimeR < XR := by
  unfold XprimeR XR
  exact_mod_cast XprimeQ_lt_XQ

theorem P0Q_div_hStepQ_bounds : (6379 : ℚ) ≤ P0Q / hStepQ ∧ P0Q / hStepQ < 6380 := by
  norm_num [P0Q, hStepQ, YQ]

theorem shell_6566_gt_541220 :
    (6566 : ℚ) * hStepQ ≤ 541220 / 1000000 ∧ 541220 / 1000000 < (6567 : ℚ) * hStepQ := by
  norm_num [hStepQ, YQ]

/-! ## 3. Sieve rows and the five `C`-rows (`C1`–`C5`) -/

/-- Sieve row parameters `(T, a, ζ)` (Definition 2.5 and §11.2). -/
structure SieveRow where
  T : ℚ
  a : ℚ
  zeta : ℚ
  deriving DecidableEq

/-- Residual parameter `I = 1 - a - ζ` of a sieve row. -/
def SieveRow.I (r : SieveRow) : ℚ :=
  1 - r.a - r.zeta

/-- First C-row `C₁`. -/
def C1 : SieveRow := ⟨532888 / 10 ^ 6, 430 / 10 ^ 3, 220 / 10 ^ 3⟩

/-- Second C-row `C₂`. -/
def C2 : SieveRow := ⟨534040 / 10 ^ 6, 435 / 10 ^ 3, 210 / 10 ^ 3⟩

/-- Third C-row `C₃`. -/
def C3 : SieveRow := ⟨535192 / 10 ^ 6, 440 / 10 ^ 3, 200 / 10 ^ 3⟩

/-- Fourth C-row `C₄`. -/
def C4 : SieveRow := ⟨537470 / 10 ^ 6, 450 / 10 ^ 3, 185 / 10 ^ 3⟩

/-- Fifth C-row `C₅`. -/
def C5 : SieveRow := ⟨541220 / 10 ^ 6, 465 / 10 ^ 3, 160 / 10 ^ 3⟩

/-- List of the five C-rows `[C1, C2, C3, C4, C5]`. -/
def cRows : List SieveRow := [C1, C2, C3, C4, C5]

theorem C1_I_pos : 0 < C1.I := by
  simp only [SieveRow.I, C1]
  norm_num

theorem C2_I_pos : 0 < C2.I := by
  simp only [SieveRow.I, C2]
  norm_num

theorem C3_I_pos : 0 < C3.I := by
  simp only [SieveRow.I, C3]
  norm_num

theorem C4_I_pos : 0 < C4.I := by
  simp only [SieveRow.I, C4]
  norm_num

theorem C5_I_pos : 0 < C5.I := by
  simp only [SieveRow.I, C5]
  norm_num

theorem C1_T_gt_half : 1 / 2 < C1.T := by
  simp only [C1]
  norm_num

theorem C2_T_gt_half : 1 / 2 < C2.T := by
  simp only [C2]
  norm_num

theorem C3_T_gt_half : 1 / 2 < C3.T := by
  simp only [C3]
  norm_num

theorem C4_T_gt_half : 1 / 2 < C4.T := by
  simp only [C4]
  norm_num

theorem C5_T_gt_half : 1 / 2 < C5.T := by
  simp only [C5]
  norm_num

/-- Every C-row satisfies `0 < r.I`. -/
theorem cRows_I_pos : ∀ r ∈ cRows, 0 < r.I := by
  intro r hr
  rcases (by simpa [cRows] using hr :
      r = C1 ∨ r = C2 ∨ r = C3 ∨ r = C4 ∨ r = C5) with
    rfl | rfl | rfl | rfl | rfl
  · exact C1_I_pos
  · exact C2_I_pos
  · exact C3_I_pos
  · exact C4_I_pos
  · exact C5_I_pos

/-- Every C-row satisfies `1 / 2 < r.T`. -/
theorem cRows_T_gt_half : ∀ r ∈ cRows, 1 / 2 < r.T := by
  intro r hr
  rcases (by simpa [cRows] using hr :
      r = C1 ∨ r = C2 ∨ r = C3 ∨ r = C4 ∨ r = C5) with
    rfl | rfl | rfl | rfl | rfl
  · exact C1_T_gt_half
  · exact C2_T_gt_half
  · exact C3_T_gt_half
  · exact C4_T_gt_half
  · exact C5_T_gt_half

/-- Construction-Proposition 11.3(4)(d): `T₈₁ < T_{C₁}`. -/
theorem T81Q_lt_C1_T : T81Q < C1.T := by
  simp only [C1, T81Q]
  norm_num

theorem T81R_lt_C1_T : T81R < (C1.T : ℝ) := by
  unfold T81R
  exact_mod_cast T81Q_lt_C1_T

/-! ## 4. Shell classification (`RowClass` and `classifyShell`) -/

/-- Row class assigned to a shell `(b, l)` in Construction-Proposition 11.3(3). -/
inductive RowClass where
  | free
  | S (i : ℕ)
  | C (i : ℕ)
  | endRow
  deriving DecidableEq, Repr

/-- Piecewise shell classification `σ_b(l)` for `s = l + b` at Liu's exact breakpoints
`6379, 6460, 6464, 6478, 6492, 6520, 6566` (Construction-Proposition 11.3(3), p. 111). -/
def classifyShell (b l : ℕ) : RowClass :=
  let s := l + b
  if s ≤ 6379 then RowClass.free
  else if s ≤ 6460 then RowClass.S (s - 6379)
  else if s ≤ 6464 then RowClass.C 1
  else if s ≤ 6478 then RowClass.C 2
  else if s ≤ 6492 then RowClass.C 3
  else if s ≤ 6520 then RowClass.C 4
  else if s ≤ 6566 then RowClass.C 5
  else RowClass.endRow

theorem classifyShell_eq_free_iff (b l : ℕ) :
    classifyShell b l = RowClass.free ↔ l + b ≤ 6379 := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_eq_S_iff (b l i : ℕ) :
    classifyShell b l = RowClass.S i ↔ 6379 < l + b ∧ l + b ≤ 6460 ∧ i = l + b - 6379 := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_S_range {b l i : ℕ} (h : classifyShell b l = RowClass.S i) :
    1 ≤ i ∧ i ≤ 81 := by
  rw [classifyShell_eq_S_iff] at h
  omega

theorem classifyShell_eq_C1_iff (b l : ℕ) :
    classifyShell b l = RowClass.C 1 ↔ 6460 < l + b ∧ l + b ≤ 6464 := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_eq_C2_iff (b l : ℕ) :
    classifyShell b l = RowClass.C 2 ↔ 6464 < l + b ∧ l + b ≤ 6478 := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_eq_C3_iff (b l : ℕ) :
    classifyShell b l = RowClass.C 3 ↔ 6478 < l + b ∧ l + b ≤ 6492 := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_eq_C4_iff (b l : ℕ) :
    classifyShell b l = RowClass.C 4 ↔ 6492 < l + b ∧ l + b ≤ 6520 := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_eq_C5_iff (b l : ℕ) :
    classifyShell b l = RowClass.C 5 ↔ 6520 < l + b ∧ l + b ≤ 6566 := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_eq_endRow_iff (b l : ℕ) :
    classifyShell b l = RowClass.endRow ↔ 6566 < l + b := by
  unfold classifyShell
  dsimp only
  split_ifs <;> simp <;> omega

theorem classifyShell_C_range {b l i : ℕ} (h : classifyShell b l = RowClass.C i) :
    1 ≤ i ∧ i ≤ 5 := by
  unfold classifyShell at h
  dsimp only at h
  split_ifs at h <;> simp at h <;> omega

private theorem shell_mul_hStepQ_le {b l k : ℕ} {q : ℚ}
    (hs : l + b ≤ k) (hk : (k : ℚ) * hStepQ ≤ q) :
    ((l + b : ℕ) : ℚ) * hStepQ ≤ q := by
  have hq : ((l + b : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_right hq hStepQ_pos.le).trans hk

theorem classifyShell_free_le_P0Q {b l : ℕ} (h : classifyShell b l = RowClass.free) :
    ((l + b : ℕ) : ℚ) * hStepQ ≤ P0Q := by
  rw [classifyShell_eq_free_iff] at h
  exact shell_mul_hStepQ_le h (by norm_num [P0Q, hStepQ, YQ])

theorem classifyShell_C1_le_T {b l : ℕ} (h : classifyShell b l = RowClass.C 1) :
    ((l + b : ℕ) : ℚ) * hStepQ ≤ C1.T := by
  rw [classifyShell_eq_C1_iff] at h
  exact shell_mul_hStepQ_le h.2 (by simp only [C1]; norm_num [hStepQ, YQ])

theorem classifyShell_C2_le_T {b l : ℕ} (h : classifyShell b l = RowClass.C 2) :
    ((l + b : ℕ) : ℚ) * hStepQ ≤ C2.T := by
  rw [classifyShell_eq_C2_iff] at h
  exact shell_mul_hStepQ_le h.2 (by simp only [C2]; norm_num [hStepQ, YQ])

theorem classifyShell_C3_le_T {b l : ℕ} (h : classifyShell b l = RowClass.C 3) :
    ((l + b : ℕ) : ℚ) * hStepQ ≤ C3.T := by
  rw [classifyShell_eq_C3_iff] at h
  exact shell_mul_hStepQ_le h.2 (by simp only [C3]; norm_num [hStepQ, YQ])

theorem classifyShell_C4_le_T {b l : ℕ} (h : classifyShell b l = RowClass.C 4) :
    ((l + b : ℕ) : ℚ) * hStepQ ≤ C4.T := by
  rw [classifyShell_eq_C4_iff] at h
  exact shell_mul_hStepQ_le h.2 (by simp only [C4]; norm_num [hStepQ, YQ])

theorem classifyShell_C5_le_T {b l : ℕ} (h : classifyShell b l = RowClass.C 5) :
    ((l + b : ℕ) : ℚ) * hStepQ ≤ C5.T := by
  rw [classifyShell_eq_C5_iff] at h
  exact shell_mul_hStepQ_le h.2 (by simp only [C5]; norm_num [hStepQ, YQ])

/-- Construction-Proposition 11.3(4)(c): `(l + b) * h > 0.541220` iff `classifyShell b l = endRow`. -/
theorem classifyShell_endRow_iff_gt_541220 (b l : ℕ) :
    classifyShell b l = RowClass.endRow ↔
      (541220 : ℚ) / 1000000 < ((l + b : ℕ) : ℚ) * hStepQ := by
  rw [classifyShell_eq_endRow_iff]
  constructor
  · intro hs
    have hs' : 6567 ≤ l + b := hs
    have hq : (6567 : ℚ) ≤ ((l + b : ℕ) : ℚ) := by exact_mod_cast hs'
    have hmul : (6567 : ℚ) * hStepQ ≤ ((l + b : ℕ) : ℚ) * hStepQ :=
      mul_le_mul_of_nonneg_right hq hStepQ_pos.le
    linarith [shell_6566_gt_541220.2, hmul]
  · intro hlt
    by_contra hle
    have hs : l + b ≤ 6566 := by omega
    have hq : ((l + b : ℕ) : ℚ) ≤ (6566 : ℚ) := by exact_mod_cast hs
    have hmul : ((l + b : ℕ) : ℚ) * hStepQ ≤ (6566 : ℚ) * hStepQ :=
      mul_le_mul_of_nonneg_right hq hStepQ_pos.le
    linarith [shell_6566_gt_541220.1, hmul]

#print axioms hStepQ_eq
#print axioms XprimeQ_eq
#print axioms X0Q_eq
#print axioms tau94Q_lt_XprimeQ
#print axioms XprimeQ_lt_XQ
#print axioms P0Q_div_hStepQ_bounds
#print axioms shell_6566_gt_541220
#print axioms cRows_I_pos
#print axioms cRows_T_gt_half
#print axioms T81Q_lt_C1_T
#print axioms classifyShell_eq_free_iff
#print axioms classifyShell_eq_S_iff
#print axioms classifyShell_eq_C1_iff
#print axioms classifyShell_eq_C2_iff
#print axioms classifyShell_eq_C3_iff
#print axioms classifyShell_eq_C4_iff
#print axioms classifyShell_eq_C5_iff
#print axioms classifyShell_eq_endRow_iff
#print axioms classifyShell_endRow_iff_gt_541220

end TwinPrimes.H1Record156
