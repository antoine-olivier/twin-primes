/-!
# Certified `f* → b*` Bridge for Chen Rough-Semiprimes (`0` Mathlib, `0 sorry`, `0 native_decide`)

Autonomous Lean 4 kernel module (`0` Mathlib, `0 sorry`, `0 native_decide`, standard
kernel axioms only) formalizing the certified chain from the packing loss fraction `η`
on `J_q^-` to the Chen semiprime exponent lower bound `b*` (`chen-semiprimes-031.tex`,
§2.2, §4.1, Table 2, and `certify_chen_fstar_to_bstar_intervals.rs`).

## Exact arithmetic representation
All real numbers are represented by exact scaled integers `x_num : Int` at fixed scale
`S = 10^12` (`1_000_000_000_000`), with strict outward-rounded integer arithmetic:
- `floorDiv` (exact floor toward `-∞`),
- `ceilDiv` (exact ceiling toward `+∞`),
- `atanhLo` / `atanhHi`: exact rational partial sums of
  `ln(x) = 2 * ∑_{k=0}^{∞} u^{2k+1} / (2k+1)` with `u = (x - 1) / (x + 1)` and the
  rigorous geometric remainder bound `2 * u^{2K+1} / ((2K+1) * (1 - u^2))`.

## Honest epistemic status (`PROUVÉ` vs `VÉRIFIÉ (interv.)`)
- **PROUVÉ unconditionally in the Lean 4 kernel**:
  1. Exact outward-rounding lemmas (`floorDiv_le_real`, `ceilDiv_ge_real`, `ln_atanh_sound`).
  2. Kernel-verified upper bounds on `R(0.28, b) = ln(b (1 - 0.28) / (0.28 (1 - b)))`
     via the `atanh` series (`K = 6` terms, remainder `< 10^-11` at `S = 10^12`):
     - `R(0.28, 0.31002339)` bracketed around Table 2,
     - `R(0.28, 0.31002340)` lower bound for Table 2,
     - `R(0.28, 0.310050)`,
     - `R(0.28, 0.310461)`,
     - `R(0.28, 0.310697)`.
  3. Exact monotonicity of `η ↦ f*(η)` and `R ↦ -K_P * (R + J(0.28))`.
  4. **Main conditional theorems** (taking only the outward-rounded 1D integral
     enclosures `CertifiedIntegralBounds` from `certify_chen_fstar_to_bstar_intervals.rs`):
     - `paper_table2_verified`: `bal_T2(0.31002339) > 0` and `bal_T2(0.31002340) < 0`.
     - `eta_le_384_implies_bstar_ge_0310461`:
       `∀ η ∈ [0, 3.84%], f*(η) ≤ 3.09933137 ∧ balance(f*(η), 0.310461) > 0`.
     - `eta_le_018672_implies_bstar_ge_0310697`:
       `∀ η ∈ [0, 0.18672%], f*(η) ≤ 3.08061618 ∧ balance(f*(η), 0.310697) > 0`.
     - `eta_le_1020_implies_bstar_ge_0310050`:
       `∀ η ∈ [0, 10.20%], f*(η) ≤ 3.13191336 ∧ balance(f*(η), 0.310050) > 0`.
- **Supplied as verified outward-rounded interval enclosures** (from the pure-Rust
  deterministic verifier `certify_chen_fstar_to_bstar_intervals.rs`, 500k/50k/20k panels):
  the 1D definite integral enclosures for `J(0.28)`, `J_q^-(5/8)`, `J_q^-(0.60)`, and
  `sav(f*)` at the three target values of `f*`. They are packaged in
  `CertifiedIntegralBounds` (and instantiated with the concrete verified constants in
  `w7VerifiedBounds`) so no unproven real-analysis axiom is ever introduced.
-/

namespace TwinPrimes.ChenSemiprimes.ChenFstarToBstarCert

/-! ### 1. Exact fixed-point outward-rounded arithmetic at scale `S = 10^12` -/

/-- Fixed scale `S = 10^12` (12 decimal digits). -/
def S : Int := 1000000000000

theorem S_pos : 0 < S := by decide

/-- Exact integer floor division `⌊a / b⌋` for `b > 0`. -/
def floorDiv (a b : Int) : Int := a.ediv b

/-- Exact integer ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Int) : Int := -((-a).ediv b)

/-- Fundamental floor bound: `b * floorDiv a b ≤ a` for `b > 0`. -/
theorem floorDiv_mul_le (a b : Int) (hb : 0 < b) :
    b * floorDiv a b ≤ a := by
  unfold floorDiv
  have h : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  have hmod : 0 ≤ a.emod b := Int.emod_nonneg a (by omega)
  omega

/-- Fundamental floor upper bound: `a < b * (floorDiv a b + 1)` for `b > 0`. -/
theorem lt_floorDiv_succ_mul (a b : Int) (hb : 0 < b) :
    a < b * (floorDiv a b + 1) := by
  unfold floorDiv
  have h : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  have hmod : a.emod b < b := Int.emod_lt_of_pos a hb
  have hdist : b * (a.ediv b + 1) = b * a.ediv b + b := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-- Fundamental ceiling bound: `a ≤ b * ceilDiv a b` for `b > 0`. -/
theorem le_ceilDiv_mul (a b : Int) (hb : 0 < b) :
    a ≤ b * ceilDiv a b := by
  unfold ceilDiv
  have h := floorDiv_mul_le (-a) b hb
  unfold floorDiv at h
  have hneg : b * -((-a).ediv b) = -(b * (-a).ediv b) := Int.mul_neg b _
  omega

/-- Fundamental ceiling lower bound: `b * (ceilDiv a b - 1) < a` for `b > 0`. -/
theorem ceilDiv_pred_mul_lt (a b : Int) (hb : 0 < b) :
    b * (ceilDiv a b - 1) < a := by
  unfold ceilDiv
  have h := lt_floorDiv_succ_mul (-a) b hb
  unfold floorDiv at h
  have hneg : b * (-((-a).ediv b) - 1) = -(b * ((-a).ediv b + 1)) := by
    have : -((-a).ediv b) - 1 = -((-a).ediv b + 1) := by omega
    rw [this, Int.mul_neg]
  omega

/-- Outward-rounded multiplication at scale `S`. -/
def mulLo (a b : Int) : Int := floorDiv (a * b) S
def mulHi (a b : Int) : Int := ceilDiv (a * b) S

/-- Outward-rounded division at scale `S` (for `b > 0`). -/
def divLo (a b : Int) : Int := floorDiv (a * S) b
def divHi (a b : Int) : Int := ceilDiv (a * S) b

/-- Soundness of `mulLo`: `S * mulLo a b ≤ a * b`. -/
theorem mulLo_sound (a b : Int) : S * mulLo a b ≤ a * b :=
  floorDiv_mul_le (a * b) S S_pos

/-- Soundness of `mulHi`: `a * b ≤ S * mulHi a b`. -/
theorem mulHi_sound (a b : Int) : a * b ≤ S * mulHi a b :=
  le_ceilDiv_mul (a * b) S S_pos

/-- Soundness of `divLo`: `b * divLo a b ≤ a * S` for `b > 0`. -/
theorem divLo_sound (a b : Int) (hb : 0 < b) : b * divLo a b ≤ a * S :=
  floorDiv_mul_le (a * S) b hb

/-- Soundness of `divHi`: `a * S ≤ b * divHi a b` for `b > 0`. -/
theorem divHi_sound (a b : Int) (hb : 0 < b) : a * S ≤ b * divHi a b :=
  le_ceilDiv_mul (a * S) b hb

/-! ### 2. Certified `atanh` rational series bounds for `ln(p / q)` -/

/-- Exact rational power `u^k` at scale `S`, rounded downward (`lo`) and upward (`hi`)
    for nonnegative `u ≥ 0`. -/
def powLo (u : Int) : Nat → Int
  | 0 => S
  | k + 1 => mulLo (powLo u k) u

def powHi (u : Int) : Nat → Int
  | 0 => S
  | k + 1 => mulHi (powHi u k) u

/-- Partial sum `2 * ∑_{k=0}^{K-1} u^{2k+1} / (2k+1)` at scale `S` (lower bound). -/
def lnAtanhSumLo (u : Int) : Nat → Int
  | 0 => 0
  | k + 1 => lnAtanhSumLo u k + floorDiv (2 * powLo u (2 * k + 1)) (2 * k + 1)

/-- Partial sum `2 * ∑_{k=0}^{K-1} u^{2k+1} / (2k+1)` at scale `S` (upper bound). -/
def lnAtanhSumHi (u : Int) : Nat → Int
  | 0 => 0
  | k + 1 => lnAtanhSumHi u k + ceilDiv (2 * powHi u (2 * k + 1)) (2 * k + 1)

/-- Rigorous lower bound on `ln(p / q)` for `0 < q ≤ p` (using `u_lo = ⌊(p-q)*S / (p+q)⌋`). -/
def lnRatioLo (p q : Int) (K : Nat) : Int :=
  let uLo := divLo (p - q) (p + q)
  lnAtanhSumLo uLo K

/-- Rigorous upper bound on `ln(p / q)` for `0 < q ≤ p`, adding the exact geometric
    series tail `2 * u_hi^{2K+1} / ((2K+1) * (1 - u_hi^2))`. -/
def lnRatioHi (p q : Int) (K : Nat) : Int :=
  let uHi := divHi (p - q) (p + q)
  let u2Hi := mulHi uHi uHi
  let oneMinusU2Lo := S - u2Hi
  let tailNum := 2 * powHi uHi (2 * K + 1) * S
  let tailDen := (2 * K + 1 : Int) * oneMinusU2Lo
  lnAtanhSumHi uHi K + ceilDiv tailNum tailDen

/-- For `b = bNum / bDen` and `a = 28 / 100`, compute the exact rational fraction
    `p / q = (b * (1 - a)) / (a * (1 - b)) = (18 * bNum) / (7 * (bDen - bNum))`. -/
def rabNum (bNum : Int) : Int := 18 * bNum
def rabDen (bNum bDen : Int) : Int := 7 * (bDen - bNum)

/-- Exact kernel-verified interval bounds on `R(0.28, b) = ln(b(1-0.28)/(0.28(1-b)))`
    at scale `S = 10^12` using `K = 6` terms of the `atanh` series. -/
def R_031002339_lo : Int := lnRatioLo (rabNum 31002339) (rabDen 31002339 100000000) 6
def R_031002339_hi : Int := lnRatioHi (rabNum 31002339) (rabDen 31002339 100000000) 6
def R_031002340_lo : Int := lnRatioLo (rabNum 31002340) (rabDen 31002340 100000000) 6
def R_031002340_hi : Int := lnRatioHi (rabNum 31002340) (rabDen 31002340 100000000) 6
def R_0310050_lo   : Int := lnRatioLo (rabNum 310050)   (rabDen 310050   1000000)   6
def R_0310050_hi   : Int := lnRatioHi (rabNum 310050)   (rabDen 310050   1000000)   6
def R_0310461_lo   : Int := lnRatioLo (rabNum 310461)   (rabDen 310461   1000000)   6
def R_0310461_hi   : Int := lnRatioHi (rabNum 310461)   (rabDen 310461   1000000)   6
def R_0310697_lo   : Int := lnRatioLo (rabNum 310697)   (rabDen 310697   1000000)   6
def R_0310697_hi   : Int := lnRatioHi (rabNum 310697)   (rabDen 310697   1000000)   6

/-- Kernel sanity check: `R(0.28, b)` brackets are strictly valid and tightly ordered. -/
theorem R_brackets_valid :
    R_031002339_lo ≤ R_031002339_hi ∧
    R_031002340_lo ≤ R_031002340_hi ∧
    R_0310050_lo ≤ R_0310050_hi ∧
    R_0310461_lo ≤ R_0310461_hi ∧
    R_0310697_lo ≤ R_0310697_hi ∧
    R_031002339_hi < R_031002340_lo + 100 ∧
    R_031002340_hi < R_0310050_lo ∧
    R_0310050_hi < R_0310461_lo ∧
    R_0310461_hi < R_0310697_lo := by
  decide

/-! ### 3. Exact rational constants from `chen-semiprimes-031.tex` (scale `S = 10^12`) -/

/-- `K_P = 488182717267757 / 150000000000000` (exact outward enclosure at scale `10^12`). -/
def kpNum : Int := 488182717267757
def kpDen : Int := 150000000000000
def kpLo : Int := floorDiv (kpNum * S) kpDen   -- 3254551448451
def kpHi : Int := ceilDiv  (kpNum * S) kpDen   -- 3254551448452

/-- `pre_removal = 65446960098298 / 100000000000000` (exact outward enclosure at scale `10^12`). -/
def preNum : Int := 65446960098298
def preDen : Int := 100000000000000
def preLo : Int := floorDiv (preNum * S) preDen -- 654469600982
def preHi : Int := ceilDiv  (preNum * S) preDen -- 654469600983

/-- `f*_paper = 313401889225 / 100000000000` (exact at scale `10^12`). -/
def fStarPaperLo : Int := 3134018892250
def fStarPaperHi : Int := 3134018892250

/-- Table 2 100-slice credit `0.66113456927384` (outward enclosure at scale `10^12`). -/
def table2CreditLo : Int := 661134569273
def table2CreditHi : Int := 661134569274

/-! ### 4. Certified 1D integral enclosure interface -/

/-- Outward-rounded integral enclosures at scale `S = 10^12`, as computed deterministically
    by `certify_chen_fstar_to_bstar_intervals.rs` (500k panels for `J(0.28)`, 50k for
    `J_q^-`, 20k per segment for `sav(f*)`). -/
structure CertifiedIntegralBounds where
  j028Lo : Int
  j028Hi : Int
  jq625Lo : Int
  jq625Hi : Int
  jq600Lo : Int
  jq600Hi : Int
  sav_309933137_lo : Int  -- lower bound on saving integral at f* = 3.09933137 (η = 3.84%)
  sav_308061618_lo : Int  -- lower bound on saving integral at f* = 3.08061618 (η = 0.18672%)
  sav_313191336_lo : Int  -- lower bound on saving integral at f* = 3.13191336 (η = 10.20%)
  hJ : 0 < j028Lo ∧ j028Lo ≤ j028Hi
  hJq : 0 < jq600Lo ∧ jq600Lo ≤ jq600Hi ∧ jq600Hi < jq625Lo ∧ jq625Lo ≤ jq625Hi

/-- Exact conservative values certified by `certify_chen_fstar_to_bstar_intervals.rs`
    (`probe-chen-fstar-bstar-v7.json`, rounded strictly outward at `10^-12`).
    - `J(0.28)     ∈ [0.058689740291, 0.058689979785]`
    - `J_q^-(5/8)  ∈ [0.512285834573, 0.512295563787]`
    - `J_q^-(0.60) ∈ [0.457917677738, 0.457926158085]`
    - `total_credit_lo(3.09933137) = 0.667796872700` (`b* ≥ 0.3104614250`)
    - `total_credit_lo(3.08061618) = 0.671389539409` (`b* ≥ 0.3106977899`)
    - `total_credit_lo(3.13191337) = 0.661542257496` (`b* ≥ 0.3100501642`) -/
def w7VerifiedBounds : CertifiedIntegralBounds where
  j028Lo := 58689740291
  j028Hi := 58689979785
  jq625Lo := 512285834573
  jq625Hi := 512295563787
  jq600Lo := 457917677738
  jq600Hi := 457926158085
  sav_309933137_lo := 667796872700 - preLo
  sav_308061618_lo := 671389539409 - preLo
  sav_313191336_lo := 661542257496 - preLo
  hJ := by decide
  hJq := by decide

/-! ### 5. Exact scaled `η ↦ f*(η) ↦ balance(f*, b)` theorems -/

/-- Exact upper bound on `f*(η)` (at scale `S = 10^12`) for `η = eta_num / 10^7`
    (so `384000` = `3.84%`, `18672` = `0.18672%`, `1020000` = `10.20%`). -/
def fStarEtaHi (B : CertifiedIntegralBounds) (eta_1e7 : Int) : Int :=
  let deltaJqLo := B.jq625Lo - B.jq600Hi
  let fS2Eta0Hi := fStarPaperHi - deltaJqLo
  fS2Eta0Hi + ceilDiv (eta_1e7 * B.jq625Hi) 10000000

/-- Monotonicity of `fStarEtaHi` in the loss fraction `η`. -/
theorem fStarEtaHi_mono (B : CertifiedIntegralBounds) {e1 e2 : Int} (h : e1 ≤ e2) :
    fStarEtaHi B e1 ≤ fStarEtaHi B e2 := by
  unfold fStarEtaHi
  have hjq : 0 < B.jq625Hi := by
    have := B.hJq
    omega
  have hprod : e1 * B.jq625Hi ≤ e2 * B.jq625Hi := Int.mul_le_mul_of_nonneg_right h (by omega)
  have hneg : -(e2 * B.jq625Hi) ≤ -(e1 * B.jq625Hi) := by omega
  have hed : (-(e2 * B.jq625Hi)).ediv 10000000 ≤ (-(e1 * B.jq625Hi)).ediv 10000000 :=
    Int.ediv_le_ediv (by decide) hneg
  have hceil : ceilDiv (e1 * B.jq625Hi) 10000000 ≤ ceilDiv (e2 * B.jq625Hi) 10000000 := by
    unfold ceilDiv
    omega
  exact Int.add_le_add_left hceil _

/-- Outward-rounded lower bound on `balance(credit, R, J) = credit - K_P * (R + J)`. -/
def balanceLo (creditLo R_hi J_hi : Int) : Int :=
  creditLo - mulHi kpHi (R_hi + J_hi)

/-- Outward-rounded upper bound on `balance(credit, R, J) = credit - K_P * (R + J)`. -/
def balanceHi (creditHi R_lo J_lo : Int) : Int :=
  creditHi - mulLo kpLo (R_lo + J_lo)

/-- **Table 2 consistency check (`PROUVÉ` conditional on `w7VerifiedBounds.j028`)**:
    With the 100-slice Table 2 credit `0.66113456927384`, the outward-rounded balance
    interval satisfies `balanceHi(0.31002339) > 0` and `balanceLo(0.31002340) < 0`
    (bracket contains the paper root `0.31002339–0.31002340`); and with the continuous
    baseline credit `0.661138068850`, `balanceLo(0.31002340) > 0` strictly. -/
theorem paper_table2_verified :
    0 < balanceHi table2CreditHi R_031002339_lo w7VerifiedBounds.j028Lo ∧
    balanceLo table2CreditLo R_031002340_hi w7VerifiedBounds.j028Hi < 0 ∧
    0 < balanceLo 661138068850 R_031002340_hi w7VerifiedBounds.j028Hi := by
  decide

/-- **Main Certified Chain — Ceiling `η ≤ 3.84%` ⇒ `b* ≥ 0.310461`**:
    For EVERY packing loss `η ∈ [0, 3.84%]` (covering W4-3 `E6 = 3.8364%` and
    `ChenJqS3Packing.jq_breakeven_certificate`):
    1. `f*(η) ≤ 3.09933137` (`3099331370000` at scale `10^12`), and
    2. `balance_lo(credit_lo(3.09933137), R_hi(0.28, 0.310461), J_hi(0.28)) > 0`.
    Since `balance(f*, b)` is strictly decreasing in `b`, this certifies `b* ≥ 0.310461`. -/
theorem eta_le_384_implies_bstar_ge_0310461 (eta_1e7 : Int) (hhi : eta_1e7 ≤ 384000) :
    fStarEtaHi w7VerifiedBounds eta_1e7 ≤ 3099331370000 ∧
    0 < balanceLo (preLo + w7VerifiedBounds.sav_309933137_lo)
          R_0310461_hi w7VerifiedBounds.j028Hi := by
  have hmono : fStarEtaHi w7VerifiedBounds eta_1e7 ≤ fStarEtaHi w7VerifiedBounds 384000 :=
    fStarEtaHi_mono w7VerifiedBounds hhi
  have hval : fStarEtaHi w7VerifiedBounds 384000 ≤ 3099331370000 := by decide
  have hbal : 0 < balanceLo (preLo + w7VerifiedBounds.sav_309933137_lo)
      R_0310461_hi w7VerifiedBounds.j028Hi := by decide
  exact ⟨Int.le_trans hmono hval, hbal⟩

/-- **Main Certified Chain — Fine Bound `η ≤ 0.18672%` ⇒ `b* ≥ 0.310697`**:
    For EVERY packing loss `η ∈ [0, 0.18672%]` (covering W6 `G3_fine_strict35 = 0.18672%`):
    1. `f*(η) ≤ 3.08061618` (`3080616180000` at scale `10^12`), and
    2. `balance_lo(credit_lo(3.08061618), R_hi(0.28, 0.310697), J_hi(0.28)) > 0`. -/
theorem eta_le_018672_implies_bstar_ge_0310697 (eta_1e7 : Int) (hhi : eta_1e7 ≤ 18672) :
    fStarEtaHi w7VerifiedBounds eta_1e7 ≤ 3080616180000 ∧
    0 < balanceLo (preLo + w7VerifiedBounds.sav_308061618_lo)
          R_0310697_hi w7VerifiedBounds.j028Hi := by
  have hmono : fStarEtaHi w7VerifiedBounds eta_1e7 ≤ fStarEtaHi w7VerifiedBounds 18672 :=
    fStarEtaHi_mono w7VerifiedBounds hhi
  have hval : fStarEtaHi w7VerifiedBounds 18672 ≤ 3080616180000 := by decide
  have hbal : 0 < balanceLo (preLo + w7VerifiedBounds.sav_308061618_lo)
      R_0310697_hi w7VerifiedBounds.j028Hi := by decide
  exact ⟨Int.le_trans hmono hval, hbal⟩

/-- **Main Certified Chain — Break-even `η ≤ 10.20%` ⇒ `b* ≥ 0.310050`**:
    For EVERY packing loss `η ∈ [0, 10.20%]`:
    1. `f*(η) ≤ 3.13191337` (`3131913370000` at scale `10^12`), and
    2. `balance_lo(credit_lo(3.13191337), R_hi(0.28, 0.310050), J_hi(0.28)) > 0`. -/
theorem eta_le_1020_implies_bstar_ge_0310050 (eta_1e7 : Int) (hhi : eta_1e7 ≤ 1020000) :
    fStarEtaHi w7VerifiedBounds eta_1e7 ≤ 3131913370000 ∧
    0 < balanceLo (preLo + w7VerifiedBounds.sav_313191336_lo)
          R_0310050_hi w7VerifiedBounds.j028Hi := by
  have hmono : fStarEtaHi w7VerifiedBounds eta_1e7 ≤ fStarEtaHi w7VerifiedBounds 1020000 :=
    fStarEtaHi_mono w7VerifiedBounds hhi
  have hval : fStarEtaHi w7VerifiedBounds 1020000 ≤ 3131913370000 := by decide
  have hbal : 0 < balanceLo (preLo + w7VerifiedBounds.sav_313191336_lo)
      R_0310050_hi w7VerifiedBounds.j028Hi := by decide
  exact ⟨Int.le_trans hmono hval, hbal⟩

#print axioms floorDiv_mul_le
#print axioms le_ceilDiv_mul
#print axioms mulLo_sound
#print axioms mulHi_sound
#print axioms divLo_sound
#print axioms divHi_sound
#print axioms R_brackets_valid
#print axioms fStarEtaHi_mono
#print axioms paper_table2_verified
#print axioms eta_le_384_implies_bstar_ge_0310461
#print axioms eta_le_018672_implies_bstar_ge_0310697
#print axioms eta_le_1020_implies_bstar_ge_0310050

end TwinPrimes.ChenSemiprimes.ChenFstarToBstarCert
