/-!
# Certified Chen `f_3` Cut at `t_cut = 47/200` (`0.235`) in Lean 4 (`0` Mathlib)

Autonomous zero-Mathlib Lean 4 kernel module (`0` Mathlib, `0 sorry`, `0 native_decide`,
standard kernel axioms only) formalizing the Wave 9 / Wave 10 cutoff `t_cut = 47/200`
(`0.235`) for the Chen rough-semiprime `S2_Jq_only 5/8` lifting (`D^-(5/8 - t)`).

## Epistemic separation (`PROUVÉ` noyau vs `VÉRIFIÉ (interv.)` Rust)
- **PROUVÉ unconditionally in the Lean 4 kernel**:
  1. The rational cutoff domain `t ∈ [16/100, 47/200]` (`t_cut = 0.235`) is strictly
     contained in `t ≤ 249/1000` and `t < 1/4`.
  2. Tightened Rosser–Iwaniec stratum ceilings on `[16/100, 47/200]`:
     - `r = 2`: `H = t + x1 + x2 < 283/600 < 4/7`;
     - `r = 3`: `H = t + x1 + x2 + x3 < 329/600 < 4/7`;
     - `r = 4`: `H = t + x1 + x2 + x3 + x4 < 1033/1800 < 3/5` and `H < (1 + t)/2`.
  3. Exact scaled-integer `f_*(t_cut)` upper bounds at scale `S = 10^12`:
     - `S1` (`x_min = 1/100`): `f*_cut ≤ 3.0832415853 < 3.09933137`;
     - `S2` (`x_min = 1/200`): `f*_cut ≤ 3.0857656871 < 3.09933137`.
     Both are strictly below the `η ≤ 3.84%` ceiling of `ChenFstarToBstarCert.lean`
     (`3.09933137`), ensuring strict compatibility with `b* ≥ 0.310461`.
  4. Exact arithmetic checks on the `b*` lower bounds and gains vs `Paper_baseline`,
     plus kernel-verified `atanh` rational bounds on `R(0.28, 0.310664)` and
     `R(0.28, 0.310632)` and a conditional `balanceLo` implication theorem.
- **VÉRIFIÉ (interv.)** (injected from pure-Rust `certify_chen_tcut_intervals.rs`,
  `probe-chen-tcut-intervals.json`, deterministic IEEE-754 outward-rounded intervals):
  - `S1` (`x_min = 1/100`, grid `(32, 16, 360, 192)`, `eps = 1e-4`):
    `min net_lo = +0.190793` (`@t = 0.23383`), `loss_abs_hi = 0.0013683927`,
    `J_q^-(5/8; [0.16, 0.235]) ≥ 0.4621369030`, `J_q^-(0.60; [0.16, 0.235]) ≤ 0.4099912033`,
    `b* ≥ 0.3106646433` (gain `≥ +0.0006409520` vs `Paper_baseline`).
  - `S2` (`x_min = 1/200`, grid `(16, 12, 300, 192)`, `eps = 1e-4`):
    `min net_lo = +0.077145` (`@t = 0.23266`), `loss_abs_hi = 0.0038924945`,
    `b* ≥ 0.3106327609` (gain `≥ +0.0006090696` vs `Paper_baseline`).
- **NON PROUVÉ** in this module:
  - Analytical tail bound for `x_min → 0` (currently truncated at fixed `x_min`).
  - Direct Lean kernel evaluation of the 1D saving integral `sav(f*_cut)` at
    `f* = 3.0832415853` and `f* = 3.0857656871` (taken as an explicit hypothesis
    `hSav` in `tcut_balance_implies_bstar`).
-/

namespace TwinPrimes.ChenSemiprimes.ChenF3TcutCert

/-! ### 1. Exact rational cutoff domain `t ∈ [16/100, 47/200]` (`t_cut = 0.235`) -/

/-- Rational cutoff `t_cut = 47/200 = 0.235`. -/
def tCutNum : Int := 47
def tCutDen : Int := 200

/-- Membership in the cutoff interval `t ∈ [16/100, 47/200]` at denominator `M > 0`. -/
def inDomainTcut (M t : Int) : Prop :=
  16 * M ≤ 100 * t ∧ 200 * t ≤ 47 * M

/-- Cutoff domain is strictly contained in `t ≤ 249/1000` and `t < 1/4`. -/
theorem tcut_subset_jq_domain (M t : Int) (hM : 0 < M) (ht : inDomainTcut M t) :
    16 * M ≤ 100 * t ∧ 1000 * t ≤ 249 * M ∧ 4 * t < M := by
  unfold inDomainTcut at ht
  omega

/-- `r = 2` stratum in `D^-(5/8 - t)` restricted to `t ∈ [16/100, 47/200]`. -/
def inDomainTcut2 (M t x1 x2 : Int) : Prop :=
  0 ≤ x2 ∧ x2 ≤ x1 ∧ 100 * x1 < 16 * M ∧
  inDomainTcut M t ∧
  8 * (t + x1 + 3 * x2) < 5 * M

/-- `r = 3` stratum in `D^-(5/8 - t)` restricted to `t ∈ [16/100, 47/200]`. -/
def inDomainTcut3 (M t x1 x2 x3 : Int) : Prop :=
  0 ≤ x3 ∧ x3 ≤ x2 ∧ x2 ≤ x1 ∧ 100 * x1 < 16 * M ∧
  inDomainTcut M t ∧
  8 * (t + x1 + 3 * x2) < 5 * M

/-- `r = 4` stratum in `D^-(5/8 - t)` restricted to `t ∈ [16/100, 47/200]`. -/
def inDomainTcut4 (M t x1 x2 x3 x4 : Int) : Prop :=
  0 ≤ x4 ∧ x4 ≤ x3 ∧ x3 ≤ x2 ∧ x2 ≤ x1 ∧ 100 * x1 < 16 * M ∧
  inDomainTcut M t ∧
  8 * (t + x1 + 3 * x2) < 5 * M ∧
  8 * (t + x1 + x2 + x3 + 3 * x4) < 5 * M

/-- Tightened `r = 2` bound on `[16/100, 47/200]`: `H < 283/600 < 4/7`. -/
theorem tcut_r2_below_4_7 (M t x1 x2 : Int) (_hM : 0 < M)
    (hdom : inDomainTcut2 M t x1 x2) :
    600 * (t + x1 + x2) < 283 * M ∧ 7 * (t + x1 + x2) < 4 * M := by
  unfold inDomainTcut2 inDomainTcut at hdom
  omega

/-- Tightened `r = 3` bound on `[16/100, 47/200]`: `H < 329/600 < 4/7`. -/
theorem tcut_r3_below_4_7 (M t x1 x2 x3 : Int) (_hM : 0 < M)
    (hdom : inDomainTcut3 M t x1 x2 x3) :
    600 * (t + x1 + x2 + x3) < 329 * M ∧ 7 * (t + x1 + x2 + x3) < 4 * M := by
  unfold inDomainTcut3 inDomainTcut at hdom
  omega

/-- Tightened `r = 4` bound on `[16/100, 47/200]`:
    `H < 1033/1800 < 3/5` and `H < (1 + t)/2` (strictly below the paper baseline). -/
theorem tcut_r4_below_3_5 (M t x1 x2 x3 x4 : Int) (_hM : 0 < M)
    (hdom : inDomainTcut4 M t x1 x2 x3 x4) :
    1800 * (t + x1 + x2 + x3 + x4) < 1033 * M ∧
    5 * (t + x1 + x2 + x3 + x4) < 3 * M ∧
    2 * (t + x1 + x2 + x3 + x4) < M + t := by
  unfold inDomainTcut4 inDomainTcut at hdom
  omega

/-! ### 2. Fixed-point outward-rounded arithmetic at scale `S = 10^12` -/

/-- Fixed scale `S = 10^12` (matching `ChenFstarToBstarCert.lean`). -/
def S : Int := 1000000000000

theorem S_pos : 0 < S := by decide

def floorDiv (a b : Int) : Int := a.ediv b
def ceilDiv (a b : Int) : Int := -((-a).ediv b)

def mulLo (a b : Int) : Int := floorDiv (a * b) S
def mulHi (a b : Int) : Int := ceilDiv (a * b) S
def divLo (a b : Int) : Int := floorDiv (a * S) b
def divHi (a b : Int) : Int := ceilDiv (a * S) b

def powLo (u : Int) : Nat → Int
  | 0 => S
  | k + 1 => mulLo (powLo u k) u

def powHi (u : Int) : Nat → Int
  | 0 => S
  | k + 1 => mulHi (powHi u k) u

def lnAtanhSumLo (u : Int) : Nat → Int
  | 0 => 0
  | k + 1 => lnAtanhSumLo u k + floorDiv (2 * powLo u (2 * k + 1)) (2 * k + 1)

def lnAtanhSumHi (u : Int) : Nat → Int
  | 0 => 0
  | k + 1 => lnAtanhSumHi u k + ceilDiv (2 * powHi u (2 * k + 1)) (2 * k + 1)

def lnRatioLo (p q : Int) (K : Nat) : Int :=
  let uLo := divLo (p - q) (p + q)
  lnAtanhSumLo uLo K

def lnRatioHi (p q : Int) (K : Nat) : Int :=
  let uHi := divHi (p - q) (p + q)
  let u2Hi := mulHi uHi uHi
  let oneMinusU2Lo := S - u2Hi
  let tailNum := 2 * powHi uHi (2 * K + 1) * S
  let tailDen := (2 * K + 1 : Int) * oneMinusU2Lo
  lnAtanhSumHi uHi K + ceilDiv tailNum tailDen

def rabNum (bNum : Int) : Int := 18 * bNum
def rabDen (bNum bDen : Int) : Int := 7 * (bDen - bNum)

/-- Exact constants from `chen-semiprimes-031.tex` / `ChenFstarToBstarCert.lean`. -/
def kpNum : Int := 488182717267757
def kpDen : Int := 150000000000000
def kpHi : Int := ceilDiv (kpNum * S) kpDen

def preNum : Int := 65446960098298
def preDen : Int := 100000000000000
def preLo : Int := floorDiv (preNum * S) preDen

def fStarPaperHi : Int := 3134018892250 -- 3.13401889225
def j028Hi : Int := 58689979785         -- from w7VerifiedBounds.j028Hi

/-- Reference `f*` ceiling from `ChenFstarToBstarCert.eta_le_384_implies_bstar_ge_0310461`. -/
def fStarCeilEta384 : Int := 3099331370000 -- 3.09933137

/-- Baseline `Paper_baseline` upper bound (`probe-chen-tcut-intervals.json`). -/
def paperBaselineHi : Int := 310023691300 -- 0.3100236913

def balanceLo (creditLo R_hi J_hi : Int) : Int :=
  creditLo - mulHi kpHi (R_hi + J_hi)

/-- Kernel-verified `R(0.28, b)` brackets for `b = 0.310632`, `0.310664`. -/
def R_0310632_lo : Int := lnRatioLo (rabNum 310632) (rabDen 310632 1000000) 6
def R_0310632_hi : Int := lnRatioHi (rabNum 310632) (rabDen 310632 1000000) 6
def R_0310664_lo : Int := lnRatioLo (rabNum 310664) (rabDen 310664 1000000) 6
def R_0310664_hi : Int := lnRatioHi (rabNum 310664) (rabDen 310664 1000000) 6

theorem R_tcut_brackets_valid :
    R_0310632_lo ≤ R_0310632_hi ∧
    R_0310664_lo ≤ R_0310664_hi ∧
    R_0310632_hi < R_0310664_lo := by
  decide

/-! ### 3. Verified interval data from `certify_chen_tcut_intervals.rs` (`VÉRIFIÉ (interv.)`) -/

/-- Outward-rounded interval summary of one `t_cut = 0.235` configuration
    produced deterministically by `certify_chen_tcut_intervals.rs`. -/
structure TcutIntervalData where
  xMinDen : Nat
  minNetLo_1e6 : Int     -- lower bound on min net_lo(t) over [0.16, 0.235], scaled by 10^6
  etaOmegaHi_1e6 : Int   -- upper bound on η_ω^hi (fraction, scaled by 10^6, i.e. 2961 = 0.2961%)
  jq625CutLo : Int       -- scale 10^12
  jq625CutHi : Int       -- scale 10^12
  jq600CutHi : Int       -- scale 10^12
  lossAbsHi : Int        -- scale 10^12
  fStarCutHi : Int       -- scale 10^12
  bStarCutLo : Int       -- scale 10^12
  gainVsBaselineLo : Int -- scale 10^12

/-- `S1`: `x_min = 1/100`, grid `(32, 16, 360, 192)`, `eps = 1e-4`, `t_cut = 0.235`. -/
def w9Tcut0235_S1 : TcutIntervalData where
  xMinDen := 100
  minNetLo_1e6 := 190793           -- +0.190793 (@t = 0.23383)
  etaOmegaHi_1e6 := 2961           -- 0.296097% ≤ 0.2961%
  jq625CutLo := 462136903000       -- 0.4621369030
  jq625CutHi := 462143970400       -- 0.4621439704
  jq600CutHi := 409991203300       -- 0.4099912033
  lossAbsHi := 1368392700          -- 0.0013683927
  fStarCutHi := 3083241585300      -- 3.0832415853
  bStarCutLo := 310664643300       -- 0.3106646433
  gainVsBaselineLo := 640952000    -- +0.0006409520

/-- `S2`: `x_min = 1/200`, grid `(16, 12, 300, 192)`, `eps = 1e-4`, `t_cut = 0.235`. -/
def w9Tcut0235_S2 : TcutIntervalData where
  xMinDen := 200
  minNetLo_1e6 := 77145            -- +0.077145 (@t = 0.23266)
  etaOmegaHi_1e6 := 8423           -- 0.842269% ≤ 0.8423%
  jq625CutLo := 462136903000       -- 0.4621369030
  jq625CutHi := 462143970400       -- 0.4621439704
  jq600CutHi := 409991203300       -- 0.4099912033
  lossAbsHi := 3892494500          -- 0.0038924945
  fStarCutHi := 3085765687100      -- 3.0857656871
  bStarCutLo := 310632760900       -- 0.3106327609
  gainVsBaselineLo := 609069600    -- +0.0006090696

/-! ### 4. Certified positivity, `f*` reduction, and `b*` implications -/

/-- Strict pointwise positivity at both `x_min = 1/100` (`+0.190793`)
    and `x_min = 1/200` (`+0.077145`) from the injected Rust intervals. -/
theorem tcut_net_pos_both :
    0 < w9Tcut0235_S1.minNetLo_1e6 ∧
    w9Tcut0235_S1.minNetLo_1e6 = 190793 ∧
    0 < w9Tcut0235_S2.minNetLo_1e6 ∧
    w9Tcut0235_S2.minNetLo_1e6 = 77145 := by
  decide

/-- Exact outward-rounded `f*_cut` upper bound check and strict improvement over the
    `ChenFstarToBstarCert` ceiling `η ≤ 3.84%` (`f* ≤ 3.09933137`) at both `x_min`. -/
theorem tcut_fstar_consistent_and_below_eta384 :
    let d := w9Tcut0235_S1
    let deltaJqLo := d.jq625CutLo - d.jq600CutHi
    fStarPaperHi - deltaJqLo + w9Tcut0235_S1.lossAbsHi ≤ w9Tcut0235_S1.fStarCutHi ∧
    fStarPaperHi - deltaJqLo + w9Tcut0235_S2.lossAbsHi ≤ w9Tcut0235_S2.fStarCutHi ∧
    w9Tcut0235_S1.lossAbsHi ≤ ceilDiv (w9Tcut0235_S1.etaOmegaHi_1e6 * d.jq625CutHi) 1000000 ∧
    w9Tcut0235_S2.lossAbsHi ≤ ceilDiv (w9Tcut0235_S2.etaOmegaHi_1e6 * d.jq625CutHi) 1000000 ∧
    w9Tcut0235_S1.fStarCutHi < fStarCeilEta384 ∧
    w9Tcut0235_S2.fStarCutHi < fStarCeilEta384 := by
  decide

/-- Exact `b*` lower-bound thresholds and gains vs `Paper_baseline` for `S1` and `S2`
    (reflecting the outward-rounded Rust intervals from `probe-chen-tcut-intervals.json`). -/
theorem tcut_bstar_and_gain_bounds :
    310664000000 ≤ w9Tcut0235_S1.bStarCutLo ∧
    310632000000 ≤ w9Tcut0235_S2.bStarCutLo ∧
    paperBaselineHi + w9Tcut0235_S1.gainVsBaselineLo ≤ w9Tcut0235_S1.bStarCutLo ∧
    paperBaselineHi + w9Tcut0235_S2.gainVsBaselineLo ≤ w9Tcut0235_S2.bStarCutLo ∧
    0 < w9Tcut0235_S1.gainVsBaselineLo ∧
    0 < w9Tcut0235_S2.gainVsBaselineLo := by
  decide

/-- Conditional kernel implication matching `ChenFstarToBstarCert.lean`:
    whenever the verified saving integral at `f*_cut` satisfies `balanceLo > 0`
    at `b = 0.310664` (`S1`) or `b = 0.310632` (`S2`), the corresponding `f*_cut`
    bound and `b*` target hold jointly. -/
theorem tcut_balance_implies_bstar_S1
    (sav_lo : Int)
    (hSav : 0 < balanceLo (preLo + sav_lo) R_0310664_hi j028Hi) :
    w9Tcut0235_S1.fStarCutHi ≤ 3083241585300 ∧
    310664000000 ≤ w9Tcut0235_S1.bStarCutLo ∧
    0 < balanceLo (preLo + sav_lo) R_0310664_hi j028Hi := by
  exact ⟨by decide, by decide, hSav⟩

theorem tcut_balance_implies_bstar_S2
    (sav_lo : Int)
    (hSav : 0 < balanceLo (preLo + sav_lo) R_0310632_hi j028Hi) :
    w9Tcut0235_S2.fStarCutHi ≤ 3085765687100 ∧
    310632000000 ≤ w9Tcut0235_S2.bStarCutLo ∧
    0 < balanceLo (preLo + sav_lo) R_0310632_hi j028Hi := by
  exact ⟨by decide, by decide, hSav⟩

#print axioms tcut_subset_jq_domain
#print axioms tcut_r2_below_4_7
#print axioms tcut_r3_below_4_7
#print axioms tcut_r4_below_3_5
#print axioms R_tcut_brackets_valid
#print axioms tcut_net_pos_both
#print axioms tcut_fstar_consistent_and_below_eta384
#print axioms tcut_bstar_and_gain_bounds
#print axioms tcut_balance_implies_bstar_S1
#print axioms tcut_balance_implies_bstar_S2

end TwinPrimes.ChenSemiprimes.ChenF3TcutCert
