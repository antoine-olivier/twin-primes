# Combination Map — Connecting Lean 4 Modules Across Tracks

[Home](README.md) · [Lean theorem index](MODULES.md) · [Contribute](CONTRIBUTING.md)

This map organizes all modules in `TwinPrimes/` by mathematical goal, states the exact conditional interfaces, and highlights where theorems from separate tracks can be combined.

---

## 1. Upper Bounds on Twin Primes ($\pi_2^*(x)$) — `TwinPrimes/TwinUpperBound/`

- **Formalized in Lean**:
  - **Main conditional chain** (`Sum`, `Master`, `Endpoints`, `Enhanced`, `Window`, `Fixed`, `Edges`, `Recovered`, `FinalBound`): proves $\limsup \pi_2^*(x) / (\mathfrak{S} x / \log^2 x) < 3.162910$ (`zoom_standard`) under `Fixed.Hyp zoomChoice` (three uniform local asymptotic estimates at common cutoffs).
  - **Analytic & quadrature support** (`Corners`, `Cutoff`, `Ratio`, `Slope`, `Squares`, `Stones*`, `SumC`, `SumD`, `Support`, `ThirdCell`, `Volume`, plus `Cell`, `Credit`, `Insert`, `Shift`, `SumA`, `SumB`): pointwise chord/supermodularity, Buchstab slice decompositions, and exact volume bounds.
  - **Signed majorant & placement lemmas** (`AstraBounds`, `AstraPlacement`, `AstraSign`): 5-mark signed sieve inequalities and Pascadi Prop. 4.4 placement conditions.
  - **Two-band `< 3.15` obstruction & reduction** (`TwoBandCore`, `TwoBandExtended`): pointwise $\Omega \le 3$ stratum identities and strict `< 63/20` reduction.
- **Exact open interface**: discharging `Fixed.Hyp` uniformly via distribution estimates (Pascadi Prop. 4.4 / 5.2) and obtaining a signed lower bound on the $\Omega \le 3$ stratum (`TwoBandExtended.strict_gain`) compatible with the same cutoffs.
- **Combination bridge**: `TwinUpperBound.FinalBound` + `TwinUpperBound.TwoBandExtended` share the same marked-quotient architecture; any signed credit on $\Omega \le 3$ paying shared reservations before taking positive parts directly lowers the conditional ceiling toward `3.15`.

---

## 2. Uniform Frequency of Short Prime Gaps — `TwinPrimes/ShortGapFrequency/`

- **Formalized in Lean**:
  - **Multi-prime exponents & uniform pre-sieve** (`MultiPrimeExponents`, `SmallGapTransfer`): finite algebraic reductions for $A(1)=49$ and explicit $A(m) \le 6 m^2 e^{4m}$ under Bombieri–Vinogradov ($\theta = 1/2 - \varepsilon$).
  - **48-site exponent-47 conditional pipeline** (`WindowIncidence`, `Cert48Signed`, `Solution`, `Bridge`, `Completion`, `Decay`, `Upper`, `Endpoint`, `LowerMoments`, `LowerBox`, `Forms`, `Short`, `GapFromRows`, `Boundary`, `CellModel`, `Defect`, `Gram`, `PrimeRows`, `Progressions`, `RowCount`, plus 11 `Sieve*.lean` modules): certified 126-term signed rational surplus (`Cert48Signed`) and conditional reduction to exponent `47` (`frequency47`, `average_frequency`).
- **Exact open interface**: discharging the averaged lower-sieve analytic input (`AverageInput` / `MomentData` in `LowerMoments` / `GapFromRows`).
- **Combination bridge**: combining the uniform $W_H$ pre-sieve mechanism (`SmallGapTransfer`) with the 48-site Song–Yue certificate (`Cert48Signed`, `Bridge`, `Decay`) bridges fixed-tuple exponents ($A(1)=49$) and variable-gap frequency (exponent `47` on $236 \le h \le \log X$).

---

## 3. Bounded Gaps & $H_1 \le 94$ Pipeline — `TwinPrimes/BoundedGapSieve/`, `FlipperWeights/`, `DispersionBounds/`

- **Formalized in Lean**:
  - **Admissible tuple & sieve gates** (`BoundedGapSieve/Admissible94`, `ConeSubdivision`, `DualGate`, `ExponentGate`, `PrefixWidth`, `AngularInverse`, `OverlapPrice`, `FiveSteps`): certified 23-tuple of diameter `94`, ternary-cone subdivision, and overlap-price transitions.
  - **Signed energy & perturbation** (`BoundedGapSieve/SignedEnergyCauchy`, `DenominatorRemoval`, `ScorePerturbation`): weighted Cauchy–Schwarz transfer and score perturbation $\le 2\sum|F_i|$.
  - **K11 signed-sum reductions** (`BoundedGapSieve/G94MobiusVanishing`, `G94DoubleInversion`, `G94ProjectionCauchy`, `G94ClippingMargin`): exact Möbius vanishing of `C(t)`, double-inversion vanishing of `H_j(t)`, orthogonal-projection Cauchy lower bound, and negative-square clipping expanding the allowable loss margin by `44.9×`.
  - **Flipper & dispersion obstructions** (`FlipperWeights/*`, `DispersionBounds/*`): finite weighted bounds for $k=23, 37, 38$ shifts and 4-size dispersion obstructions.
- **Exact open interface**: controlling the off-diagonal signed energy `R(K')` above `-0.000480569365253` on the frozen K11 kernel `K'`.
- **Combination bridge**: `G94ClippingMargin` preserves the exact kernel `K'` of `G94DoubleInversion`, so any off-diagonal cancellation (`SignedEnergyCauchy`) on `K'` immediately inherits the `44.9×` margin gain.

---

## 4. Parity Obstructions, Chen Semiprimes & $H_1 = 2$ — `TwinPrimes/ParityBarriers/`, `ChenSemiprimes/`, `BilinearCauchy/`, `WFlatWeights/`, `TwistedWeights/`, `SignedSumReduction/`, `AlgebraicGeometry/`

- **Formalized in Lean**:
  - **Sign reductions & twisted weights** (`SignedSumReduction/*`, `WFlatWeights/*`, `TwistedWeights/*`, `BilinearCauchy/*`, `AlgebraicGeometry/*`): Buchstab splits, W-flat rigidity, quadratic/quartic/sextic twists, Cauchy hard-core reductions, and hypersurface/quadric/Benoist–Hilbert geometric rank ceilings.
  - **Parity obstructions & common weights** (`ParityBarriers/*`): matrix/tree parity obstructions, 7-band common weights (`CommonWeight`, `SevenBands`, `WeightBudget`), 3-family common weight & $4T$ removal price (`ThreeFamilyWeight`, `TwinRemovalPrice`), Rank 1..4 divisor test and certified threshold $0.59 < \theta_*^{(4)} < 3/5$ (`Rank4DivisorTest`, `Rank4ThresholdCert`), and unified parity obstruction (`ParityObstruction`).
  - **Chen shifted semiprimes** (`ChenSemiprimes/DisjointRemoval`, `PascadiReturn`, `IntegratedEnvelope`, `ExponentPacking`): finite disjoint removal, Pascadi Prop. 4.4 exponent placements, and rational polynomial envelopes for $p+2 \in P_2$ with factors $\ge X^{0.31002}$.
- **Exact open interface**: any route to $H_1 = 2$ must break the parity barrier by injecting a two-point arithmetic constraint outside the erasure families (`ParityBarriers/ThreeFamilyWeight`, `ParityBarriers/Rank4DivisorTest`) and controlling the signed residual on $b \in [0.31, 0.32]$.

---

## 5. Gap Interiors, Multiplicity Thresholds & Limit Points — `TwinPrimes/GapInteriors/`

- **Formalized in Lean**:
  - `GapInteriorUniform`: 3-regime uniform bound $F_r(X) \ll \min(X/L, r \log(2r) X L^{-2})$ via 4th-moment disagreement.
  - `LimitPointsMultidim`: asymmetric Maynard–Tao–BFM block allocation yielding $m(d) = 8d^2 - 4d + 3$ and explicit positive Lebesgue measure in $L_d \cap \Delta_T^{(d)}$.
  - `EmptyGridBlock`: combinatorial grid-gap lemma for $h$-rough interior spacings.
  - `PairStrictKernel`: finite signed kernel reflection identity for multiplicity thresholds.
- **Combination bridge**: `GapInteriorUniform` + `EmptyGridBlock` + `PairStrictKernel` form a single coherent framework for interior $h$-rough structure inside consecutive prime gaps, independent of parity barriers (B1/B2).
