# Name aliases

[Home](README.md) · [Lean theorem index](MODULES.md)

Older notes and commits call these modules `TwinPrimesW41` and similar, or used shorter domain names (`Upper`, `ShortGaps`, `Sieve`, etc.). The number counted research batches. It did not say what the module proves.

Each module now has a canonical descriptive domain and name. The path follows the name, so `TwinPrimes.BilinearCauchy.CauchyHardCore` lives in `TwinPrimes/BilinearCauchy/CauchyHardCore.lean`. Declarations in the 23 original modules stay in the `TwinSp` namespace; newer modules live in `TwinPrimes.<Domain>.<Module>` (or `TwinPrimes.BoundedGapSieve` for `Admissible94.lean`).

## Domain & Module Rename Table (2026-12-25)

Ring 0 (`Contracts/`) and Ring 1 (`Targets/`) keep their names. All 13 mathematical domains were renamed to self-explanatory names, and 39 modules across `Upper`, `ShortGaps`, and `Sieve/G94*` were renamed for clarity.

### 13 Domains

| Legacy domain (`HEAD` / Zenodo) | Canonical domain (2026-12-25) | Lake target | Meaning |
| --- | --- | --- | --- |
| `Upper` | `TwinUpperBound` | `TwinPrimesTwinUpperBound` | Conditional upper bounds on $\pi_2^*(x)$ (`< 3.162910` and `< 3.15` reduction) |
| `ShortGaps` | `ShortGapFrequency` | `TwinPrimesShortGapFrequency` | Uniform frequency of short prime gaps (48-site exponent 47 and $A(m)$) |
| `Gaps` | `GapInteriors` | `TwinPrimesGapInteriors` | Gap interiors, $h$-rough multiplicity thresholds and $L_d$ limit points |
| `Chen` | `ChenSemiprimes` | `TwinPrimesChenSemiprimes` | Chen shifted semiprimes $p+2 \in P_2$ with large prime factors |
| `Parity` | `ParityBarriers` | `TwinPrimesParityBarriers` | Finite matrix, carry-square, block, rank and residue parity obstructions |
| `Sieve` | `BoundedGapSieve` | `TwinPrimesBoundedGapSieve` | Ternary-cone certificates, overlap price, admissible 23-tuple and K11 signed energy |
| `Reduction` | `SignedSumReduction` | `TwinPrimesSignedSumReduction` | From a bound on a signed sum to infinitely many twin primes |
| `Bilinear` | `BilinearCauchy` | `TwinPrimesBilinearCauchy` | Bilinear reductions, Cauchy identities and parity |
| `Dispersion` | `DispersionBounds` | `TwinPrimesDispersionBounds` | Four-size factor assignment obstruction and horizontal incidence ceilings |
| `Flipper` | `FlipperWeights` | `TwinPrimesFlipperWeights` | Positive weights for bounded gaps with 23, 37 and 38 shifts |
| `FTwist` | `TwistedWeights` | `TwinPrimesTwistedWeights` | Twisted identities of order 2, 4 and 6 |
| `WFlat` | `WFlatWeights` | `TwinPrimesWFlatWeights` | The flat weight and its extensions |
| `Geometry` | `AlgebraicGeometry` | `TwinPrimesAlgebraicGeometry` | Ceilings of 5/6 from algebraic geometry |

### Renamed Modules (`Upper`, `ShortGaps`, `Sieve/G94*`)

| Preprint / prior path | Canonical module path |
| --- | --- |
| `TwinPrimes/Upper/AstraBounds.lean` | `TwinPrimes/TwinUpperBound/SignedMajorant.lean` |
| `TwinPrimes/Upper/AstraPlacement.lean` | `TwinPrimes/TwinUpperBound/PascadiPlacement.lean` |
| `TwinPrimes/Upper/AstraSign.lean` | `TwinPrimes/TwinUpperBound/FiveMarkSign.lean` |
| `TwinPrimes/Upper/Cell.lean` | `TwinPrimes/TwinUpperBound/AffineCellCover.lean` |
| `TwinPrimes/Upper/Credit.lean` | `TwinPrimes/TwinUpperBound/DoubledWeightCredit.lean` |
| `TwinPrimes/Upper/Edges.lean` | `TwinPrimes/TwinUpperBound/FifthEdgeBound.lean` |
| `TwinPrimes/Upper/Endpoints.lean` | `TwinPrimes/TwinUpperBound/SingularSeriesEndpoints.lean` |
| `TwinPrimes/Upper/Enhanced.lean` | `TwinPrimes/TwinUpperBound/EnhancedBetaBound.lean` |
| `TwinPrimes/Upper/FinalBound.lean` | `TwinPrimes/TwinUpperBound/TwinUpper316.lean` |
| `TwinPrimes/Upper/Fixed.lean` | `TwinPrimes/TwinUpperBound/FixedCutoffBridge.lean` |
| `TwinPrimes/Upper/Insert.lean` | `TwinPrimes/TwinUpperBound/GreedyChainCut.lean` |
| `TwinPrimes/Upper/Master.lean` | `TwinPrimes/TwinUpperBound/LocalWindowTransfer.lean` |
| `TwinPrimes/Upper/Recovered.lean` | `TwinPrimes/TwinUpperBound/ThirdMarkRecovery.lean` |
| `TwinPrimes/Upper/Shift.lean` | `TwinPrimes/TwinUpperBound/FifthCutShift.lean` |
| `TwinPrimes/Upper/Stones.lean` | `TwinPrimes/TwinUpperBound/ChordQuadrature.lean` |
| `TwinPrimes/Upper/StonesA.lean` | `TwinPrimes/TwinUpperBound/ChordKernel1.lean` |
| `TwinPrimes/Upper/StonesB.lean` | `TwinPrimes/TwinUpperBound/ChordKernel2.lean` |
| `TwinPrimes/Upper/StonesC.lean` | `TwinPrimes/TwinUpperBound/ChordKernel3.lean` |
| `TwinPrimes/Upper/Sum.lean` | `TwinPrimes/TwinUpperBound/DyadicWindowing.lean` |
| `TwinPrimes/Upper/SumA.lean` | `TwinPrimes/TwinUpperBound/DelayScanMonotone.lean` |
| `TwinPrimes/Upper/SumB.lean` | `TwinPrimes/TwinUpperBound/DepositScanRecursion.lean` |
| `TwinPrimes/Upper/SumC.lean` | `TwinPrimes/TwinUpperBound/IntervalQuadrature.lean` |
| `TwinPrimes/Upper/SumD.lean` | `TwinPrimes/TwinUpperBound/BuchstabSlices.lean` |
| `TwinPrimes/Upper/Window.lean` | `TwinPrimes/TwinUpperBound/SignedWindowIdentity.lean` |
| `TwinPrimes/ShortGaps/Boundary.lean` | `TwinPrimes/ShortGapFrequency/BoundaryTerms47.lean` |
| `TwinPrimes/ShortGaps/Bridge.lean` | `TwinPrimes/ShortGapFrequency/AnalyticBridge47.lean` |
| `TwinPrimes/ShortGaps/Completion.lean` | `TwinPrimes/ShortGapFrequency/Completion49.lean` |
| `TwinPrimes/ShortGaps/Decay.lean` | `TwinPrimes/ShortGapFrequency/FourierDecay49.lean` |
| `TwinPrimes/ShortGaps/Defect.lean` | `TwinPrimes/ShortGapFrequency/SieveDefect47.lean` |
| `TwinPrimes/ShortGaps/Endpoint.lean` | `TwinPrimes/ShortGapFrequency/NecessaryGaps47.lean` |
| `TwinPrimes/ShortGaps/Forms.lean` | `TwinPrimes/ShortGapFrequency/BilinearForms47.lean` |
| `TwinPrimes/ShortGaps/Gram.lean` | `TwinPrimes/ShortGapFrequency/GramMatrix47.lean` |
| `TwinPrimes/ShortGaps/Short.lean` | `TwinPrimes/ShortGapFrequency/ShortInterval47.lean` |
| `TwinPrimes/ShortGaps/Solution.lean` | `TwinPrimes/ShortGapFrequency/Freq47Core.lean` |
| `TwinPrimes/ShortGaps/Upper.lean` | `TwinPrimes/ShortGapFrequency/UpperSieve47.lean` |
| `TwinPrimes/Sieve/G94ClippingMargin.lean` | `TwinPrimes/BoundedGapSieve/K11ClippingMargin.lean` |
| `TwinPrimes/Sieve/G94DoubleInversion.lean` | `TwinPrimes/BoundedGapSieve/K11DoubleInversion.lean` |
| `TwinPrimes/Sieve/G94MobiusVanishing.lean` | `TwinPrimes/BoundedGapSieve/K11MobiusVanishing.lean` |
| `TwinPrimes/Sieve/G94ProjectionCauchy.lean` | `TwinPrimes/BoundedGapSieve/K11ProjectionCauchy.lean` |

### Original Batch Modules (`TwinPrimesW*`)

| Old module | Current module |
| --- | --- |
| `TwinPrimesSp` | `TwinPrimes.SignedSumReduction.SignedSum` |
| `TwinPrimesSpInstances` | `TwinPrimes.SignedSumReduction.PublishedInstances` |
| `TwinPrimesLambda2` | `TwinPrimes.SignedSumReduction.Lambda2` |
| `TwinPrimesW19` | `TwinPrimes.WFlatWeights.Definition` |
| `TwinPrimesW20` | `TwinPrimes.AlgebraicGeometry.HypersurfaceCeiling` |
| `TwinPrimesW21` | `TwinPrimes.WFlatWeights.SiegelCharacters` |
| `TwinPrimesW23` | `TwinPrimes.WFlatWeights.Rigidity` |
| `TwinPrimesW24` | `TwinPrimes.AlgebraicGeometry.QuadricIntersections` |
| `TwinPrimesW25` | `TwinPrimes.TwistedWeights.Quadratic` |
| `TwinPrimesW26` | `TwinPrimes.TwistedWeights.ImpliesTwinPrimes` |
| `TwinPrimesW27` | `TwinPrimes.AlgebraicGeometry.BenoistHilbertCodim2` |
| `TwinPrimesW29` | `TwinPrimes.TwistedWeights.QuarticGaussian` |
| `TwinPrimesW31` | `TwinPrimes.WFlatWeights.ExtensionU4U5` |
| `TwinPrimesW32` | `TwinPrimes.WFlatWeights.FunctionalRigidity` |
| `TwinPrimesW33` | `TwinPrimes.TwistedWeights.SexticEisenstein` |
| `TwinPrimesW34` | `TwinPrimes.FlipperWeights.QuarticK23` |
| `TwinPrimesW35` | `TwinPrimes.FlipperWeights.CubicK23` |
| `TwinPrimesW35k37` | `TwinPrimes.FlipperWeights.QuadraticK37` |
| `TwinPrimesW35k37Siegel` | `TwinPrimes.FlipperWeights.LinearK37Siegel` |
| `TwinPrimesW35k38Anti` | `TwinPrimes.FlipperWeights.AntiPairK38` |
| `TwinPrimesW40` | `TwinPrimes.BilinearCauchy.OcticCauchy` |
| `TwinPrimesW41` | `TwinPrimes.BilinearCauchy.CauchyHardCore` |
| `TwinPrimesW42` | `TwinPrimes.BilinearCauchy.ParityExclusion` |
