# Name aliases

[Home](README.md) · [Lean theorem index](MODULES.md)

Older notes and commits call these modules `TwinPrimesW41` and similar. The number counted research batches. It did not say what the module proves.

Each module now has a name that describes its result. The path follows the name, so `TwinPrimes.Bilinear.CauchyHardCore` lives in `TwinPrimes/Bilinear/CauchyHardCore.lean`. Declarations in the 23 original modules stay in the `TwinSp` namespace; the 16 newer modules under `Parity/`, `Sieve/`, and `Dispersion/` live in `TwinPrimes.<Family>.<Module>` (or `TwinPrimes.Sieve` for `Admissible94.lean`).

Each name starts with a family.

| Family | Meaning |
| --- | --- |
| `Reduction` | From a bound on a signed sum to infinitely many twin primes |
| `WFlat` | The flat weight and its extensions |
| `Geometry` | Ceilings of 5/6 from algebraic geometry |
| `FTwist` | Twisted identities of order 2, 4 and 6 |
| `Flipper` | Positive weights for bounded gaps with 23, 37 and 38 shifts |
| `Bilinear` | Bilinear reductions, Cauchy identities and parity |
| `Parity` | Finite matrix, carry-square, block and residue parity obstructions |
| `Sieve` | Ternary-cone certificates, prefix-width cuts, overlap price and admissible 23-tuple |
| `Dispersion` | Four-size factor assignment obstruction and horizontal incidence ceilings |

| Old module | Current module |
| --- | --- |
| `TwinPrimesSp` | `TwinPrimes.Reduction.SignedSum` |
| `TwinPrimesSpInstances` | `TwinPrimes.Reduction.PublishedInstances` |
| `TwinPrimesLambda2` | `TwinPrimes.Reduction.Lambda2` |
| `TwinPrimesW19` | `TwinPrimes.WFlat.Definition` |
| `TwinPrimesW20` | `TwinPrimes.Geometry.HypersurfaceCeiling` |
| `TwinPrimesW21` | `TwinPrimes.WFlat.SiegelCharacters` |
| `TwinPrimesW23` | `TwinPrimes.WFlat.Rigidity` |
| `TwinPrimesW24` | `TwinPrimes.Geometry.QuadricIntersections` |
| `TwinPrimesW25` | `TwinPrimes.FTwist.Quadratic` |
| `TwinPrimesW26` | `TwinPrimes.FTwist.ImpliesTwinPrimes` |
| `TwinPrimesW27` | `TwinPrimes.Geometry.BenoistHilbertCodim2` |
| `TwinPrimesW29` | `TwinPrimes.FTwist.QuarticGaussian` |
| `TwinPrimesW31` | `TwinPrimes.WFlat.ExtensionU4U5` |
| `TwinPrimesW32` | `TwinPrimes.WFlat.FunctionalRigidity` |
| `TwinPrimesW33` | `TwinPrimes.FTwist.SexticEisenstein` |
| `TwinPrimesW34` | `TwinPrimes.Flipper.QuarticK23` |
| `TwinPrimesW35` | `TwinPrimes.Flipper.CubicK23` |
| `TwinPrimesW35k37` | `TwinPrimes.Flipper.QuadraticK37` |
| `TwinPrimesW35k37Siegel` | `TwinPrimes.Flipper.LinearK37Siegel` |
| `TwinPrimesW35k38Anti` | `TwinPrimes.Flipper.AntiPairK38` |
| `TwinPrimesW40` | `TwinPrimes.Bilinear.OcticCauchy` |
| `TwinPrimesW41` | `TwinPrimes.Bilinear.CauchyHardCore` |
| `TwinPrimesW42` | `TwinPrimes.Bilinear.ParityExclusion` |
