# Name aliases

[Home](README.md) · [Lean theorem index](MODULES.md)

Module names such as `TwinPrimesW41` come from the order in which the work was done. The number counts research batches. It does not say what the module proves.

This page gives each module a proposed name that describes its result. The Lean files keep their current names, so every import still works. Search for either name in the index.

Each name starts with a family.

| Family | Meaning |
| --- | --- |
| `reduction` | From a bound on a signed sum to infinitely many twin primes |
| `wflat` | The flat weight and its extensions |
| `geometry` | Ceilings of 5/6 from algebraic geometry |
| `ftwist` | Twisted identities of order 2, 4 and 6 |
| `flipper` | Positive weights for bounded gaps with 23, 37 and 38 shifts |
| `bilinear` | Bilinear reductions, Cauchy identities and parity |

| Current module | Proposed name |
| --- | --- |
| `TwinPrimesSp` | `reduction-signed-sum` |
| `TwinPrimesSpInstances` | `reduction-published-instances` |
| `TwinPrimesLambda2` | `reduction-lambda2` |
| `TwinPrimesW19` | `wflat-definition` |
| `TwinPrimesW20` | `geometry-hypersurface-ceiling` |
| `TwinPrimesW21` | `wflat-siegel-characters` |
| `TwinPrimesW23` | `wflat-rigidity` |
| `TwinPrimesW24` | `geometry-quadric-intersections` |
| `TwinPrimesW25` | `ftwist-quadratic` |
| `TwinPrimesW26` | `ftwist-implies-twin-primes` |
| `TwinPrimesW27` | `geometry-benoist-hilbert-codim2` |
| `TwinPrimesW29` | `ftwist-quartic-gaussian` |
| `TwinPrimesW31` | `wflat2-extension-u4-5` |
| `TwinPrimesW32` | `wflat2-functional-rigidity` |
| `TwinPrimesW33` | `ftwist-sextic-eisenstein` |
| `TwinPrimesW34` | `flipper-quartic-k23` |
| `TwinPrimesW35` | `flipper-cubic-k23` |
| `TwinPrimesW35k37` | `flipper-quadratic-k37` |
| `TwinPrimesW35k37Siegel` | `flipper-linear-k37-siegel` |
| `TwinPrimesW35k38Anti` | `flipper-anti-pair-k38` |
| `TwinPrimesW40` | `bilinear-octic-cauchy` |
| `TwinPrimesW41` | `bilinear-cauchy-hard-core` |
| `TwinPrimesW42` | `bilinear-parity-exclusion` |

The names are a proposal. Renaming the Lean files would change every import and require a full rebuild, so it is a separate step.
