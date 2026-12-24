# Lean theorem index

[Home](README.md) · [Contribute](CONTRIBUTING.md) · [Name aliases](ALIASES.md)

Each row gives a starting point in the source. Search for the listed declaration or prefix. The source gives the precise assumptions.

For the 38 shifts, read the [geometry requirements](research/gaps.md#from-176-to-174) before interpreting the earlier catalogue.

| Module | Topic | Search key | Proposed name |
| --- | --- | --- | --- |
| [`TwinPrimes/Reduction/SignedSum.lean`](TwinPrimes/Reduction/SignedSum.lean) | Signed sum and Buchstab split | `step1` | `reduction-signed-sum` |
| [`TwinPrimes/Reduction/PublishedInstances.lean`](TwinPrimes/Reduction/PublishedInstances.lean) | Wu and Lichtman parameters | `twin_primes_of_Wu_Sp_bound` | `reduction-published-instances` |
| [`TwinPrimes/Reduction/Lambda2.lean`](TwinPrimes/Reduction/Lambda2.lean) | Second sign reduction | `twin_primes_of_Lambda2_hypotheses` | `reduction-lambda2` |
| [`TwinPrimes/WFlat/Definition.lean`](TwinPrimes/WFlat/Definition.lean) | Weights on products of primes | `Wflat_prime` | `wflat-definition` |
| [`TwinPrimes/Geometry/HypersurfaceCeiling.lean`](TwinPrimes/Geometry/HypersurfaceCeiling.lean) | Hypersurface bounds | `hypersurface_family_exponent_le_five_sixths` | `geometry-hypersurface-ceiling` |
| [`TwinPrimes/WFlat/SiegelCharacters.lean`](TwinPrimes/WFlat/SiegelCharacters.lean) | Exceptional characters | `siegel_Wflat_prime_le_zero` | `wflat-siegel-characters` |
| [`TwinPrimes/WFlat/Rigidity.lean`](TwinPrimes/WFlat/Rigidity.lean) | Rigidity of character weights | `Scrit_strict_lt_half` | `wflat-rigidity` |
| [`TwinPrimes/Geometry/QuadricIntersections.lean`](TwinPrimes/Geometry/QuadricIntersections.lean) | Quadrics and hyperelliptic families | `all_quadric_ci_exponent_le_five_sixths` | `geometry-quadric-intersections` |
| [`TwinPrimes/FTwist/Quadratic.lean`](TwinPrimes/FTwist/Quadratic.lean) | Twisted weights | `Ftwist_semiprime` | `ftwist-quadratic` |
| [`TwinPrimes/FTwist/ImpliesTwinPrimes.lean`](TwinPrimes/FTwist/ImpliesTwinPrimes.lean) | Counting with twisted weights | `Npos_le_SFtwist_add_bad_add_three_Tw` | `ftwist-implies-twin-primes` |
| [`TwinPrimes/Geometry/BenoistHilbertCodim2.lean`](TwinPrimes/Geometry/BenoistHilbertCodim2.lean) | Geometric rank constraints | `benoist_r2_rho1_nat` | `geometry-benoist-hilbert-codim2` |
| [`TwinPrimes/FTwist/QuarticGaussian.lean`](TwinPrimes/FTwist/QuarticGaussian.lean) | Fourth order twists | `Ftwist4_prime` | `ftwist-quartic-gaussian` |
| [`TwinPrimes/WFlat/ExtensionU4U5.lean`](TwinPrimes/WFlat/ExtensionU4U5.lean) | Boundary at u = 4 | `Lbound4_eq_Lbound_at_four` | `wflat2-extension-u4-5` |
| [`TwinPrimes/WFlat/FunctionalRigidity.lean`](TwinPrimes/WFlat/FunctionalRigidity.lean) | Functional rigidity | `Wflat2_functional_rigidity_c0_g1` | `wflat2-functional-rigidity` |
| [`TwinPrimes/FTwist/SexticEisenstein.lean`](TwinPrimes/FTwist/SexticEisenstein.lean) | Sextic twists | `Ftwist6Sextic_` | `ftwist-sextic-eisenstein` |
| [`TwinPrimes/Flipper/QuarticK23.lean`](TwinPrimes/Flipper/QuarticK23.lean) | Quartic weight for 23 shifts | `quarticFlipperBoost_le_opt` | `flipper-quartic-k23` |
| [`TwinPrimes/Flipper/CubicK23.lean`](TwinPrimes/Flipper/CubicK23.lean) | Cubic weight for 23 shifts | `cubicFlipperBoost_23_7halves_eq` | `flipper-cubic-k23` |
| [`TwinPrimes/Flipper/QuadraticK37.lean`](TwinPrimes/Flipper/QuadraticK37.lean) | Weights for 37 shifts | `quadFlipperBoost_37_5_7_eq` | `flipper-quadratic-k37` |
| [`TwinPrimes/Flipper/LinearK37Siegel.lean`](TwinPrimes/Flipper/LinearK37Siegel.lean) | Exceptional characters for 37 shifts | `linear_flipper_37_beats_SongYue` | `flipper-linear-k37-siegel` |
| [`TwinPrimes/Flipper/AntiPairK38.lean`](TwinPrimes/Flipper/AntiPairK38.lean) | Excluding the endpoint pair under positivity | `anti_pair_weight_nonneg` | `flipper-anti-pair-k38` |
| [`TwinPrimes/Bilinear/OcticCauchy.lean`](TwinPrimes/Bilinear/OcticCauchy.lean) | Bilinear and octic reductions | `twin_primes_of_partial_bilinear_Wflat2_u450` | `bilinear-octic-cauchy` |
| [`TwinPrimes/Bilinear/CauchyHardCore.lean`](TwinPrimes/Bilinear/CauchyHardCore.lean) | Cauchy identities and conditional reductions | `twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core` | `bilinear-cauchy-hard-core` |
| [`TwinPrimes/Bilinear/ParityExclusion.lean`](TwinPrimes/Bilinear/ParityExclusion.lean) | Parity and common rescaling | `global_parity_excess_le_two_mul_err` | `bilinear-parity-exclusion` |
| [`TwinPrimes/Parity/BlockRigidity.lean`](TwinPrimes/Parity/BlockRigidity.lean) | Matrix parity tensor rigidity | `tensor` | `parity-block-rigidity` |
| [`TwinPrimes/Parity/CarrySquare.lean`](TwinPrimes/Parity/CarrySquare.lean) | Short-product carry square rigidity | `square_of_short_product` | `parity-carry-square` |
| [`TwinPrimes/Parity/DisjointBlocks.lean`](TwinPrimes/Parity/DisjointBlocks.lean) | Strict decay across disjoint real blocks | `second_block_strict` | `parity-disjoint-blocks` |
| [`TwinPrimes/Parity/PartitionMass.lean`](TwinPrimes/Parity/PartitionMass.lean) | Bilinear partition mass conservation | `mass` | `parity-partition-mass` |
| [`TwinPrimes/Parity/SignedResidues.lean`](TwinPrimes/Parity/SignedResidues.lean) | Affine-involution forcing on prime fields | `forced` | `parity-signed-residues` |
| [`TwinPrimes/Parity/SignedTrees.lean`](TwinPrimes/Parity/SignedTrees.lean) | Residue obstruction for `{7, -5}` trees | `pathGap` | `parity-signed-trees` |
| [`TwinPrimes/Sieve/ConeSubdivision.lean`](TwinPrimes/Sieve/ConeSubdivision.lean) | Shared ternary-cone subdivision engine | `safeSound` | `sieve-cone-subdivision` |
| [`TwinPrimes/Sieve/DualGate.lean`](TwinPrimes/Sieve/DualGate.lean) | Certified dual gate threshold and witness | `dualUpper` | `sieve-dual-gate` |
| [`TwinPrimes/Sieve/ExponentGate.lean`](TwinPrimes/Sieve/ExponentGate.lean) | Certified exponent gate levels and witnesses | `junctionLower` | `sieve-exponent-gate` |
| [`TwinPrimes/Sieve/PrefixWidth.lean`](TwinPrimes/Sieve/PrefixWidth.lean) | Arbitrary-depth prefix width cuts and gaps | `allDepths` | `sieve-prefix-width` |
| [`TwinPrimes/Sieve/AngularInverse.lean`](TwinPrimes/Sieve/AngularInverse.lean) | Three-colour combinatorial inversion | `recover` | `sieve-angular-inverse` |
| [`TwinPrimes/Sieve/OverlapPrice.lean`](TwinPrimes/Sieve/OverlapPrice.lean) | Overlap price transition and repair budget | `transition` | `sieve-overlap-price` |
| [`TwinPrimes/Sieve/FiveSteps.lean`](TwinPrimes/Sieve/FiveSteps.lean) | Five-step Type II dispersion ceiling | `frontier` | `sieve-five-steps` |
| [`TwinPrimes/Sieve/Admissible94.lean`](TwinPrimes/Sieve/Admissible94.lean) | Admissible 23-tuple of diameter 94 | `h23List_admissible` | `sieve-admissible-94` |
| [`TwinPrimes/Dispersion/FourSizesObstruction.lean`](TwinPrimes/Dispersion/FourSizesObstruction.lean) | Exhaustive four-size assignment obstruction | `obstructionFirst` | `dispersion-four-sizes-obstruction` |
| [`TwinPrimes/Dispersion/IncidenceAndGreedy.lean`](TwinPrimes/Dispersion/IncidenceAndGreedy.lean) | Horizontal incidence ceiling and greedy failure | `greedy` | `dispersion-incidence-and-greedy` |

## Verification

A local `lake build` on Lean `v4.34.0-rc2` (13 December 2026) compiled the 38 modules present at that revision (`8,841` jobs) with zero errors, zero warnings, zero `sorry`, and zero `native_decide`. The repository now contains **39** modules (`TwinPrimes/Sieve/Admissible94.lean` added afterward, `0` `#print axioms`). Across the 38 modules with axiom checks, all **263** `#print axioms` checks (`201` original plus `62` across the 15 curated `Parity/`, `Sieve/`, and `Dispersion/` modules) reported only subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The [archived catalogue](https://github.com/antoine-olivier/twin-primes/blob/663dbcab5220134e6dfa7bdfbfe212ddacc6182f/README.md) records the earlier 23-module build of `bb2abf2` (11 December 2026, `8,848` jobs, 201 axiom checks). [Repeat the build](CONTRIBUTING.md#reproduce-the-build) for the revision you use.

### Known errors in the archived catalogue

Use the index above for theorem names. The archived page keeps four inaccurate descriptions.

- `TwinPrimes.FTwist.QuarticGaussian`. The zero is proved state by state, when at least two of three factors take the value i. An average with no first-order term also needs a joint assumption on the exceptions.
- `TwinPrimes.Flipper.QuarticK23` and `TwinPrimes.Flipper.CubicK23`. No statement of Chowla's conjecture is formalized. The theorems are finite and assume a positive weighted sum.
- `TwinPrimes.Flipper.LinearK37Siegel`. The names `linFlipperBoost_37_eq` and `quad3FlipperBoost_37_eq` do not exist. Search for `linear_flipper_37_beats_OpenAI` and `subset3_quad_boost_37_eq`.
- `TwinPrimes.Flipper.LinearK37Siegel`. The three-pair weight is not minimal. A weight on one pair gives the same average of 39/37.
