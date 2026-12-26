# Lean theorem index

[Home](README.md) · [Combination Map](COMBINATION-MAP.md) · [Contribute](CONTRIBUTING.md) · [Name aliases](ALIASES.md)

Generated deterministically by `scripts/build_atlas.py` (verify with `python scripts/build_atlas.py --check`). See [COMBINATION-MAP.md](COMBINATION-MAP.md) for cross-track combination routes and open conditional interfaces.

## Summary

- **Modules**: **245** across **18** domains
- **Theorems**: **1695** (`lemma`: 560, `structure`: 52, `def`: 1017)
- **Axiom checks (`#print axioms`)**: **1323**
- **Hygiene gate**: **PASS** (`0` sorry, `0` axiom decls, `0` native_decide, `0` local paths)
- **Machine-readable index**: [`public-index.json`](public-index.json) (corpus SHA-256 `2e9736bbd43b`)

## Domains

| Domain | Modules | Theorems | Lemmas | Structures | Defs | `#print axioms` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`AlgebraicGeometry`](#algebraicgeometry) | 3 | 18 | 13 | 0 | 2 | 11 |
| [`AnalyticFoundations`](#analyticfoundations) | 4 | 33 | 11 | 1 | 8 | 26 |
| [`BilinearCauchy`](#bilinearcauchy) | 3 | 34 | 8 | 0 | 11 | 40 |
| [`BoundedGapSieve`](#boundedgapsieve) | 24 | 164 | 78 | 1 | 103 | 158 |
| [`ChenSemiprimes`](#chensemiprimes) | 4 | 15 | 0 | 0 | 25 | 12 |
| [`Contracts`](#contracts) | 6 | 1 | 0 | 17 | 9 | 1 |
| [`DispersionBounds`](#dispersionbounds) | 2 | 12 | 0 | 0 | 17 | 10 |
| [`FlipperWeights`](#flipperweights) | 5 | 60 | 10 | 0 | 7 | 60 |
| [`GapInteriors`](#gapinteriors) | 5 | 20 | 0 | 0 | 2 | 20 |
| [`H1Record154`](#h1record154) | 12 | 73 | 0 | 0 | 43 | 36 |
| [`H1Record156`](#h1record156) | 50 | 331 | 101 | 9 | 227 | 172 |
| [`ParityBarriers`](#paritybarriers) | 31 | 208 | 110 | 1 | 132 | 200 |
| [`ShortGapFrequency`](#shortgapfrequency) | 44 | 217 | 156 | 11 | 161 | 203 |
| [`SignedSumReduction`](#signedsumreduction) | 3 | 13 | 33 | 0 | 21 | 13 |
| [`Targets`](#targets) | 4 | 16 | 0 | 0 | 1 | 16 |
| [`TwinUpperBound`](#twinupperbound) | 36 | 384 | 0 | 12 | 197 | 268 |
| [`TwistedWeights`](#twistedweights) | 4 | 40 | 6 | 0 | 19 | 31 |
| [`WFlatWeights`](#wflatweights) | 5 | 56 | 34 | 0 | 32 | 46 |

## AlgebraicGeometry

Folder: [`TwinPrimes/AlgebraicGeometry/`](TwinPrimes/AlgebraicGeometry/) · 3 modules · 18 theorems · 11 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BenoistHilbertCodim2.lean`](TwinPrimes/AlgebraicGeometry/BenoistHilbertCodim2.lean) | codim2-hilbert-ceiling | proved | 3 | 6 | 0 | 1 | 3 | `h3_dup`, `h3_dup_mono_right`, `two_mul_h3_dup_diag`, `h3_dup_one_two`, +6 more |
| [`HypersurfaceCeiling.lean`](TwinPrimes/AlgebraicGeometry/HypersurfaceCeiling.lean) | hypersurface-exponent-ceiling | proved | 9 | 1 | 0 | 1 | 4 | `hypersurface_base_n2`, `choose_step_n`, `hypersurface_family_exponent_nat`, `hypersurface_family_exponent_le_five_sixths`, +7 more |
| [`QuadricIntersections.lean`](TwinPrimes/AlgebraicGeometry/QuadricIntersections.lean) | quadric-ci-exponent-ceiling | proved | 6 | 6 | 0 | 0 | 4 | `choose_two_le_choose`, `all_quadric_ci_exponent_nat`, `all_quadric_ci_exponent_le_five_sixths`, `hyperelliptic_family_exponent_le_five_sixths`, +3 more |

## AnalyticFoundations

Folder: [`TwinPrimes/AnalyticFoundations/`](TwinPrimes/AnalyticFoundations/) · 4 modules · 33 theorems · 26 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BombieriVinogradov.lean`](TwinPrimes/AnalyticFoundations/BombieriVinogradov.lean) | bombieri-vinogradov-assembly | proved | 9 | 1 | 1 | 3 | 9 | `psiAP`, `psiChar`, `psiAP_sub_principal_eq_char_avg`, `norm_psiAP_sub_principal_le`, +9 more |
| [`LargeSieveAdditive.lean`](TwinPrimes/AnalyticFoundations/LargeSieveAdditive.lean) | additive-large-sieve | proved | 5 | 5 | 0 | 1 | 5 | `duality_principle`, `gallagher_sobolev`, `trigPoly`, `parseval_trigPoly`, +2 more |
| [`LargeSieveMultiplicative.lean`](TwinPrimes/AnalyticFoundations/LargeSieveMultiplicative.lean) | multiplicative-large-sieve | proved | 6 | 5 | 0 | 2 | 5 | `fareyPoints`, `mem_fareyPoints_iff`, `farey_mem_Ico`, `farey_separated`, +5 more |
| [`VaughanIdentity.lean`](TwinPrimes/AnalyticFoundations/VaughanIdentity.lean) | vaughan-identity | proved | 13 | 0 | 0 | 2 | 7 | `truncLe`, `truncGt`, `truncLe_apply`, `truncGt_apply`, +9 more |

## BilinearCauchy

Folder: [`TwinPrimes/BilinearCauchy/`](TwinPrimes/BilinearCauchy/) · 3 modules · 34 theorems · 40 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`CauchyHardCore.lean`](TwinPrimes/BilinearCauchy/CauchyHardCore.lean) | partial-bilinear-hard-core-reduction | conditional | 13 | 3 | 0 | 0 | 16 | `four_mul_log_552_448_lt`, `lichtman_mul_log_561_439_lt`, `pascadi58_mul_log_564_436_lt`, `twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core`, +12 more |
| [`OcticCauchy.lean`](TwinPrimes/BilinearCauchy/OcticCauchy.lean) | octic-twist-and-cauchy-annihilation | conditional | 17 | 5 | 0 | 11 | 20 | `log_7_6_lb`, `Lbound4_9_2_lb`, `two_mul_log_603_397_lt`, `twin_primes_of_Wflat2_PascadiMulti_u450`, +28 more |
| [`ParityExclusion.lean`](TwinPrimes/BilinearCauchy/ParityExclusion.lean) | global-parity-adversary-exclusion | proved | 4 | 0 | 0 | 0 | 4 | `global_parity_excess_le_two_mul_err`, `radial_slice_excess_bound`, `asymptotic_exclusion_of_global_parity_adversary`, `radial_dilution_conservation` |

## BoundedGapSieve

Folder: [`TwinPrimes/BoundedGapSieve/`](TwinPrimes/BoundedGapSieve/) · 24 modules · 164 theorems · 158 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Admissible94.lean`](TwinPrimes/BoundedGapSieve/Admissible94.lean) | admissible-23-tuple-certificate | proved | 10 | 0 | 0 | 2 | 3 | `h23List`, `h23Set`, `h23List_length`, `h23List_nodup`, +6 more |
| [`AngularInverse.lean`](TwinPrimes/BoundedGapSieve/AngularInverse.lean) | three-colour-combinatorial-inversion | proved | 6 | 0 | 0 | 7 | 6 | `sumThree`, `total3`, `merged`, `oneBlock`, +9 more |
| [`ConeSubdivision.lean`](TwinPrimes/BoundedGapSieve/ConeSubdivision.lean) | ternary-cone-subdivision-engine | proved | 6 | 0 | 0 | 4 | 6 | `swap`, `positive`, `Valid`, `positiveForm`, +6 more |
| [`DenominatorRemoval.lean`](TwinPrimes/BoundedGapSieve/DenominatorRemoval.lean) | weighted-cauchy-denominator-removal | proved | 1 | 0 | 0 | 0 | 1 | `remove_weight` |
| [`DualGate.lean`](TwinPrimes/BoundedGapSieve/DualGate.lean) | dual-gate-cone-certificate | proved | 2 | 0 | 0 | 2 | 2 | `Upper`, `Match`, `dualUpper`, `dualWitness` |
| [`ExponentGate.lean`](TwinPrimes/BoundedGapSieve/ExponentGate.lean) | exponent-gate-cone-certificate | proved | 8 | 0 | 0 | 5 | 8 | `I`, `J`, `K`, `Lower`, +9 more |
| [`FiveSteps.lean`](TwinPrimes/BoundedGapSieve/FiveSteps.lean) | five-step-dispersion-ceiling | proved | 5 | 0 | 0 | 2 | 5 | `upperMatrix`, `obstruction`, `PositivePart`, `Budget`, +3 more |
| [`K11ClippingMargin.lean`](TwinPrimes/BoundedGapSieve/K11ClippingMargin.lean) | negative-square-clipping-margin | proved | 13 | 1 | 0 | 6 | 14 | `Lc`, `Lc_le_sq`, `clipping_scalar_le`, `Lc_nonneg`, +16 more |
| [`K11DenseElimination.lean`](TwinPrimes/BoundedGapSieve/K11DenseElimination.lean) | dense-divisibility-elimination | proved | 15 | 11 | 0 | 0 | 15 | `leaf_lt_low`, `add_small_preserves_low`, `at_least_three_large`, `exact_three_large_of_a_gt_tenth`, +11 more |
| [`K11DoubleInversion.lean`](TwinPrimes/BoundedGapSieve/K11DoubleInversion.lean) | double-inversion-vanishing | proved | 6 | 13 | 0 | 8 | 6 | `P₀`, `gIdx`, `g`, `GIdx`, +13 more |
| [`K11FourierDualityGram.lean`](TwinPrimes/BoundedGapSieve/K11FourierDualityGram.lean) | fourier-duality-and-gram | proved | 5 | 3 | 0 | 5 | 5 | `indHat`, `kernelDual`, `addCharProdEquiv`, `parseval_finset`, +6 more |
| [`K11LeafClassification.lean`](TwinPrimes/BoundedGapSieve/K11LeafClassification.lean) | leaf-no-cut-classification | proved | 7 | 12 | 0 | 7 | 7 | `largeLeaves`, `smallLeaves`, `smallMass`, `NoCut`, +10 more |
| [`K11Margin46x.lean`](TwinPrimes/BoundedGapSieve/K11Margin46x.lean) | margin-push-46x-and-theta-ceilings | proved | 8 | 2 | 0 | 7 | 8 | `M_glob`, `clipMargin45x_quad`, `clipMargin45x_secant`, `clipMargin46x_quad`, +11 more |
| [`K11Margin46xCert.lean`](TwinPrimes/BoundedGapSieve/K11Margin46xCert.lean) | margin-46x-and-dense-grid-cert | proved | 5 | 0 | 0 | 4 | 5 | `clipMargin46x`, `clipMarginPava41`, `denseMaskCostPlusK11`, `clipMargin46x_cauchy_and_net`, +5 more |
| [`K11MobiusVanishing.lean`](TwinPrimes/BoundedGapSieve/K11MobiusVanishing.lean) | exact-combinatorial-vanishing | proved | 5 | 11 | 0 | 5 | 5 | `omega`, `R`, `pairCount`, `C`, +17 more |
| [`K11ModeFactorization.lean`](TwinPrimes/BoundedGapSieve/K11ModeFactorization.lean) | mode-spectral-factorization | proved | 10 | 1 | 0 | 3 | 10 | `spectralSum`, `spectral_decomp_split`, `truncation_linf_bound`, `truncation_cauchy_schwarz`, +10 more |
| [`K11PretentiousRepulsion.lean`](TwinPrimes/BoundedGapSieve/K11PretentiousRepulsion.lean) | pretentious-repulsion | proved | 14 | 0 | 0 | 4 | 14 | `pretDistSq`, `pretDist`, `pretDistSq_nonneg`, `pretDist_nonneg`, +14 more |
| [`K11ProjectionCauchy.lean`](TwinPrimes/BoundedGapSieve/K11ProjectionCauchy.lean) | projection-cauchy-and-selberg-norm | proved | 8 | 5 | 0 | 8 | 8 | `proj_cauchy_lower`, `zero_proj_cauchy_lower`, `weightedInner`, `weightedNormSq`, +14 more |
| [`K11RectangularContraction.lean`](TwinPrimes/BoundedGapSieve/K11RectangularContraction.lean) | rectangular-contraction-and-unit-projection | proved | 13 | 18 | 1 | 10 | 13 | `penalized`, `rowMargin`, `colMargin`, `IsMinSubrect`, +38 more |
| [`K11RectangularObstruction.lean`](TwinPrimes/BoundedGapSieve/K11RectangularObstruction.lean) | signed-rectangular-obstruction | proved | 4 | 1 | 0 | 4 | 4 | `rectSum`, `SatisfiesC`, `OpNormLe`, `minimaxCap`, +4 more |
| [`OverlapPrice.lean`](TwinPrimes/BoundedGapSieve/OverlapPrice.lean) | overlap-price-transition | proved | 6 | 0 | 0 | 3 | 6 | `Bound`, `ceiling`, `peak`, `Fits`, +5 more |
| [`PrefixWidth.lean`](TwinPrimes/BoundedGapSieve/PrefixWidth.lean) | prefix-width-amplification | proved | 4 | 0 | 0 | 7 | 4 | `mass`, `Good`, `Fits`, `capacity`, +7 more |
| [`ScorePerturbation.lean`](TwinPrimes/BoundedGapSieve/ScorePerturbation.lean) | sieve-score-perturbation-bound | proved | 1 | 0 | 0 | 0 | 1 | `score_change` |
| [`SignedEnergyCauchy.lean`](TwinPrimes/BoundedGapSieve/SignedEnergyCauchy.lean) | weighted-signed-energy-cauchy | proved | 2 | 0 | 0 | 0 | 2 | `weighted_abs_sum_sq_le`, `normalized_abs_sum_tendsto_zero` |

## ChenSemiprimes

Folder: [`TwinPrimes/ChenSemiprimes/`](TwinPrimes/ChenSemiprimes/) · 4 modules · 15 theorems · 12 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`DisjointRemoval.lean`](TwinPrimes/ChenSemiprimes/DisjointRemoval.lean) | reduction | verified | 4 | 0 | 0 | 8 | 1 | `eligible`, `kept`, `removed`, `fiber`, +5 more |
| [`ExponentPacking.lean`](TwinPrimes/ChenSemiprimes/ExponentPacking.lean) | certificate | verified | 2 | 0 | 0 | 1 | 2 | `fits`, `three`, `budgets` |
| [`IntegratedEnvelope.lean`](TwinPrimes/ChenSemiprimes/IntegratedEnvelope.lean) | certificate | verified | 3 | 0 | 0 | 8 | 3 | `L`, `J`, `JT`, `cost`, +7 more |
| [`PascadiReturn.lean`](TwinPrimes/ChenSemiprimes/PascadiReturn.lean) | certificate | verified | 6 | 0 | 0 | 8 | 6 | `tests`, `Small`, `Pair`, `Cover`, +10 more |

## Contracts

Folder: [`TwinPrimes/Contracts/`](TwinPrimes/Contracts/) · 6 modules · 1 theorems · 1 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`AnalyticOverHalfContract.lean`](TwinPrimes/Contracts/AnalyticOverHalfContract.lean) | analytic-over-half-interface | proved | 1 | 0 | 3 | 0 | 1 | `LevelOfDistributionCert`, `BilinearTypeIIOverHalfCert`, `OverHalfBridgeCert`, `overHalf_excess_pos` |
| [`BoundedGapContract.lean`](TwinPrimes/Contracts/BoundedGapContract.lean) | bounded-gap-interface | proved | 0 | 0 | 3 | 1 | 0 | `AdmissibleTupleCert`, `ClippingMarginCert`, `SignedEnergyBound`, `marginMatchesEnergy` |
| [`GapInteriorContract.lean`](TwinPrimes/Contracts/GapInteriorContract.lean) | contract | verified | 0 | 0 | 2 | 1 | 0 | `InteriorDisagreementSpec`, `MultidimBlockAlloc`, `mdThresholdFormula` |
| [`ParityChenContract.lean`](TwinPrimes/Contracts/ParityChenContract.lean) | contract | verified | 0 | 0 | 3 | 0 | 0 | `ParityBarrierSpec`, `ThreeFamilyWeightSpec`, `ChenLowerCert` |
| [`ShortGapContract.lean`](TwinPrimes/Contracts/ShortGapContract.lean) | short-gap-interface | proved | 0 | 0 | 3 | 4 | 0 | `UniformPreSieve`, `ShortGapCert`, `MultiPrimeExponentBound`, `preSieveMatchesCert`, +3 more |
| [`UpperSieveContract.lean`](TwinPrimes/Contracts/UpperSieveContract.lean) | contract | unconditional | 0 | 0 | 3 | 3 | 0 | `CutoffSpec`, `UpperBoundCert`, `TwoBandCreditSpec`, `compatibleCutoffs`, +2 more |

## DispersionBounds

Folder: [`TwinPrimes/DispersionBounds/`](TwinPrimes/DispersionBounds/) · 2 modules · 12 theorems · 10 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`FourSizesObstruction.lean`](TwinPrimes/DispersionBounds/FourSizesObstruction.lean) | four-size-assignment-obstruction | proved | 4 | 0 | 0 | 13 | 4 | `unitSize`, `y`, `s`, `big`, +13 more |
| [`IncidenceAndGreedy.lean`](TwinPrimes/DispersionBounds/IncidenceAndGreedy.lean) | horizontal-incidence-ceiling | proved | 8 | 0 | 0 | 4 | 6 | `fifth`, `rankTwo`, `fits`, `ceiling`, +6 more |

## FlipperWeights

Folder: [`TwinPrimes/FlipperWeights/`](TwinPrimes/FlipperWeights/) · 5 modules · 60 theorems · 60 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`AntiPairK38.lean`](TwinPrimes/FlipperWeights/AntiPairK38.lean) | antipair-38-flipper-weight | proved | 9 | 0 | 0 | 1 | 9 | `anti_pair_weight_nonneg`, `anti_pair_weight_zero_of_both_neg`, `anti_pair_expect_uncond`, `anti_pair_expect_cond_end`, +6 more |
| [`CubicK23.lean`](TwinPrimes/FlipperWeights/CubicK23.lean) | cubic-23-flipper-weight | proved | 9 | 0 | 0 | 1 | 9 | `hypercubeExpect_cubic_uncond`, `hypercubeExpect_cubic_cond`, `cubicFlipperBoost`, `hypercubeExpect_cubic_ratio_eq`, +6 more |
| [`LinearK37Siegel.lean`](TwinPrimes/FlipperWeights/LinearK37Siegel.lean) | linear-37-siegel-flipper | proved | 21 | 0 | 0 | 2 | 21 | `linear_flipper_37_beats_OpenAI`, `linear_flipper_37_beats_SongYue`, `hypercubeExpect_quad_3_1_3_uncond`, `hypercubeExpect_quad_3_1_3_cond`, +19 more |
| [`QuadraticK37.lean`](TwinPrimes/FlipperWeights/QuadraticK37.lean) | quadratic-37-flipper-weight | proved | 12 | 2 | 0 | 1 | 12 | `hypercubeExpect_quad_uncond`, `hypercubeExpect_quad_cond`, `quadFlipperBoost`, `hypercubeExpect_quad_ratio_eq`, +11 more |
| [`QuarticK23.lean`](TwinPrimes/FlipperWeights/QuarticK23.lean) | quartic-23-flipper-weight | proved | 9 | 8 | 0 | 2 | 9 | `hypercubeExpect`, `hypercubeExpect_const`, `hypercubeExpect_add`, `hypercubeExpect_mul_const`, +15 more |

## GapInteriors

Folder: [`TwinPrimes/GapInteriors/`](TwinPrimes/GapInteriors/) · 5 modules · 20 theorems · 20 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`EmptyGridBlock.lean`](TwinPrimes/GapInteriors/EmptyGridBlock.lean) | lemma | verified | 1 | 0 | 0 | 0 | 1 | `empty_grid_block_of_gap` |
| [`GapInteriorUniform.lean`](TwinPrimes/GapInteriors/GapInteriorUniform.lean) | reduction | verified | 6 | 0 | 0 | 0 | 6 | `markov_fourth_moment_card`, `disagreement_fourth_moment_bound`, `dyadic_shell_geometric_sum`, `disjoint_large_gaps_card`, +2 more |
| [`LimitPointsMultidim.lean`](TwinPrimes/GapInteriors/LimitPointsMultidim.lean) | reduction | verified | 8 | 0 | 0 | 0 | 8 | `outer_block_quadratic_ineq`, `inner_block_linear_quad_ineq`, `pigeonhole_consecutive_singletons`, `asymmetric_block_threshold`, +4 more |
| [`PairStrictKernel.lean`](TwinPrimes/GapInteriors/PairStrictKernel.lean) | lemma | verified | 1 | 0 | 0 | 1 | 1 | `K`, `pair_strict_kernel` |
| [`UnifiedShortGapLimitPoints.lean`](TwinPrimes/GapInteriors/UnifiedShortGapLimitPoints.lean) | unified-front02-front06-bridge | proved | 4 | 0 | 0 | 1 | 4 | `bvBlockCount`, `bv_asymmetric_block_count_suffices`, `d2_density_bv_explicit`, `d2_density_merikoski_explicit`, +1 more |

## H1Record154

Folder: [`TwinPrimes/H1Record154/`](TwinPrimes/H1Record154/) · 12 modules · 73 theorems · 36 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Concentration.lean`](TwinPrimes/H1Record154/Concentration.lean) | — | — | 3 | 0 | 0 | 0 | 2 | `mass_bound`, `dense_fails` |
| [`Diameter.lean`](TwinPrimes/H1Record154/Diameter.lean) | — | — | 5 | 0 | 0 | 2 | 1 | `Admissible`, `normalized_card_lt_34`, `diameter_ge_156`, `diameter_34_exact` |
| [`Endpoint.lean`](TwinPrimes/H1Record154/Endpoint.lean) | — | — | 6 | 0 | 0 | 6 | 4 | `ShortPair`, `Exact156`, `only_endpoints`, `charge`, +7 more |
| [`ExactVaughan.lean`](TwinPrimes/H1Record154/ExactVaughan.lean) | — | — | 6 | 0 | 0 | 6 | 5 | `mask`, `hit`, `mask_exact`, `rightPoly`, +8 more |
| [`FactorDescent.lean`](TwinPrimes/H1Record154/FactorDescent.lean) | — | — | 8 | 0 | 0 | 2 | 3 | `sifted`, `roof`, `roof_lt_cube`, `sifted_factors`, +3 more |
| [`OptimalDebit.lean`](TwinPrimes/H1Record154/OptimalDebit.lean) | — | — | 5 | 0 | 0 | 4 | 3 | `bernCoeff`, `mobCoeff`, `bern_proper`, `mob_proper`, +4 more |
| [`PairCapacity.lean`](TwinPrimes/H1Record154/PairCapacity.lean) | — | — | 8 | 0 | 0 | 7 | 2 | `edges`, `capacity`, `edge_capacity`, `of_many_edges` |
| [`PairSign.lean`](TwinPrimes/H1Record154/PairSign.lean) | — | — | 6 | 0 | 0 | 3 | 3 | `nearProducts`, `near_count`, `outside_near`, `bad_pair_near`, +3 more |
| [`PairSum.lean`](TwinPrimes/H1Record154/PairSum.lean) | — | — | 6 | 0 | 0 | 2 | 4 | `band`, `pairSum`, `pairSum_count`, `pairSum_nonneg`, +4 more |
| [`RoughParity.lean`](TwinPrimes/H1Record154/RoughParity.lean) | — | — | 9 | 0 | 0 | 4 | 4 | `rough_hit`, `channels`, `bias`, `parity_lower`, +4 more |
| [`RoughWeights.lean`](TwinPrimes/H1Record154/RoughWeights.lean) | — | — | 8 | 0 | 0 | 7 | 4 | `survivors`, `viable`, `trimmed`, `score`, +10 more |
| [`WindowPositive.lean`](TwinPrimes/H1Record154/WindowPositive.lean) | — | — | 3 | 0 | 0 | 0 | 1 | `combined_156` |

## H1Record156

Folder: [`TwinPrimes/H1Record156/`](TwinPrimes/H1Record156/) · 50 modules · 331 theorems · 172 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Admissible34.lean`](TwinPrimes/H1Record156/Admissible34.lean) | admissible-34-tuple-certificate | proved | 10 | 0 | 0 | 2 | 1 | `h34List`, `h34Set`, `h34List_length`, `h34List_nodup`, +7 more |
| [`BareissPositiveDefinite.lean`](TwinPrimes/H1Record156/BareissPositiveDefinite.lean) | bareiss-schur-positive-definiteness | proved | 12 | 0 | 0 | 7 | 1 | `qform`, `IsSymmFn`, `IsPD`, `IsPSDFn`, +15 more |
| [`CenteredVaughan.lean`](TwinPrimes/H1Record156/CenteredVaughan.lean) | type-II-dispersion | proved | 2 | 0 | 0 | 1 | 2 | `innerMangoldt`, `vaughanII_support`, `vaughanII_centered_sq` |
| [`ConsecutivePrimeLiminf.lean`](TwinPrimes/H1Record156/ConsecutivePrimeLiminf.lean) | consecutive-prime-liminf-endpoint | proved | 7 | 0 | 0 | 3 | 1 | `nthPrime`, `primeGap`, `primeGapLiminf`, `nthPrime_prime`, +6 more |
| [`DistributionInterfaces.lean`](TwinPrimes/H1Record156/DistributionInterfaces.lean) | distribution-interfaces | conditional | 9 | 3 | 6 | 5 | 9 | `satisfiesT1`, `tS_param`, `satisfiesT2`, `t1Margin`, +19 more |
| [`DivisorSumReduction.lean`](TwinPrimes/H1Record156/DivisorSumReduction.lean) | divisor-sum-reduction | proved | 20 | 3 | 0 | 3 | 2 | `chiP`, `chiP_of_dvd`, `chiP_zero`, `chiP_of_not_dvd`, +19 more |
| [`LogSavingWindow.lean`](TwinPrimes/H1Record156/LogSavingWindow.lean) | logarithmic-error-absorption | proved | 5 | 0 | 0 | 0 | 3 | `sqrt_lt_logScale`, `logSaving_absorbs`, `shiftBound_tendsto`, `primeGapLiminf_le_156_of_logSaving`, +1 more |
| [`MainTheorem156.lean`](TwinPrimes/H1Record156/MainTheorem156.lean) | main-theorem-assembly | conditional | 5 | 0 | 1 | 1 | 4 | `Liu156AnalyticInputs`, `liu156_final_margin_pos`, `Liu156AnalyticInputs.weight`, `liu156_diff_le_gain`, +3 more |
| [`MajorantLimitBound.lean`](TwinPrimes/H1Record156/MajorantLimitBound.lean) | certificate | unconditional | 4 | 0 | 0 | 7 | 4 | `cB_upper`, `cC_upper`, `cBC_upper`, `D0_upper_192`, +7 more |
| [`MangoldtWindow.lean`](TwinPrimes/H1Record156/MangoldtWindow.lean) | prime-power-removal | proved | 5 | 0 | 0 | 2 | 3 | `shiftBound`, `mangoldtExcess`, `shifted_prime_power_le`, `shift_mangoldt_le`, +3 more |
| [`ParametersAndRows.lean`](TwinPrimes/H1Record156/ParametersAndRows.lean) | parameters-rows-shell-classification | proved | 43 | 0 | 1 | 38 | 19 | `rhoQ`, `YQ`, `numShells`, `innerShells`, +77 more |
| [`PrimeSupply.lean`](TwinPrimes/H1Record156/PrimeSupply.lean) | prime-supply | proved | 4 | 0 | 0 | 0 | 3 | `sum_psi_floor`, `psi_no_global_deficit`, `theta_no_global_deficit`, `frequently_trimmed_theta` |
| [`ProgressionSupply.lean`](TwinPrimes/H1Record156/ProgressionSupply.lean) | progression-supply | proved | 4 | 0 | 0 | 1 | 2 | `frequently_prime_supply`, `APWeight.primeDensity`, `APWeight.primeMain_eq`, `primeGapLiminf_le_156_of_signed_error` |
| [`ProgressionWindow.lean`](TwinPrimes/H1Record156/ProgressionWindow.lean) | progression-window | proved | 6 | 0 | 1 | 8 | 4 | `APWeight`, `eval`, `density`, `cost`, +11 more |
| [`RestrictionCost.lean`](TwinPrimes/H1Record156/RestrictionCost.lean) | restriction-cost-bound | proved | 8 | 0 | 0 | 8 | 1 | `Y_val`, `Xp_val`, `mB_bound`, `mC_bound`, +12 more |
| [`RowReplacementCauchy.lean`](TwinPrimes/H1Record156/RowReplacementCauchy.lean) | row-replacement-cauchy-abel-summation | proved | 17 | 0 | 0 | 2 | 17 | `two_mul_ge_neg_weighted_sq`, `two_mul_ge_neg_weighted_sq_abs`, `prop_9_11_algebraic`, `prop_9_11_disjoint_shells`, +15 more |
| [`SRowParameters81.lean`](TwinPrimes/H1Record156/SRowParameters81.lean) | s-row-parameters-81-and-terminal-constant | proved | 9 | 0 | 0 | 11 | 9 | `sRowInts`, `sRowInts_length`, `sRowInts_strictly_increasing`, `sRowInts_bounds`, +16 more |
| [`SchurOperatorBounds.lean`](TwinPrimes/H1Record156/SchurOperatorBounds.lean) | schur-operator-bounds | proved | 28 | 0 | 0 | 3 | 1 | `q_op_bound`, `varpi_op_bound`, `cross_op_bound`, `exp_3527_gt_34`, +9 more |
| [`SelbergAP.lean`](TwinPrimes/H1Record156/SelbergAP.lean) | — | — | 1 | 5 | 0 | 1 | 2 | `maxAP`, `maxAP_nonneg`, `ap_le_max`, `shift_count`, +3 more |
| [`SelbergAdverse.lean`](TwinPrimes/H1Record156/SelbergAdverse.lean) | — | — | 2 | 4 | 0 | 4 | 4 | `classLoss`, `largeLoss`, `harmful`, `density`, +6 more |
| [`SelbergBase.lean`](TwinPrimes/H1Record156/SelbergBase.lean) | — | — | 1 | 4 | 0 | 4 | 1 | `smooth`, `term`, `sm`, `sm_mono`, +5 more |
| [`SelbergCRT.lean`](TwinPrimes/H1Record156/SelbergCRT.lean) | — | — | 4 | 5 | 0 | 5 | 3 | `copies`, `testSum`, `apError`, `unit_residue`, +10 more |
| [`SelbergClasses.lean`](TwinPrimes/H1Record156/SelbergClasses.lean) | — | — | 3 | 4 | 0 | 5 | 2 | `residues`, `matchesAt`, `shiftedCount`, `classError`, +8 more |
| [`SelbergCost.lean`](TwinPrimes/H1Record156/SelbergCost.lean) | — | — | 2 | 3 | 0 | 4 | 1 | `size`, `L`, `A`, `size_exp`, +5 more |
| [`SelbergEscape.lean`](TwinPrimes/H1Record156/SelbergEscape.lean) | — | — | 4 | 2 | 0 | 0 | 4 | `density_all`, `density_multiples`, `density_cover_aux`, `density_cover`, +2 more |
| [`SelbergEuler.lean`](TwinPrimes/H1Record156/SelbergEuler.lean) | — | — | 1 | 4 | 0 | 2 | 1 | `Z`, `scale`, `Z_one`, `Z_sum`, +3 more |
| [`SelbergExceptional.lean`](TwinPrimes/H1Record156/SelbergExceptional.lean) | — | — | 4 | 3 | 0 | 5 | 3 | `threshold`, `regular`, `exceptional`, `residual`, +8 more |
| [`SelbergKernel.lean`](TwinPrimes/H1Record156/SelbergKernel.lean) | — | — | 10 | 1 | 0 | 12 | 1 | `bad`, `a`, `delta`, `ell`, +18 more |
| [`SelbergMargin.lean`](TwinPrimes/H1Record156/SelbergMargin.lean) | — | — | 3 | 3 | 0 | 7 | 2 | `smallLoss`, `loss`, `drift_lower`, `primeModel`, +9 more |
| [`SelbergMass.lean`](TwinPrimes/H1Record156/SelbergMass.lean) | — | — | 4 | 4 | 0 | 2 | 1 | `feature_mul`, `main_eq`, `quad`, `cross`, +6 more |
| [`SelbergMertens.lean`](TwinPrimes/H1Record156/SelbergMertens.lean) | — | — | 3 | 4 | 0 | 2 | 1 | `prime_sum_le_psi`, `prime_floor_le`, `mertens_upper`, `smallCost`, +5 more |
| [`SelbergMoments.lean`](TwinPrimes/H1Record156/SelbergMoments.lean) | — | — | 4 | 4 | 0 | 3 | 1 | `F`, `log_nn`, `F_small`, `F_step`, +7 more |
| [`SelbergPrime.lean`](TwinPrimes/H1Record156/SelbergPrime.lean) | — | — | 4 | 2 | 0 | 4 | 3 | `primeLocal`, `primeAverage`, `kernel_eq`, `J_eq`, +5 more |
| [`SelbergProducts.lean`](TwinPrimes/H1Record156/SelbergProducts.lean) | — | — | 3 | 7 | 0 | 4 | 3 | `cushion`, `cushion_pos`, `scale_one`, `scale_top`, +9 more |
| [`SelbergSigned.lean`](TwinPrimes/H1Record156/SelbergSigned.lean) | — | — | 6 | 3 | 0 | 9 | 3 | `hit`, `freq`, `beta`, `deviation`, +14 more |
| [`SelbergSquare.lean`](TwinPrimes/H1Record156/SelbergSquare.lean) | — | — | 2 | 6 | 0 | 13 | 1 | `atom`, `feature`, `coeff`, `root`, +16 more |
| [`SelbergSupport.lean`](TwinPrimes/H1Record156/SelbergSupport.lean) | — | — | 4 | 4 | 0 | 4 | 2 | `splits`, `splitSupport`, `B_zero`, `signed_split`, +8 more |
| [`SelbergSurplus.lean`](TwinPrimes/H1Record156/SelbergSurplus.lean) | — | — | 5 | 0 | 0 | 1 | 4 | `cost_arbitrary`, `mass_small`, `primeMain`, `model_sharp`, +2 more |
| [`SelbergTail.lean`](TwinPrimes/H1Record156/SelbergTail.lean) | — | — | 1 | 9 | 0 | 3 | 2 | `contribution`, `constantLoss`, `front`, `M_nn`, +9 more |
| [`SelbergTransfer.lean`](TwinPrimes/H1Record156/SelbergTransfer.lean) | — | — | 5 | 4 | 0 | 5 | 4 | `level`, `eligible`, `moduli`, `meanAP`, +10 more |
| [`SelbergTrim.lean`](TwinPrimes/H1Record156/SelbergTrim.lean) | — | — | 4 | 1 | 0 | 2 | 4 | `removable`, `retained`, `removed_bound`, `uniform_trim`, +3 more |
| [`ShellCorrectionBound.lean`](TwinPrimes/H1Record156/ShellCorrectionBound.lean) | shell-correction-bound | proved | 4 | 0 | 0 | 4 | 1 | `A_bound`, `B_bound`, `mC_shell_bound`, `loss16_1`, +4 more |
| [`SieveAsymptoticBridge.lean`](TwinPrimes/H1Record156/SieveAsymptoticBridge.lean) | sieve-asymptotic-bridge | proved | 3 | 0 | 0 | 0 | 1 | `eventually_sub_pos_of_lower_gt_tendsto`, `eventually_gt_of_EReal_liminf_ge`, `exists_large_pos_of_liminf_gt_tendsto` |
| [`SieveMajorantPositivity.lean`](TwinPrimes/H1Record156/SieveMajorantPositivity.lean) | sieve-majorant-positivity | proved | 5 | 0 | 0 | 3 | 1 | `sieveH`, `sieveH_eq_sub_sq`, `sieveH_le_sq`, `quadForm`, +4 more |
| [`SieveQuadratureBounds.lean`](TwinPrimes/H1Record156/SieveQuadratureBounds.lean) | sieve-quadrature-ellipsoid-bounds | proved | 4 | 0 | 0 | 0 | 4 | `quadrature_shell_error_bound`, `shell_enclosure_diff`, `ellipsoid_cauchy_schwarz`, `prop_13_12_trace_ellipsoid_bound` |
| [`SmoothCutoffConvolution.lean`](TwinPrimes/H1Record156/SmoothCutoffConvolution.lean) | smooth-cutoff-convolution-minorant-cauchy | proved | 4 | 0 | 0 | 1 | 4 | `minorantK0`, `minorantK0_ge_floor`, `minorantK0_upper_from_components`, `weighted_ratio_cauchy_schwarz`, +1 more |
| [`TypeIIMoment.lean`](TwinPrimes/H1Record156/TypeIIMoment.lean) | type-II-coefficient | proved | 6 | 9 | 0 | 3 | 5 | `shifted_mu_harmonic`, `muEnergy`, `muColumn`, `muEnergy_eq`, +5 more |
| [`VaughanWindow.lean`](TwinPrimes/H1Record156/VaughanWindow.lean) | weighted-vaughan-reduction | proved | 4 | 0 | 0 | 4 | 2 | `foldedWeight`, `foldedWeight_eq_zero`, `sum_foldedWeight`, `vaughanI`, +4 more |
| [`Verify156ExactCert.lean`](TwinPrimes/H1Record156/Verify156ExactCert.lean) | exact-rational-certificate | proved | 18 | 0 | 0 | 6 | 12 | `prop_12_6_exact_int`, `prop_12_6_exact_real`, `prop_12_6_PFU_lower`, `PFU_lower_int`, +20 more |
| [`WindowCriterion.lean`](TwinPrimes/H1Record156/WindowCriterion.lean) | sieve-window-criterion | proved | 5 | 0 | 0 | 3 | 3 | `h34PrimeCount`, `windowGain`, `dyadicGain`, `signed_sum_le_gain`, +4 more |

## ParityBarriers

Folder: [`TwinPrimes/ParityBarriers/`](TwinPrimes/ParityBarriers/) · 31 modules · 208 theorems · 200 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BilateralConjugateOpt.lean`](TwinPrimes/ParityBarriers/BilateralConjugateOpt.lean) | optimality-and-families | verified | 12 | 0 | 0 | 2 | 12 | `rampWeight`, `rampSigma`, `conjugate_five_ninths_cell_optimal`, `conjugate_five_ninths_multiband_optimal`, +10 more |
| [`BlockRigidity.lean`](TwinPrimes/ParityBarriers/BlockRigidity.lean) | matrix-parity-tensor-rigidity | proved | 1 | 0 | 0 | 1 | 1 | `alt`, `tensor` |
| [`CarrySquare.lean`](TwinPrimes/ParityBarriers/CarrySquare.lean) | carry-square-rigidity | proved | 4 | 0 | 0 | 0 | 3 | `carry_bound`, `square_of_short_product`, `witness_boundary_B54` |
| [`CentralQuadratic.lean`](TwinPrimes/ParityBarriers/CentralQuadratic.lean) | central-quadratic-weight-bounds | proved | 9 | 0 | 0 | 3 | 4 | `f`, `gap`, `margin`, `f_zero`, +8 more |
| [`CommonWeight.lean`](TwinPrimes/ParityBarriers/CommonWeight.lean) | common-weight-obstruction | proved | 3 | 0 | 0 | 4 | 3 | `ExactOn`, `combination`, `exact_combination`, `obstruction`, +3 more |
| [`ConjugateBilateral.lean`](TwinPrimes/ParityBarriers/ConjugateBilateral.lean) | reduction | verified | 9 | 0 | 0 | 6 | 9 | `m2Psi`, `lowSigma`, `psiPlus`, `psiMinus`, +11 more |
| [`DisjointBlocks.lean`](TwinPrimes/ParityBarriers/DisjointBlocks.lean) | disjoint-block-decay | proved | 2 | 0 | 0 | 1 | 1 | `block`, `second_block_strict` |
| [`FactorTreeDefect.lean`](TwinPrimes/ParityBarriers/FactorTreeDefect.lean) | factor-tree-defect-and-rigidity | verified | 6 | 2 | 0 | 2 | 6 | `Delta2Plus`, `Delta2Minus`, `v2_succ_ge_one_of_odd_prime`, `v2_pred_ge_one_of_odd_prime`, +4 more |
| [`GramLift.lean`](TwinPrimes/ParityBarriers/GramLift.lean) | finite-gram-system-solver | proved | 2 | 0 | 0 | 0 | 1 | `norm_le_twice_image`, `solve` |
| [`J1Unilateral140.lean`](TwinPrimes/ParityBarriers/J1Unilateral140.lean) | reduction | verified | 10 | 0 | 0 | 0 | 10 | `j1_unilateral_threshold_gt_140`, `j1_unilateral_dyadic_cert_bounds`, `j1_unilateral_threshold_unrounded_dyadic`, `j1_unilateral_rounded_cost_gap`, +6 more |
| [`MobiusDegreeObstruction.lean`](TwinPrimes/ParityBarriers/MobiusDegreeObstruction.lean) | obstruction | verified | 14 | 9 | 0 | 7 | 12 | `subsetSig`, `sigPartition`, `isBlockUnion`, `subsetSig_eq_iff`, +21 more |
| [`MobiusRDivisorIsolation.lean`](TwinPrimes/ParityBarriers/MobiusRDivisorIsolation.lean) | — | — | 3 | 3 | 0 | 1 | 5 | `mobiusRDivisorRow`, `mobiusDivisorRow_empty`, `mobiusDivisorRow_biUnion_factor`, `exists_code_zero_at`, +3 more |
| [`MobiusSelbergBurnside.lean`](TwinPrimes/ParityBarriers/MobiusSelbergBurnside.lean) | — | — | 6 | 6 | 0 | 5 | 9 | `bell`, `twoBlockPartition_compl`, `no_semiprime_erasure_at_or_above_threshold`, `selbergPairRow_swap`, +13 more |
| [`MobiusSelbergThreshold.lean`](TwinPrimes/ParityBarriers/MobiusSelbergThreshold.lean) | obstruction | verified | 9 | 15 | 0 | 9 | 13 | `restrictU`, `collapseComplement`, `collapseComplement_ne_bot`, `le_collapseComplement_iff`, +29 more |
| [`OddCorrelation.lean`](TwinPrimes/ParityBarriers/OddCorrelation.lean) | signed-odd-correlation-identity | proved | 3 | 0 | 0 | 4 | 3 | `bracket`, `g`, `oddBlock`, `signed_identity`, +3 more |
| [`ParityObstruction.lean`](TwinPrimes/ParityBarriers/ParityObstruction.lean) | obstruction | verified | 10 | 0 | 0 | 0 | 10 | `coupling_surplus_identity`, `coupling_rho_lower_bound`, `coupling_rho_numeric_j2f`, `coupling_rho_gain_h1h1`, +6 more |
| [`PartitionMass.lean`](TwinPrimes/ParityBarriers/PartitionMass.lean) | bilinear-partition-mass-conservation | proved | 4 | 0 | 0 | 1 | 4 | `perturb`, `row`, `admissible`, `mass`, +1 more |
| [`Rank4DivisorTest.lean`](TwinPrimes/ParityBarriers/Rank4DivisorTest.lean) | reduction | verified | 5 | 1 | 0 | 7 | 5 | `ind`, `psiRaw1`, `psiRaw2`, `pairTerm`, +8 more |
| [`Rank4ThresholdCert.lean`](TwinPrimes/ParityBarriers/Rank4ThresholdCert.lean) | certificate | verified | 7 | 14 | 0 | 18 | 2 | `log_ge_atanh5`, `log_le_atanh7`, `R1`, `R2`, +24 more |
| [`Rank5LowerBound.lean`](TwinPrimes/ParityBarriers/Rank5LowerBound.lean) | reduction | verified | 14 | 3 | 0 | 14 | 13 | `inv_prod_ge_supporting_hyperplane`, `inv_prod_ge_supporting_hyperplane_3`, `inv_prod_ge_supporting_hyperplane_4`, `inv_prod_ge_supporting_hyperplane_5`, +23 more |
| [`Rank5PushCert.lean`](TwinPrimes/ParityBarriers/Rank5PushCert.lean) | reduction | verified | 10 | 3 | 0 | 14 | 9 | `pi5Terms`, `isStrictlySorted`, `isPairwiseDisjoint`, `pi5ValidPartition`, +19 more |
| [`RankKPeelingBound.lean`](TwinPrimes/ParityBarriers/RankKPeelingBound.lean) | obstruction | verified | 12 | 5 | 1 | 3 | 13 | `InSimplex`, `InOrderedSimplex`, `exists_coord_ge_inv_rank`, `exists_visible_codim1_divisor`, +14 more |
| [`SelbergPiKObstruction.lean`](TwinPrimes/ParityBarriers/SelbergPiKObstruction.lean) | obstruction | verified | 12 | 22 | 0 | 5 | 12 | `selberg_atom_sign_identity`, `selberg_atom_sign_identity_fin`, `vennRegion`, `selbergKernel`, +12 more |
| [`SevenBands.lean`](TwinPrimes/ParityBarriers/SevenBands.lean) | seven-band-weight-budget | proved | 3 | 0 | 0 | 0 | 3 | `budgets`, `margin`, `blend` |
| [`SignedResidues.lean`](TwinPrimes/ParityBarriers/SignedResidues.lean) | affine-involution-residue-forcing | proved | 2 | 0 | 0 | 0 | 2 | `translation`, `forced` |
| [`SignedTrees.lean`](TwinPrimes/ParityBarriers/SignedTrees.lean) | signed-reflection-tree-obstruction | proved | 5 | 0 | 0 | 2 | 4 | `flip`, `signed`, `branches`, `pathRestriction`, +3 more |
| [`SymmetricKernelRank.lean`](TwinPrimes/ParityBarriers/SymmetricKernelRank.lean) | obstruction | verified | 12 | 27 | 0 | 14 | 15 | `multisetBinom`, `partIncidence`, `partIncidenceLin`, `smallPartPartitions`, +38 more |
| [`ThreeFamilyWeight.lean`](TwinPrimes/ParityBarriers/ThreeFamilyWeight.lean) | obstruction | verified | 1 | 0 | 0 | 0 | 1 | `exists_corrected_weight` |
| [`TwinRemovalPrice.lean`](TwinPrimes/ParityBarriers/TwinRemovalPrice.lean) | obstruction | verified | 1 | 0 | 0 | 0 | 1 | `twin_removal_price` |
| [`TwoCorrections.lean`](TwinPrimes/ParityBarriers/TwoCorrections.lean) | two-correction-moment-identities | proved | 6 | 0 | 0 | 4 | 3 | `initial`, `primeStep`, `corrected`, `defect`, +6 more |
| [`WeightBudget.lean`](TwinPrimes/ParityBarriers/WeightBudget.lean) | common-weight-exponent-margins | proved | 11 | 0 | 0 | 5 | 11 | `a`, `b`, `s`, `σ`, +12 more |

## ShortGapFrequency

Folder: [`TwinPrimes/ShortGapFrequency/`](TwinPrimes/ShortGapFrequency/) · 44 modules · 217 theorems · 203 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`AnalyticBridge47.lean`](TwinPrimes/ShortGapFrequency/AnalyticBridge47.lean) | analytic-weight-bridge | conditional | 4 | 0 | 0 | 4 | 3 | `primeSites`, `WeightInput`, `all49`, `UpperInput`, +3 more |
| [`BernsteinExponents.lean`](TwinPrimes/ShortGapFrequency/BernsteinExponents.lean) | bernstein-multi-prime-exponents | proved | 10 | 0 | 0 | 2 | 7 | `maynardBernsteinLB`, `log_eight_gt`, `two_lt_log_four_m`, `log_one_add_R_gt`, +8 more |
| [`BilinearForms47.lean`](TwinPrimes/ShortGapFrequency/BilinearForms47.lean) | bilinear-forms-reduction | conditional | 3 | 0 | 1 | 1 | 3 | `Shape`, `Family`, `obtain_moments`, `obtain_weights`, +1 more |
| [`BoundaryTerms47.lean`](TwinPrimes/ShortGapFrequency/BoundaryTerms47.lean) | boundary-error-estimates | proved | 1 | 3 | 0 | 0 | 1 | `powers_lower_order`, `poly_error`, `row_budget`, `eventual_edge` |
| [`CellModel.lean`](TwinPrimes/ShortGapFrequency/CellModel.lean) | cell-model | proved | 1 | 5 | 0 | 3 | 1 | `cells`, `res`, `pack_form`, `rowPool`, +5 more |
| [`Cert48Signed.lean`](TwinPrimes/ShortGapFrequency/Cert48Signed.lean) | exact-signed-certificate | proved | 4 | 0 | 0 | 9 | 3 | `mass`, `full`, `positive`, `negative`, +9 more |
| [`Completion49.lean`](TwinPrimes/ShortGapFrequency/Completion49.lean) | conditional-completion | conditional | 3 | 0 | 0 | 4 | 3 | `modulus`, `loss`, `traceBound`, `primeEstimates`, +3 more |
| [`DistinctGapLengths.lean`](TwinPrimes/ShortGapFrequency/DistinctGapLengths.lean) | distinct-gap-lengths-combinatorics | proved | 8 | 0 | 1 | 1 | 6 | `DistinctGapLengthsCert`, `anchoredPatternsWithDiff`, `pattern_length_multiplicity`, `pattern_length_multiplicity_succ`, +4 more |
| [`Exp47AnalyticClosure.lean`](TwinPrimes/ShortGapFrequency/Exp47AnalyticClosure.lean) | exponent-47-analytic-closure | conditional | 16 | 2 | 0 | 2 | 16 | `SupportedPolylog`, `supportedPolylog_of_supported`, `row_budget_polylog`, `eventual_edge_polylog`, +16 more |
| [`FourierDecay49.lean`](TwinPrimes/ShortGapFrequency/FourierDecay49.lean) | fourier-decay-bound | conditional | 2 | 0 | 0 | 1 | 2 | `QuadraticDecay`, `fourier_cost`, `corrected49` |
| [`Freq47Core.lean`](TwinPrimes/ShortGapFrequency/Freq47Core.lean) | core-frequency-reduction | conditional | 31 | 0 | 0 | 21 | 3 | `baseList`, `base`, `Admissible`, `patterns`, +23 more |
| [`GapFromRows.lean`](TwinPrimes/ShortGapFrequency/GapFromRows.lean) | averaged-row-frequency | conditional | 4 | 2 | 0 | 4 | 2 | `net`, `joint`, `overload`, `AverageInput`, +4 more |
| [`GramMatrix47.lean`](TwinPrimes/ShortGapFrequency/GramMatrix47.lean) | gram-matrix-expansion | proved | 3 | 2 | 1 | 7 | 3 | `Form`, `eval`, `l1`, `pairing`, +9 more |
| [`LinearExpExponents.lean`](TwinPrimes/ShortGapFrequency/LinearExpExponents.lean) | linear-exp-exponents-formal | proved | 4 | 11 | 0 | 2 | 8 | `exp_one_gt_2718`, `exp_one_lt_2719`, `exp_eight_gt`, `log_16_div_7_gt`, +13 more |
| [`LowerBox.lean`](TwinPrimes/ShortGapFrequency/LowerBox.lean) | lower-sieve-box | proved | 0 | 4 | 0 | 7 | 3 | `maxPrimes`, `maxBox`, `box`, `few_primes`, +7 more |
| [`LowerMoments.lean`](TwinPrimes/ShortGapFrequency/LowerMoments.lean) | lower-moments-bridge | conditional | 2 | 4 | 0 | 5 | 2 | `coords`, `coeff`, `Profile`, `cap`, +7 more |
| [`MultiPrimeExponents.lean`](TwinPrimes/ShortGapFrequency/MultiPrimeExponents.lean) | multi-prime-exponent-bounds | proved | 6 | 0 | 0 | 0 | 6 | `log_one_add_exp_gt`, `exp_one_lt_27183`, `step1_main_term`, `step2_margin`, +2 more |
| [`MultiPrimeExponents12.lean`](TwinPrimes/ShortGapFrequency/MultiPrimeExponents12.lean) | optimal-uniform-12-multi-prime-exponents | proved | 25 | 31 | 0 | 11 | 24 | `log_12_eq`, `log_12_gt`, `log_12_lt`, `exp_one_third_gt`, +43 more |
| [`MultiPrimeExponentsOptimal.lean`](TwinPrimes/ShortGapFrequency/MultiPrimeExponentsOptimal.lean) | optimal-uniform-multi-prime-exponents | proved | 17 | 21 | 0 | 8 | 16 | `log_16_eq`, `log_16_gt`, `log_16_lt`, `exp_neg_one_gt`, +26 more |
| [`MultiPrimeSieveBridge.lean`](TwinPrimes/ShortGapFrequency/MultiPrimeSieveBridge.lean) | general-km-sieve-bridge | proved | 12 | 0 | 1 | 2 | 12 | `exists_sparse_residue_class`, `card_filter_ne_mod_ge`, `exists_admissible_subset`, `subset_admissible_of_avoids`, +11 more |
| [`NecessaryGaps47.lean`](TwinPrimes/ShortGapFrequency/NecessaryGaps47.lean) | endpoint-consequence | conditional | 1 | 0 | 0 | 0 | 1 | `necessary_gaps` |
| [`PrimeRows.lean`](TwinPrimes/ShortGapFrequency/PrimeRows.lean) | prime-row-discrepancy | proved | 2 | 0 | 0 | 7 | 2 | `prime`, `predicted`, `discrepancy`, `residual`, +5 more |
| [`Progressions.lean`](TwinPrimes/ShortGapFrequency/Progressions.lean) | progression-cells | proved | 1 | 5 | 1 | 6 | 1 | `Cell`, `all`, `lcm_iff`, `meet`, +9 more |
| [`RowCount.lean`](TwinPrimes/ShortGapFrequency/RowCount.lean) | row-volume-count | proved | 2 | 5 | 0 | 3 | 2 | `vector`, `volume`, `in_pool`, `vol_pos`, +6 more |
| [`ShortInterval47.lean`](TwinPrimes/ShortGapFrequency/ShortInterval47.lean) | short-interval-reduction | conditional | 3 | 3 | 0 | 5 | 3 | `mainTerm`, `remainder`, `retained`, `Supported`, +7 more |
| [`SieveDefect47.lean`](TwinPrimes/ShortGapFrequency/SieveDefect47.lean) | sieve-defect-bound | proved | 2 | 5 | 0 | 4 | 2 | `divCell`, `div_iff`, `primesUnder`, `prime_below`, +7 more |
| [`SieveEdge.lean`](TwinPrimes/ShortGapFrequency/SieveEdge.lean) | sieve-edge-collision-packing | proved | 0 | 5 | 0 | 4 | 3 | `ordered`, `edge`, `ord_mem`, `collision`, +5 more |
| [`SieveEuler.lean`](TwinPrimes/ShortGapFrequency/SieveEuler.lean) | sieve-euler-harmonic-lower-bound | proved | 2 | 11 | 0 | 4 | 2 | `primesTo`, `pt_prime`, `pt_le`, `pt_mem`, +13 more |
| [`SieveIndividual.lean`](TwinPrimes/ShortGapFrequency/SieveIndividual.lean) | sieve-individual-upper-bound | proved | 1 | 3 | 0 | 2 | 1 | `combine`, `factor`, `bound`, `factor_pos`, +2 more |
| [`SieveLocal.lean`](TwinPrimes/ShortGapFrequency/SieveLocal.lean) | sieve-local-weight-bounds | proved | 1 | 5 | 0 | 5 | 1 | `good`, `ban`, `odds`, `weight`, +7 more |
| [`SieveMass.lean`](TwinPrimes/ShortGapFrequency/SieveMass.lean) | sieve-euler-mass-truncation | proved | 0 | 3 | 0 | 2 | 3 | `euler`, `price`, `full_mass`, `log_mass`, +1 more |
| [`SievePairs.lean`](TwinPrimes/ShortGapFrequency/SievePairs.lean) | sieve-pair-average-cost | proved | 1 | 0 | 0 | 0 | 1 | `average_cost` |
| [`SievePenalty.lean`](TwinPrimes/ShortGapFrequency/SievePenalty.lean) | sieve-penalty-bernoulli-bound | proved | 0 | 7 | 0 | 5 | 3 | `usable`, `small`, `penalty`, `cost`, +8 more |
| [`SievePeriod.lean`](TwinPrimes/ShortGapFrequency/SievePeriod.lean) | sieve-periodic-product-mean | proved | 3 | 5 | 0 | 4 | 3 | `size`, `Primes`, `cut`, `size_pos`, +8 more |
| [`SieveRange.lean`](TwinPrimes/ShortGapFrequency/SieveRange.lean) | sieve-range-cutoff-schedule | proved | 0 | 2 | 1 | 2 | 2 | `level`, `cutoff`, `RangeOK`, `level_pos`, +1 more |
| [`SieveSpike.lean`](TwinPrimes/ShortGapFrequency/SieveSpike.lean) | sieve-spike-divisor-expansion | proved | 1 | 5 | 0 | 3 | 1 | `spike`, `charge`, `envelope`, `spike_ge`, +5 more |
| [`SieveSquare.lean`](TwinPrimes/ShortGapFrequency/SieveSquare.lean) | sieve-selberg-square-bound | proved | 2 | 3 | 1 | 4 | 2 | `feat`, `mass`, `normSum`, `Local`, +6 more |
| [`SmallGapTransfer.lean`](TwinPrimes/ShortGapFrequency/SmallGapTransfer.lean) | combinatorial-exponent-transfer | proved | 5 | 0 | 0 | 0 | 5 | `choose_le_mul_choose_succ`, `sum_G_le_exact_plus_overfull`, `good_windows_lower_bound`, `card_le_mul_of_fiber_le`, +1 more |
| [`TiltedLinearExpExponents.lean`](TwinPrimes/ShortGapFrequency/TiltedLinearExpExponents.lean) | tilted-linear-exp-exponents-formal | proved | 3 | 4 | 0 | 2 | 7 | `log_5_div_2_gt`, `exp_neg_78_div_100_lt`, `exp_neg_187_div_100_lt`, `rpow_51_lt_inv_2000`, +5 more |
| [`UniformWHBridgeGen.lean`](TwinPrimes/ShortGapFrequency/UniformWHBridgeGen.lean) | general-uniform-wh-bridge | conditional | 9 | 0 | 3 | 3 | 12 | `MultiPrimeShortGapCert`, `MultiPrimeShortGapCert.toShortGapCert`, `toShortGapCert_spec`, `MomentBudget`, +11 more |
| [`UpperSieve47.lean`](TwinPrimes/ShortGapFrequency/UpperSieve47.lean) | upper-sieve-majorant | conditional | 2 | 0 | 0 | 0 | 2 | `upper_sieve`, `frequency_of_weights` |
| [`WHCert48Bridge.lean`](TwinPrimes/ShortGapFrequency/WHCert48Bridge.lean) | presieve-contract-bridge | conditional | 13 | 0 | 1 | 1 | 13 | `wh_tail_sum_le_half_eps`, `cert48_ratio_gt`, `cert48_margin_preserved_of_wh_budget`, `cert48_margin_preserved_of_half_eps`, +11 more |
| [`WHMomentDischarge.lean`](TwinPrimes/ShortGapFrequency/WHMomentDischarge.lean) | wh-moment-gain-discharge | conditional | 5 | 0 | 0 | 1 | 5 | `gain_quad_identity`, `gain_sum_lower`, `gain_field_of_mollification`, `WHMomentAtoms`, +2 more |
| [`WindowIncidence.lean`](TwinPrimes/ShortGapFrequency/WindowIncidence.lean) | window-incidence-combinatorics | proved | 2 | 0 | 0 | 0 | 2 | `sum_good_le_tail_add_windows`, `sub_le_windows` |

## SignedSumReduction

Folder: [`TwinPrimes/SignedSumReduction/`](TwinPrimes/SignedSumReduction/) · 3 modules · 13 theorems · 13 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Lambda2.lean`](TwinPrimes/SignedSumReduction/Lambda2.lean) | selberg-lambda2-reduction | conditional | 8 | 22 | 0 | 6 | 8 | `Lambda2`, `SLam2`, `alpha`, `SWc`, +11 more |
| [`PublishedInstances.lean`](TwinPrimes/SignedSumReduction/PublishedInstances.lean) | published-sp-reduction-instances | conditional | 2 | 5 | 0 | 0 | 2 | `log_ratio_lb`, `log3_lb`, `log_67_25_lb`, `log_68_25_lb`, +3 more |
| [`SignedSum.lean`](TwinPrimes/SignedSumReduction/SignedSum.lean) | signed-sum-twin-prime-reduction | conditional | 3 | 6 | 0 | 15 | 3 | `sifted`, `Npos`, `lam`, `Sp`, +20 more |

## Targets

Folder: [`TwinPrimes/Targets/`](TwinPrimes/Targets/) · 4 modules · 16 theorems · 16 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BoundedGapTarget.lean`](TwinPrimes/Targets/BoundedGapTarget.lean) | bounded-gap-combination-target | conditional | 5 | 0 | 0 | 1 | 5 | `h23TupleCert`, `bounded_gap_positivity`, `bounded_gap_positivity_of_449_margin`, `clipping_margin_beats_baseline`, +2 more |
| [`ParityChenTarget.lean`](TwinPrimes/Targets/ParityChenTarget.lean) | target | conditional | 3 | 0 | 0 | 0 | 3 | `twin_lower_of_parity_and_chen`, `parity_energy_dominates_twin_loss`, `chen_and_three_family_compatible` |
| [`ShortGapTarget.lean`](TwinPrimes/Targets/ShortGapTarget.lean) | short-gap-combination-target | conditional | 5 | 0 | 0 | 0 | 5 | `uniform_frequency_reduction`, `combined_short_gap_frequency`, `explicit_exponent_monotonicity`, `exponent_hierarchy_from_contracts`, +1 more |
| [`UpperTarget.lean`](TwinPrimes/Targets/UpperTarget.lean) | target | conditional-on:UpperBoundCert,TwoBandCreditSpec | 3 | 0 | 0 | 0 | 3 | `upper_below_315`, `upper_below_315_of_two_band`, `upper_below_315_threshold` |

## TwinUpperBound

Folder: [`TwinPrimes/TwinUpperBound/`](TwinPrimes/TwinUpperBound/) · 36 modules · 384 theorems · 268 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`AffineCellCover.lean`](TwinPrimes/TwinUpperBound/AffineCellCover.lean) | certificate | unconditional | 19 | 0 | 2 | 14 | 10 | `hi`, `lo`, `upper`, `lower`, +31 more |
| [`BoxSeparationDischarge.lean`](TwinPrimes/TwinUpperBound/BoxSeparationDischarge.lean) | box-separation-discharge | proved | 6 | 0 | 0 | 1 | 6 | `disjoint_prime_pair_mul_inj`, `small_divisor_merge_injective`, `disjoint_prime_box_coeff_le_one`, `trilinearLevel`, +3 more |
| [`BuchstabSlices.lean`](TwinPrimes/TwinUpperBound/BuchstabSlices.lean) | theorem | unconditional | 7 | 0 | 0 | 3 | 2 | `Rough`, `sift`, `slice`, `mem_sift`, +6 more |
| [`ChordKernel1.lean`](TwinPrimes/TwinUpperBound/ChordKernel1.lean) | helper | unconditional | 2 | 0 | 0 | 1 | 2 | `coord`, `clipped_chord`, `mean_gain` |
| [`ChordKernel2.lean`](TwinPrimes/TwinUpperBound/ChordKernel2.lean) | helper | unconditional | 8 | 0 | 1 | 10 | 3 | `Box`, `Valid`, `bound`, `pair_bound`, +15 more |
| [`ChordKernel3.lean`](TwinPrimes/TwinUpperBound/ChordKernel3.lean) | helper | unconditional | 7 | 0 | 0 | 1 | 3 | `idx`, `ceil_bound`, `ceil_le`, `grid`, +4 more |
| [`ChordQuadrature.lean`](TwinPrimes/TwinUpperBound/ChordQuadrature.lean) | helper | unconditional | 11 | 0 | 1 | 5 | 11 | `invMean`, `denom`, `weight`, `line`, +13 more |
| [`Corners.lean`](TwinPrimes/TwinUpperBound/Corners.lean) | helper | unconditional | 13 | 0 | 0 | 7 | 12 | `P`, `Z`, `clip`, `affine_chord`, +15 more |
| [`Cutoff.lean`](TwinPrimes/TwinUpperBound/Cutoff.lean) | certificate | unconditional | 7 | 0 | 0 | 5 | 4 | `term`, `logFloorSum`, `log_floor_sum`, `ceil_bound`, +5 more |
| [`DelayScanMonotone.lean`](TwinPrimes/TwinUpperBound/DelayScanMonotone.lean) | helper | unconditional | 15 | 0 | 0 | 5 | 3 | `R`, `idx`, `delay`, `upper`, +16 more |
| [`DepositScanRecursion.lean`](TwinPrimes/TwinUpperBound/DepositScanRecursion.lean) | helper | unconditional | 12 | 0 | 1 | 11 | 3 | `Row`, `deposit`, `scan`, `envelope`, +20 more |
| [`DoubledWeightCredit.lean`](TwinPrimes/TwinUpperBound/DoubledWeightCredit.lean) | helper | unconditional | 26 | 0 | 0 | 11 | 18 | `base`, `exceptional`, `rhs`, `primeWeight`, +33 more |
| [`DyadicWindowing.lean`](TwinPrimes/TwinUpperBound/DyadicWindowing.lean) | theorem | unconditional | 9 | 0 | 0 | 6 | 1 | `twins`, `window`, `count`, `localCount`, +11 more |
| [`EnhancedBetaBound.lean`](TwinPrimes/TwinUpperBound/EnhancedBetaBound.lean) | theorem | conditional-on:WindowEstimate,Evaluations | 28 | 0 | 2 | 15 | 15 | `D`, `referencePrice`, `Inputs`, `price`, +41 more |
| [`FifthCutShift.lean`](TwinPrimes/TwinUpperBound/FifthCutShift.lean) | certificate | unconditional | 26 | 0 | 0 | 13 | 26 | `hi`, `lo`, `level`, `hi_spec`, +35 more |
| [`FifthEdgeBound.lean`](TwinPrimes/TwinUpperBound/FifthEdgeBound.lean) | theorem | conditional-on:Hyp | 3 | 0 | 0 | 2 | 3 | `fifth`, `edges`, `fifth_bound`, `edges_bound`, +1 more |
| [`FiveMarkSign.lean`](TwinPrimes/TwinUpperBound/FiveMarkSign.lean) | helper | unconditional | 7 | 0 | 0 | 0 | 7 | `after_five`, `after_four`, `small_lower`, `combine`, +3 more |
| [`FixedCutoffBridge.lean`](TwinPrimes/TwinUpperBound/FixedCutoffBridge.lean) | theorem | conditional-on:Hyp | 5 | 0 | 1 | 7 | 5 | `Choice`, `extended`, `fine`, `u`, +9 more |
| [`GreedyChainCut.lean`](TwinPrimes/TwinUpperBound/GreedyChainCut.lean) | helper | unconditional | 14 | 0 | 0 | 9 | 8 | `mass`, `lead`, `Early`, `Cut`, +19 more |
| [`IntervalQuadrature.lean`](TwinPrimes/TwinUpperBound/IntervalQuadrature.lean) | helper | unconditional | 2 | 0 | 0 | 5 | 1 | `idx`, `term`, `q`, `grid`, +3 more |
| [`LocalWindowTransfer.lean`](TwinPrimes/TwinUpperBound/LocalWindowTransfer.lean) | theorem | conditional-on:WindowEstimate,Evaluations | 9 | 0 | 2 | 5 | 4 | `T`, `Terms`, `ordinary`, `coefficient`, +12 more |
| [`PascadiAdmissibilityCert.lean`](TwinPrimes/TwinUpperBound/PascadiAdmissibilityCert.lean) | pascadi-prop44-admissibility | proved | 6 | 0 | 0 | 1 | 6 | `Pascadi44Valid`, `trilinearLevel_linear_bounds`, `pascadi44_case1_admissible`, `pascadi44_case2_admissible`, +3 more |
| [`PascadiPlacement.lean`](TwinPrimes/TwinUpperBound/PascadiPlacement.lean) | helper | unconditional | 9 | 0 | 0 | 4 | 9 | `Room`, `any_split`, `Good`, `selected`, +9 more |
| [`Ratio.lean`](TwinPrimes/TwinUpperBound/Ratio.lean) | helper | unconditional | 9 | 0 | 0 | 2 | 9 | `ratio`, `insert_eq`, `insert_bound`, `Legal`, +7 more |
| [`SignedMajorant.lean`](TwinPrimes/TwinUpperBound/SignedMajorant.lean) | helper | unconditional | 9 | 0 | 0 | 4 | 9 | `signed_majorant`, `omitted_group`, `old_ceiling`, `new_level`, +9 more |
| [`SignedWindowIdentity.lean`](TwinPrimes/TwinUpperBound/SignedWindowIdentity.lean) | theorem | unconditional | 25 | 0 | 2 | 16 | 17 | `base`, `mem_base`, `window_eq_image`, `primeInd`, +35 more |
| [`SingularSeriesEndpoints.lean`](TwinPrimes/TwinUpperBound/SingularSeriesEndpoints.lean) | theorem | unconditional | 16 | 0 | 0 | 8 | 12 | `oddPrimes`, `factor`, `twinConstant`, `two`, +20 more |
| [`Slope.lean`](TwinPrimes/TwinUpperBound/Slope.lean) | helper | unconditional | 17 | 0 | 0 | 6 | 15 | `gridSlope`, `normed`, `single`, `chain`, +19 more |
| [`Squares.lean`](TwinPrimes/TwinUpperBound/Squares.lean) | helper | unconditional | 9 | 0 | 0 | 4 | 6 | `fiber`, `allPairs`, `pairs`, `exceptional`, +9 more |
| [`Support.lean`](TwinPrimes/TwinUpperBound/Support.lean) | helper | unconditional | 2 | 0 | 0 | 1 | 2 | `Allowed`, `insert_small`, `length_range` |
| [`ThirdCell.lean`](TwinPrimes/TwinUpperBound/ThirdCell.lean) | helper | unconditional | 3 | 0 | 0 | 0 | 3 | `movement`, `density_tangent`, `affine_lower` |
| [`ThirdMarkRecovery.lean`](TwinPrimes/TwinUpperBound/ThirdMarkRecovery.lean) | theorem | conditional-on:Hyp | 8 | 0 | 0 | 4 | 8 | `revised`, `routed`, `recovered`, `revised_lt`, +8 more |
| [`TwinUpper316.lean`](TwinPrimes/TwinUpperBound/TwinUpper316.lean) | theorem | conditional-on:Hyp | 9 | 0 | 0 | 3 | 9 | `dense`, `lastChoice`, `dense_bound`, `final_bound`, +8 more |
| [`TwoBandCore.lean`](TwinPrimes/TwinUpperBound/TwoBandCore.lean) | theorem | unconditional | 4 | 0 | 0 | 4 | 4 | `primeIndicator`, `R`, `marks`, `weight`, +4 more |
| [`TwoBandExtended.lean`](TwinPrimes/TwinUpperBound/TwoBandExtended.lean) | theorem | unconditional | 8 | 0 | 0 | 0 | 8 | `direction`, `correction`, `discard`, `recover`, +4 more |
| [`Volume.lean`](TwinPrimes/TwinUpperBound/Volume.lean) | helper | unconditional | 14 | 0 | 0 | 4 | 4 | `F`, `cube`, `fraction`, `cast_fraction`, +2 more |

## TwistedWeights

Folder: [`TwinPrimes/TwistedWeights/`](TwinPrimes/TwistedWeights/) · 4 modules · 40 theorems · 31 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`ImpliesTwinPrimes.lean`](TwinPrimes/TwistedWeights/ImpliesTwinPrimes.lean) | quadratic-twist-twin-prime-reduction | conditional | 4 | 2 | 0 | 4 | 3 | `SFtwist`, `SFtwistBad`, `HSFtwist`, `HSFtwistBad`, +4 more |
| [`Quadratic.lean`](TwinPrimes/TwistedWeights/Quadratic.lean) | quadratic-twist-identity | proved | 14 | 0 | 0 | 1 | 8 | `Ftwist`, `Ftwist_prime`, `one_sub_Ftwist_prime_le`, `Ftwist_semiprime`, +11 more |
| [`QuarticGaussian.lean`](TwinPrimes/TwistedWeights/QuarticGaussian.lean) | quartic-gaussian-twist-reduction | conditional | 12 | 2 | 0 | 6 | 9 | `IsQuarticVal`, `Ftwist4`, `SFtwist4`, `SFtwist4Bad`, +14 more |
| [`SexticEisenstein.lean`](TwinPrimes/TwistedWeights/SexticEisenstein.lean) | sextic-eisenstein-twist-reduction | conditional | 10 | 2 | 0 | 8 | 11 | `IsEisensteinSexticVal`, `z6mulRe`, `z6mulIm`, `Ftwist6Sextic`, +15 more |

## WFlatWeights

Folder: [`TwinPrimes/WFlatWeights/`](TwinPrimes/WFlatWeights/) · 5 modules · 56 theorems · 46 axiom checks

| Module | Role | Status | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Definition.lean`](TwinPrimes/WFlatWeights/Definition.lean) | wflat-weight-reduction | conditional | 5 | 14 | 0 | 3 | 5 | `Wflat`, `SWflat`, `HSWflat`, `Wflat_prime`, +4 more |
| [`ExtensionU4U5.lean`](TwinPrimes/WFlatWeights/ExtensionU4U5.lean) | wflat2-u45-pascadi-extension | conditional | 21 | 18 | 0 | 15 | 20 | `Lbound4`, `Lbound4_eq_simplified`, `Lbound4_eq_Lbound_at_four`, `HPasc4`, +37 more |
| [`FunctionalRigidity.lean`](TwinPrimes/WFlatWeights/FunctionalRigidity.lean) | wflat2-functional-rigidity-and-cubic-twist | conditional | 12 | 2 | 0 | 8 | 12 | `Wflat2_functional_rigidity_c0_g1`, `Wflat2_functional_rigidity_g2_ge_one_sixth`, `Wflat2_phase_transition_at_six`, `IsEisensteinCubicVal`, +16 more |
| [`Rigidity.lean`](TwinPrimes/WFlatWeights/Rigidity.lean) | wflat-signed-rigidity | proved | 12 | 0 | 0 | 2 | 5 | `Wa`, `Wa_eq_linear_Wflat`, `Wa_half_eq_Wflat`, `Wa_prime`, +10 more |
| [`SiegelCharacters.lean`](TwinPrimes/WFlatWeights/SiegelCharacters.lean) | wflat-siegel-character-split | conditional | 6 | 0 | 0 | 4 | 4 | `SchiWflat`, `SchiErr`, `SWflat_eq_SchiWflat_add_SchiErr`, `HSchiWflat`, +6 more |

## Verification

Run `python scripts/build_atlas.py --check` to verify index determinism and static hygiene, or `lake build <Target>` (see `lakefile.toml` for per-domain targets such as `TwinPrimesTwinUpperBound` or `TwinPrimesBoundedGapSieve`). See [CONTRIBUTING.md](CONTRIBUTING.md#reproduce-the-build) for full Lean build instructions.
