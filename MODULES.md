# Lean theorem index

[Home](README.md) · [Combination Map](COMBINATION-MAP.md) · [Contribute](CONTRIBUTING.md) · [Name aliases](ALIASES.md)

Generated deterministically by `scripts/build_atlas.py` (verify with `python scripts/build_atlas.py --check`). See [COMBINATION-MAP.md](COMBINATION-MAP.md) for cross-track combination routes and open conditional interfaces.

## Summary

- **Modules**: **143** across **15** domains
- **Theorems**: **921** (`lemma`: 236, `structure`: 32, `def`: 575)
- **Axiom checks (`#print axioms`)**: **660**
- **Hygiene gate**: **PASS** (`0` sorry, `0` axiom decls, `0` native_decide, `0` local paths)
- **Machine-readable index**: [`public-index.json`](public-index.json) (corpus SHA-256 `fff7465d5397`)

## Domains

| Domain | Modules | Theorems | Lemmas | Structures | Defs | `#print axioms` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [`Bilinear`](#bilinear) | 3 | 34 | 8 | 0 | 11 | 40 |
| [`Chen`](#chen) | 4 | 15 | 0 | 0 | 25 | 12 |
| [`Contracts`](#contracts) | 5 | 0 | 0 | 14 | 9 | 0 |
| [`Dispersion`](#dispersion) | 2 | 12 | 0 | 0 | 17 | 10 |
| [`FTwist`](#ftwist) | 4 | 40 | 6 | 0 | 19 | 31 |
| [`Flipper`](#flipper) | 5 | 60 | 10 | 0 | 7 | 60 |
| [`Gaps`](#gaps) | 4 | 16 | 0 | 0 | 1 | 16 |
| [`Geometry`](#geometry) | 3 | 18 | 13 | 0 | 2 | 11 |
| [`Parity`](#parity) | 18 | 79 | 15 | 0 | 50 | 62 |
| [`Reduction`](#reduction) | 3 | 13 | 33 | 0 | 21 | 13 |
| [`ShortGaps`](#shortgaps) | 34 | 108 | 87 | 6 | 127 | 25 |
| [`Sieve`](#sieve) | 15 | 83 | 30 | 0 | 59 | 74 |
| [`Targets`](#targets) | 4 | 15 | 0 | 0 | 0 | 15 |
| [`Upper`](#upper) | 34 | 372 | 0 | 12 | 195 | 245 |
| [`WFlat`](#wflat) | 5 | 56 | 34 | 0 | 32 | 46 |

## Bilinear

Folder: [`TwinPrimes/Bilinear/`](TwinPrimes/Bilinear/) · 3 modules · 34 theorems · 40 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`CauchyHardCore.lean`](TwinPrimes/Bilinear/CauchyHardCore.lean) | 13 | 3 | 0 | 0 | 16 | `four_mul_log_552_448_lt`, `lichtman_mul_log_561_439_lt`, `pascadi58_mul_log_564_436_lt`, `twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core`, +12 more |
| [`OcticCauchy.lean`](TwinPrimes/Bilinear/OcticCauchy.lean) | 17 | 5 | 0 | 11 | 20 | `log_7_6_lb`, `Lbound4_9_2_lb`, `two_mul_log_603_397_lt`, `twin_primes_of_Wflat2_PascadiMulti_u450`, +28 more |
| [`ParityExclusion.lean`](TwinPrimes/Bilinear/ParityExclusion.lean) | 4 | 0 | 0 | 0 | 4 | `global_parity_excess_le_two_mul_err`, `radial_slice_excess_bound`, `asymptotic_exclusion_of_global_parity_adversary`, `radial_dilution_conservation` |

## Chen

Folder: [`TwinPrimes/Chen/`](TwinPrimes/Chen/) · 4 modules · 15 theorems · 12 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`DisjointRemoval.lean`](TwinPrimes/Chen/DisjointRemoval.lean) | 4 | 0 | 0 | 8 | 1 | `eligible`, `kept`, `removed`, `fiber`, +5 more |
| [`ExponentPacking.lean`](TwinPrimes/Chen/ExponentPacking.lean) | 2 | 0 | 0 | 1 | 2 | `fits`, `three`, `budgets` |
| [`IntegratedEnvelope.lean`](TwinPrimes/Chen/IntegratedEnvelope.lean) | 3 | 0 | 0 | 8 | 3 | `L`, `J`, `JT`, `cost`, +7 more |
| [`PascadiReturn.lean`](TwinPrimes/Chen/PascadiReturn.lean) | 6 | 0 | 0 | 8 | 6 | `tests`, `Small`, `Pair`, `Cover`, +10 more |

## Contracts

Folder: [`TwinPrimes/Contracts/`](TwinPrimes/Contracts/) · 5 modules · 0 theorems · 0 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BoundedGapContract.lean`](TwinPrimes/Contracts/BoundedGapContract.lean) | 0 | 0 | 3 | 1 | 0 | `AdmissibleTupleCert`, `ClippingMarginCert`, `SignedEnergyBound`, `marginMatchesEnergy` |
| [`GapInteriorContract.lean`](TwinPrimes/Contracts/GapInteriorContract.lean) | 0 | 0 | 2 | 1 | 0 | `InteriorDisagreementSpec`, `MultidimBlockAlloc`, `mdThresholdFormula` |
| [`ParityChenContract.lean`](TwinPrimes/Contracts/ParityChenContract.lean) | 0 | 0 | 3 | 0 | 0 | `ParityBarrierSpec`, `ThreeFamilyWeightSpec`, `ChenLowerCert` |
| [`ShortGapContract.lean`](TwinPrimes/Contracts/ShortGapContract.lean) | 0 | 0 | 3 | 4 | 0 | `UniformPreSieve`, `ShortGapCert`, `MultiPrimeExponentBound`, `preSieveMatchesCert`, +3 more |
| [`UpperSieveContract.lean`](TwinPrimes/Contracts/UpperSieveContract.lean) | 0 | 0 | 3 | 3 | 0 | `CutoffSpec`, `UpperBoundCert`, `TwoBandCreditSpec`, `compatibleCutoffs`, +2 more |

## Dispersion

Folder: [`TwinPrimes/Dispersion/`](TwinPrimes/Dispersion/) · 2 modules · 12 theorems · 10 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`FourSizesObstruction.lean`](TwinPrimes/Dispersion/FourSizesObstruction.lean) | 4 | 0 | 0 | 13 | 4 | `unitSize`, `y`, `s`, `big`, +13 more |
| [`IncidenceAndGreedy.lean`](TwinPrimes/Dispersion/IncidenceAndGreedy.lean) | 8 | 0 | 0 | 4 | 6 | `fifth`, `rankTwo`, `fits`, `ceiling`, +6 more |

## FTwist

Folder: [`TwinPrimes/FTwist/`](TwinPrimes/FTwist/) · 4 modules · 40 theorems · 31 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`ImpliesTwinPrimes.lean`](TwinPrimes/FTwist/ImpliesTwinPrimes.lean) | 4 | 2 | 0 | 4 | 3 | `SFtwist`, `SFtwistBad`, `HSFtwist`, `HSFtwistBad`, +4 more |
| [`Quadratic.lean`](TwinPrimes/FTwist/Quadratic.lean) | 14 | 0 | 0 | 1 | 8 | `Ftwist`, `Ftwist_prime`, `one_sub_Ftwist_prime_le`, `Ftwist_semiprime`, +11 more |
| [`QuarticGaussian.lean`](TwinPrimes/FTwist/QuarticGaussian.lean) | 12 | 2 | 0 | 6 | 9 | `IsQuarticVal`, `Ftwist4`, `SFtwist4`, `SFtwist4Bad`, +14 more |
| [`SexticEisenstein.lean`](TwinPrimes/FTwist/SexticEisenstein.lean) | 10 | 2 | 0 | 8 | 11 | `IsEisensteinSexticVal`, `z6mulRe`, `z6mulIm`, `Ftwist6Sextic`, +15 more |

## Flipper

Folder: [`TwinPrimes/Flipper/`](TwinPrimes/Flipper/) · 5 modules · 60 theorems · 60 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`AntiPairK38.lean`](TwinPrimes/Flipper/AntiPairK38.lean) | 9 | 0 | 0 | 1 | 9 | `anti_pair_weight_nonneg`, `anti_pair_weight_zero_of_both_neg`, `anti_pair_expect_uncond`, `anti_pair_expect_cond_end`, +6 more |
| [`CubicK23.lean`](TwinPrimes/Flipper/CubicK23.lean) | 9 | 0 | 0 | 1 | 9 | `hypercubeExpect_cubic_uncond`, `hypercubeExpect_cubic_cond`, `cubicFlipperBoost`, `hypercubeExpect_cubic_ratio_eq`, +6 more |
| [`LinearK37Siegel.lean`](TwinPrimes/Flipper/LinearK37Siegel.lean) | 21 | 0 | 0 | 2 | 21 | `linear_flipper_37_beats_OpenAI`, `linear_flipper_37_beats_SongYue`, `hypercubeExpect_quad_3_1_3_uncond`, `hypercubeExpect_quad_3_1_3_cond`, +19 more |
| [`QuadraticK37.lean`](TwinPrimes/Flipper/QuadraticK37.lean) | 12 | 2 | 0 | 1 | 12 | `hypercubeExpect_quad_uncond`, `hypercubeExpect_quad_cond`, `quadFlipperBoost`, `hypercubeExpect_quad_ratio_eq`, +11 more |
| [`QuarticK23.lean`](TwinPrimes/Flipper/QuarticK23.lean) | 9 | 8 | 0 | 2 | 9 | `hypercubeExpect`, `hypercubeExpect_const`, `hypercubeExpect_add`, `hypercubeExpect_mul_const`, +15 more |

## Gaps

Folder: [`TwinPrimes/Gaps/`](TwinPrimes/Gaps/) · 4 modules · 16 theorems · 16 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`EmptyGridBlock.lean`](TwinPrimes/Gaps/EmptyGridBlock.lean) | 1 | 0 | 0 | 0 | 1 | `empty_grid_block_of_gap` |
| [`GapInteriorUniform.lean`](TwinPrimes/Gaps/GapInteriorUniform.lean) | 6 | 0 | 0 | 0 | 6 | `markov_fourth_moment_card`, `disagreement_fourth_moment_bound`, `dyadic_shell_geometric_sum`, `disjoint_large_gaps_card`, +2 more |
| [`LimitPointsMultidim.lean`](TwinPrimes/Gaps/LimitPointsMultidim.lean) | 8 | 0 | 0 | 0 | 8 | `outer_block_quadratic_ineq`, `inner_block_linear_quad_ineq`, `pigeonhole_consecutive_singletons`, `asymmetric_block_threshold`, +4 more |
| [`PairStrictKernel.lean`](TwinPrimes/Gaps/PairStrictKernel.lean) | 1 | 0 | 0 | 1 | 1 | `K`, `pair_strict_kernel` |

## Geometry

Folder: [`TwinPrimes/Geometry/`](TwinPrimes/Geometry/) · 3 modules · 18 theorems · 11 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BenoistHilbertCodim2.lean`](TwinPrimes/Geometry/BenoistHilbertCodim2.lean) | 3 | 6 | 0 | 1 | 3 | `h3_dup`, `h3_dup_mono_right`, `two_mul_h3_dup_diag`, `h3_dup_one_two`, +6 more |
| [`HypersurfaceCeiling.lean`](TwinPrimes/Geometry/HypersurfaceCeiling.lean) | 9 | 1 | 0 | 1 | 4 | `hypersurface_base_n2`, `choose_step_n`, `hypersurface_family_exponent_nat`, `hypersurface_family_exponent_le_five_sixths`, +7 more |
| [`QuadricIntersections.lean`](TwinPrimes/Geometry/QuadricIntersections.lean) | 6 | 6 | 0 | 0 | 4 | `choose_two_le_choose`, `all_quadric_ci_exponent_nat`, `all_quadric_ci_exponent_le_five_sixths`, `hyperelliptic_family_exponent_le_five_sixths`, +3 more |

## Parity

Folder: [`TwinPrimes/Parity/`](TwinPrimes/Parity/) · 18 modules · 79 theorems · 62 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BlockRigidity.lean`](TwinPrimes/Parity/BlockRigidity.lean) | 1 | 0 | 0 | 1 | 1 | `alt`, `tensor` |
| [`CarrySquare.lean`](TwinPrimes/Parity/CarrySquare.lean) | 4 | 0 | 0 | 0 | 3 | `carry_bound`, `square_of_short_product`, `witness_boundary_B54` |
| [`CentralQuadratic.lean`](TwinPrimes/Parity/CentralQuadratic.lean) | 9 | 0 | 0 | 3 | 4 | `f`, `gap`, `margin`, `f_zero`, +8 more |
| [`CommonWeight.lean`](TwinPrimes/Parity/CommonWeight.lean) | 3 | 0 | 0 | 4 | 3 | `ExactOn`, `combination`, `exact_combination`, `obstruction`, +3 more |
| [`DisjointBlocks.lean`](TwinPrimes/Parity/DisjointBlocks.lean) | 2 | 0 | 0 | 1 | 1 | `block`, `second_block_strict` |
| [`GramLift.lean`](TwinPrimes/Parity/GramLift.lean) | 2 | 0 | 0 | 0 | 1 | `norm_le_twice_image`, `solve` |
| [`OddCorrelation.lean`](TwinPrimes/Parity/OddCorrelation.lean) | 3 | 0 | 0 | 4 | 3 | `bracket`, `g`, `oddBlock`, `signed_identity`, +3 more |
| [`ParityObstruction.lean`](TwinPrimes/Parity/ParityObstruction.lean) | 10 | 0 | 0 | 0 | 10 | `coupling_surplus_identity`, `coupling_rho_lower_bound`, `coupling_rho_numeric_j2f`, `coupling_rho_gain_h1h1`, +6 more |
| [`PartitionMass.lean`](TwinPrimes/Parity/PartitionMass.lean) | 4 | 0 | 0 | 1 | 4 | `perturb`, `row`, `admissible`, `mass`, +1 more |
| [`Rank4DivisorTest.lean`](TwinPrimes/Parity/Rank4DivisorTest.lean) | 5 | 1 | 0 | 7 | 5 | `ind`, `psiRaw1`, `psiRaw2`, `pairTerm`, +8 more |
| [`Rank4ThresholdCert.lean`](TwinPrimes/Parity/Rank4ThresholdCert.lean) | 7 | 14 | 0 | 18 | 2 | `log_ge_atanh5`, `log_le_atanh7`, `R1`, `R2`, +24 more |
| [`SevenBands.lean`](TwinPrimes/Parity/SevenBands.lean) | 3 | 0 | 0 | 0 | 3 | `budgets`, `margin`, `blend` |
| [`SignedResidues.lean`](TwinPrimes/Parity/SignedResidues.lean) | 2 | 0 | 0 | 0 | 2 | `translation`, `forced` |
| [`SignedTrees.lean`](TwinPrimes/Parity/SignedTrees.lean) | 5 | 0 | 0 | 2 | 4 | `flip`, `signed`, `branches`, `pathRestriction`, +3 more |
| [`ThreeFamilyWeight.lean`](TwinPrimes/Parity/ThreeFamilyWeight.lean) | 1 | 0 | 0 | 0 | 1 | `exists_corrected_weight` |
| [`TwinRemovalPrice.lean`](TwinPrimes/Parity/TwinRemovalPrice.lean) | 1 | 0 | 0 | 0 | 1 | `twin_removal_price` |
| [`TwoCorrections.lean`](TwinPrimes/Parity/TwoCorrections.lean) | 6 | 0 | 0 | 4 | 3 | `initial`, `primeStep`, `corrected`, `defect`, +6 more |
| [`WeightBudget.lean`](TwinPrimes/Parity/WeightBudget.lean) | 11 | 0 | 0 | 5 | 11 | `a`, `b`, `s`, `σ`, +12 more |

## Reduction

Folder: [`TwinPrimes/Reduction/`](TwinPrimes/Reduction/) · 3 modules · 13 theorems · 13 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Lambda2.lean`](TwinPrimes/Reduction/Lambda2.lean) | 8 | 22 | 0 | 6 | 8 | `Lambda2`, `SLam2`, `alpha`, `SWc`, +11 more |
| [`PublishedInstances.lean`](TwinPrimes/Reduction/PublishedInstances.lean) | 2 | 5 | 0 | 0 | 2 | `log_ratio_lb`, `log3_lb`, `log_67_25_lb`, `log_68_25_lb`, +3 more |
| [`SignedSum.lean`](TwinPrimes/Reduction/SignedSum.lean) | 3 | 6 | 0 | 15 | 3 | `sifted`, `Npos`, `lam`, `Sp`, +20 more |

## ShortGaps

Folder: [`TwinPrimes/ShortGaps/`](TwinPrimes/ShortGaps/) · 34 modules · 108 theorems · 25 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Boundary.lean`](TwinPrimes/ShortGaps/Boundary.lean) | 1 | 3 | 0 | 0 | 0 | `powers_lower_order`, `poly_error`, `row_budget`, `eventual_edge` |
| [`Bridge.lean`](TwinPrimes/ShortGaps/Bridge.lean) | 4 | 0 | 0 | 4 | 0 | `primeSites`, `WeightInput`, `all49`, `UpperInput`, +3 more |
| [`CellModel.lean`](TwinPrimes/ShortGaps/CellModel.lean) | 1 | 5 | 0 | 3 | 0 | `cells`, `res`, `pack_form`, `rowPool`, +5 more |
| [`Cert48Signed.lean`](TwinPrimes/ShortGaps/Cert48Signed.lean) | 4 | 0 | 0 | 9 | 0 | `mass`, `full`, `positive`, `negative`, +9 more |
| [`Completion.lean`](TwinPrimes/ShortGaps/Completion.lean) | 3 | 0 | 0 | 4 | 0 | `modulus`, `loss`, `traceBound`, `primeEstimates`, +3 more |
| [`Decay.lean`](TwinPrimes/ShortGaps/Decay.lean) | 2 | 0 | 0 | 1 | 0 | `QuadraticDecay`, `fourier_cost`, `corrected49` |
| [`Defect.lean`](TwinPrimes/ShortGaps/Defect.lean) | 2 | 5 | 0 | 4 | 0 | `divCell`, `div_iff`, `primesUnder`, `prime_below`, +7 more |
| [`Endpoint.lean`](TwinPrimes/ShortGaps/Endpoint.lean) | 1 | 0 | 0 | 0 | 1 | `necessary_gaps` |
| [`Forms.lean`](TwinPrimes/ShortGaps/Forms.lean) | 3 | 0 | 1 | 1 | 0 | `Shape`, `Family`, `obtain_moments`, `obtain_weights`, +1 more |
| [`GapFromRows.lean`](TwinPrimes/ShortGaps/GapFromRows.lean) | 4 | 2 | 0 | 4 | 0 | `net`, `joint`, `overload`, `AverageInput`, +4 more |
| [`Gram.lean`](TwinPrimes/ShortGaps/Gram.lean) | 3 | 2 | 1 | 7 | 0 | `Form`, `eval`, `l1`, `pairing`, +9 more |
| [`LowerBox.lean`](TwinPrimes/ShortGaps/LowerBox.lean) | 0 | 4 | 0 | 7 | 0 | `maxPrimes`, `maxBox`, `box`, `few_primes`, +7 more |
| [`LowerMoments.lean`](TwinPrimes/ShortGaps/LowerMoments.lean) | 2 | 4 | 0 | 5 | 0 | `coords`, `coeff`, `Profile`, `cap`, +7 more |
| [`MultiPrimeExponents.lean`](TwinPrimes/ShortGaps/MultiPrimeExponents.lean) | 6 | 0 | 0 | 0 | 6 | `log_one_add_exp_gt`, `exp_one_lt_27183`, `step1_main_term`, `step2_margin`, +2 more |
| [`PrimeRows.lean`](TwinPrimes/ShortGaps/PrimeRows.lean) | 2 | 0 | 0 | 7 | 0 | `prime`, `predicted`, `discrepancy`, `residual`, +5 more |
| [`Progressions.lean`](TwinPrimes/ShortGaps/Progressions.lean) | 1 | 5 | 1 | 6 | 0 | `Cell`, `all`, `lcm_iff`, `meet`, +9 more |
| [`RowCount.lean`](TwinPrimes/ShortGaps/RowCount.lean) | 2 | 5 | 0 | 3 | 0 | `vector`, `volume`, `in_pool`, `vol_pos`, +6 more |
| [`Short.lean`](TwinPrimes/ShortGaps/Short.lean) | 3 | 3 | 0 | 5 | 0 | `mainTerm`, `remainder`, `retained`, `Supported`, +7 more |
| [`SieveEdge.lean`](TwinPrimes/ShortGaps/SieveEdge.lean) | 0 | 5 | 0 | 4 | 0 | `ordered`, `edge`, `ord_mem`, `collision`, +5 more |
| [`SieveEuler.lean`](TwinPrimes/ShortGaps/SieveEuler.lean) | 2 | 11 | 0 | 4 | 0 | `primesTo`, `pt_prime`, `pt_le`, `pt_mem`, +13 more |
| [`SieveIndividual.lean`](TwinPrimes/ShortGaps/SieveIndividual.lean) | 1 | 3 | 0 | 2 | 0 | `combine`, `factor`, `bound`, `factor_pos`, +2 more |
| [`SieveLocal.lean`](TwinPrimes/ShortGaps/SieveLocal.lean) | 1 | 5 | 0 | 5 | 0 | `good`, `ban`, `odds`, `weight`, +7 more |
| [`SieveMass.lean`](TwinPrimes/ShortGaps/SieveMass.lean) | 0 | 3 | 0 | 2 | 0 | `euler`, `price`, `full_mass`, `log_mass`, +1 more |
| [`SievePairs.lean`](TwinPrimes/ShortGaps/SievePairs.lean) | 1 | 0 | 0 | 0 | 0 | `average_cost` |
| [`SievePenalty.lean`](TwinPrimes/ShortGaps/SievePenalty.lean) | 0 | 7 | 0 | 5 | 0 | `usable`, `small`, `penalty`, `cost`, +8 more |
| [`SievePeriod.lean`](TwinPrimes/ShortGaps/SievePeriod.lean) | 3 | 5 | 0 | 4 | 0 | `size`, `Primes`, `cut`, `size_pos`, +8 more |
| [`SieveRange.lean`](TwinPrimes/ShortGaps/SieveRange.lean) | 0 | 2 | 1 | 2 | 0 | `level`, `cutoff`, `RangeOK`, `level_pos`, +1 more |
| [`SieveSpike.lean`](TwinPrimes/ShortGaps/SieveSpike.lean) | 1 | 5 | 0 | 3 | 0 | `spike`, `charge`, `envelope`, `spike_ge`, +5 more |
| [`SieveSquare.lean`](TwinPrimes/ShortGaps/SieveSquare.lean) | 2 | 3 | 1 | 4 | 0 | `feat`, `mass`, `normSum`, `Local`, +6 more |
| [`SmallGapTransfer.lean`](TwinPrimes/ShortGaps/SmallGapTransfer.lean) | 5 | 0 | 0 | 0 | 5 | `choose_le_mul_choose_succ`, `sum_G_le_exact_plus_overfull`, `good_windows_lower_bound`, `card_le_mul_of_fiber_le`, +1 more |
| [`Solution.lean`](TwinPrimes/ShortGaps/Solution.lean) | 31 | 0 | 0 | 21 | 0 | `baseList`, `base`, `Admissible`, `patterns`, +23 more |
| [`Upper.lean`](TwinPrimes/ShortGaps/Upper.lean) | 2 | 0 | 0 | 0 | 0 | `upper_sieve`, `frequency_of_weights` |
| [`WHCert48Bridge.lean`](TwinPrimes/ShortGaps/WHCert48Bridge.lean) | 13 | 0 | 1 | 1 | 13 | `wh_tail_sum_le_half_eps`, `cert48_ratio_gt`, `cert48_margin_preserved_of_wh_budget`, `cert48_margin_preserved_of_half_eps`, +11 more |
| [`WindowIncidence.lean`](TwinPrimes/ShortGaps/WindowIncidence.lean) | 2 | 0 | 0 | 0 | 0 | `sum_good_le_tail_add_windows`, `sub_le_windows` |

## Sieve

Folder: [`TwinPrimes/Sieve/`](TwinPrimes/Sieve/) · 15 modules · 83 theorems · 74 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Admissible94.lean`](TwinPrimes/Sieve/Admissible94.lean) | 10 | 0 | 0 | 2 | 0 | `h23List`, `h23Set`, `h23List_length`, `h23List_nodup`, +6 more |
| [`AngularInverse.lean`](TwinPrimes/Sieve/AngularInverse.lean) | 6 | 0 | 0 | 7 | 6 | `sumThree`, `total3`, `merged`, `oneBlock`, +9 more |
| [`ConeSubdivision.lean`](TwinPrimes/Sieve/ConeSubdivision.lean) | 6 | 0 | 0 | 4 | 6 | `swap`, `positive`, `Valid`, `positiveForm`, +6 more |
| [`DenominatorRemoval.lean`](TwinPrimes/Sieve/DenominatorRemoval.lean) | 1 | 0 | 0 | 0 | 1 | `remove_weight` |
| [`DualGate.lean`](TwinPrimes/Sieve/DualGate.lean) | 2 | 0 | 0 | 2 | 2 | `Upper`, `Match`, `dualUpper`, `dualWitness` |
| [`ExponentGate.lean`](TwinPrimes/Sieve/ExponentGate.lean) | 8 | 0 | 0 | 5 | 8 | `I`, `J`, `K`, `Lower`, +9 more |
| [`FiveSteps.lean`](TwinPrimes/Sieve/FiveSteps.lean) | 5 | 0 | 0 | 2 | 5 | `upperMatrix`, `obstruction`, `PositivePart`, `Budget`, +3 more |
| [`G94ClippingMargin.lean`](TwinPrimes/Sieve/G94ClippingMargin.lean) | 13 | 1 | 0 | 6 | 14 | `Lc`, `Lc_le_sq`, `clipping_scalar_le`, `Lc_nonneg`, +16 more |
| [`G94DoubleInversion.lean`](TwinPrimes/Sieve/G94DoubleInversion.lean) | 6 | 13 | 0 | 8 | 6 | `P₀`, `gIdx`, `g`, `GIdx`, +13 more |
| [`G94MobiusVanishing.lean`](TwinPrimes/Sieve/G94MobiusVanishing.lean) | 5 | 11 | 0 | 5 | 5 | `omega`, `R`, `pairCount`, `C`, +17 more |
| [`G94ProjectionCauchy.lean`](TwinPrimes/Sieve/G94ProjectionCauchy.lean) | 8 | 5 | 0 | 8 | 8 | `proj_cauchy_lower`, `zero_proj_cauchy_lower`, `weightedInner`, `weightedNormSq`, +14 more |
| [`OverlapPrice.lean`](TwinPrimes/Sieve/OverlapPrice.lean) | 6 | 0 | 0 | 3 | 6 | `Bound`, `ceiling`, `peak`, `Fits`, +5 more |
| [`PrefixWidth.lean`](TwinPrimes/Sieve/PrefixWidth.lean) | 4 | 0 | 0 | 7 | 4 | `mass`, `Good`, `Fits`, `capacity`, +7 more |
| [`ScorePerturbation.lean`](TwinPrimes/Sieve/ScorePerturbation.lean) | 1 | 0 | 0 | 0 | 1 | `score_change` |
| [`SignedEnergyCauchy.lean`](TwinPrimes/Sieve/SignedEnergyCauchy.lean) | 2 | 0 | 0 | 0 | 2 | `weighted_abs_sum_sq_le`, `normalized_abs_sum_tendsto_zero` |

## Targets

Folder: [`TwinPrimes/Targets/`](TwinPrimes/Targets/) · 4 modules · 15 theorems · 15 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`BoundedGapTarget.lean`](TwinPrimes/Targets/BoundedGapTarget.lean) | 4 | 0 | 0 | 0 | 4 | `bounded_gap_positivity`, `bounded_gap_positivity_of_449_margin`, `clipping_margin_beats_baseline`, `k11_explicit_margin_ratio` |
| [`ParityChenTarget.lean`](TwinPrimes/Targets/ParityChenTarget.lean) | 3 | 0 | 0 | 0 | 3 | `twin_lower_of_parity_and_chen`, `parity_energy_dominates_twin_loss`, `chen_and_three_family_compatible` |
| [`ShortGapTarget.lean`](TwinPrimes/Targets/ShortGapTarget.lean) | 5 | 0 | 0 | 0 | 5 | `uniform_frequency_reduction`, `combined_short_gap_frequency`, `explicit_exponent_monotonicity`, `exponent_hierarchy_from_contracts`, +1 more |
| [`UpperTarget.lean`](TwinPrimes/Targets/UpperTarget.lean) | 3 | 0 | 0 | 0 | 3 | `upper_below_315`, `upper_below_315_of_two_band`, `upper_below_315_threshold` |

## Upper

Folder: [`TwinPrimes/Upper/`](TwinPrimes/Upper/) · 34 modules · 372 theorems · 245 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`AstraBounds.lean`](TwinPrimes/Upper/AstraBounds.lean) | 9 | 0 | 0 | 4 | 9 | `signed_majorant`, `omitted_group`, `old_ceiling`, `new_level`, +9 more |
| [`AstraPlacement.lean`](TwinPrimes/Upper/AstraPlacement.lean) | 9 | 0 | 0 | 4 | 9 | `Room`, `any_split`, `Good`, `selected`, +9 more |
| [`AstraSign.lean`](TwinPrimes/Upper/AstraSign.lean) | 7 | 0 | 0 | 0 | 7 | `after_five`, `after_four`, `small_lower`, `combine`, +3 more |
| [`Cell.lean`](TwinPrimes/Upper/Cell.lean) | 19 | 0 | 2 | 14 | 10 | `hi`, `lo`, `upper`, `lower`, +31 more |
| [`Corners.lean`](TwinPrimes/Upper/Corners.lean) | 13 | 0 | 0 | 7 | 12 | `P`, `Z`, `clip`, `affine_chord`, +15 more |
| [`Credit.lean`](TwinPrimes/Upper/Credit.lean) | 26 | 0 | 0 | 11 | 18 | `base`, `exceptional`, `rhs`, `primeWeight`, +33 more |
| [`Cutoff.lean`](TwinPrimes/Upper/Cutoff.lean) | 7 | 0 | 0 | 5 | 4 | `term`, `logFloorSum`, `log_floor_sum`, `ceil_bound`, +5 more |
| [`Edges.lean`](TwinPrimes/Upper/Edges.lean) | 3 | 0 | 0 | 2 | 3 | `fifth`, `edges`, `fifth_bound`, `edges_bound`, +1 more |
| [`Endpoints.lean`](TwinPrimes/Upper/Endpoints.lean) | 16 | 0 | 0 | 8 | 12 | `oddPrimes`, `factor`, `twinConstant`, `two`, +20 more |
| [`Enhanced.lean`](TwinPrimes/Upper/Enhanced.lean) | 28 | 0 | 2 | 15 | 15 | `D`, `referencePrice`, `Inputs`, `price`, +41 more |
| [`FinalBound.lean`](TwinPrimes/Upper/FinalBound.lean) | 9 | 0 | 0 | 3 | 9 | `dense`, `lastChoice`, `dense_bound`, `final_bound`, +8 more |
| [`Fixed.lean`](TwinPrimes/Upper/Fixed.lean) | 5 | 0 | 1 | 7 | 5 | `Choice`, `extended`, `fine`, `u`, +9 more |
| [`Insert.lean`](TwinPrimes/Upper/Insert.lean) | 14 | 0 | 0 | 9 | 8 | `mass`, `lead`, `Early`, `Cut`, +19 more |
| [`Master.lean`](TwinPrimes/Upper/Master.lean) | 9 | 0 | 2 | 5 | 4 | `T`, `Terms`, `ordinary`, `coefficient`, +12 more |
| [`Ratio.lean`](TwinPrimes/Upper/Ratio.lean) | 9 | 0 | 0 | 2 | 9 | `ratio`, `insert_eq`, `insert_bound`, `Legal`, +7 more |
| [`Recovered.lean`](TwinPrimes/Upper/Recovered.lean) | 8 | 0 | 0 | 4 | 8 | `revised`, `routed`, `recovered`, `revised_lt`, +8 more |
| [`Shift.lean`](TwinPrimes/Upper/Shift.lean) | 26 | 0 | 0 | 13 | 26 | `hi`, `lo`, `level`, `hi_spec`, +35 more |
| [`Slope.lean`](TwinPrimes/Upper/Slope.lean) | 17 | 0 | 0 | 6 | 15 | `gridSlope`, `normed`, `single`, `chain`, +19 more |
| [`Squares.lean`](TwinPrimes/Upper/Squares.lean) | 9 | 0 | 0 | 4 | 6 | `fiber`, `allPairs`, `pairs`, `exceptional`, +9 more |
| [`Stones.lean`](TwinPrimes/Upper/Stones.lean) | 11 | 0 | 1 | 5 | 11 | `invMean`, `denom`, `weight`, `line`, +13 more |
| [`StonesA.lean`](TwinPrimes/Upper/StonesA.lean) | 2 | 0 | 0 | 1 | 0 | `coord`, `clipped_chord`, `mean_gain` |
| [`StonesB.lean`](TwinPrimes/Upper/StonesB.lean) | 8 | 0 | 1 | 10 | 0 | `Box`, `Valid`, `bound`, `pair_bound`, +15 more |
| [`StonesC.lean`](TwinPrimes/Upper/StonesC.lean) | 7 | 0 | 0 | 1 | 0 | `idx`, `ceil_bound`, `ceil_le`, `grid`, +4 more |
| [`Sum.lean`](TwinPrimes/Upper/Sum.lean) | 9 | 0 | 0 | 6 | 1 | `twins`, `window`, `count`, `localCount`, +11 more |
| [`SumA.lean`](TwinPrimes/Upper/SumA.lean) | 15 | 0 | 0 | 5 | 0 | `R`, `idx`, `delay`, `upper`, +16 more |
| [`SumB.lean`](TwinPrimes/Upper/SumB.lean) | 12 | 0 | 1 | 11 | 3 | `Row`, `deposit`, `scan`, `envelope`, +20 more |
| [`SumC.lean`](TwinPrimes/Upper/SumC.lean) | 2 | 0 | 0 | 5 | 1 | `idx`, `term`, `q`, `grid`, +3 more |
| [`SumD.lean`](TwinPrimes/Upper/SumD.lean) | 7 | 0 | 0 | 3 | 2 | `Rough`, `sift`, `slice`, `mem_sift`, +6 more |
| [`Support.lean`](TwinPrimes/Upper/Support.lean) | 2 | 0 | 0 | 1 | 2 | `Allowed`, `insert_small`, `length_range` |
| [`ThirdCell.lean`](TwinPrimes/Upper/ThirdCell.lean) | 3 | 0 | 0 | 0 | 3 | `movement`, `density_tangent`, `affine_lower` |
| [`TwoBandCore.lean`](TwinPrimes/Upper/TwoBandCore.lean) | 4 | 0 | 0 | 4 | 4 | `primeIndicator`, `R`, `marks`, `weight`, +4 more |
| [`TwoBandExtended.lean`](TwinPrimes/Upper/TwoBandExtended.lean) | 8 | 0 | 0 | 0 | 8 | `direction`, `correction`, `discard`, `recover`, +4 more |
| [`Volume.lean`](TwinPrimes/Upper/Volume.lean) | 14 | 0 | 0 | 4 | 4 | `F`, `cube`, `fraction`, `cast_fraction`, +2 more |
| [`Window.lean`](TwinPrimes/Upper/Window.lean) | 25 | 0 | 2 | 16 | 17 | `base`, `mem_base`, `window_eq_image`, `primeInd`, +35 more |

## WFlat

Folder: [`TwinPrimes/WFlat/`](TwinPrimes/WFlat/) · 5 modules · 56 theorems · 46 axiom checks

| Module | Theorems | Lemmas | Structs | Defs | `#print axioms` | Main declarations |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| [`Definition.lean`](TwinPrimes/WFlat/Definition.lean) | 5 | 14 | 0 | 3 | 5 | `Wflat`, `SWflat`, `HSWflat`, `Wflat_prime`, +4 more |
| [`ExtensionU4U5.lean`](TwinPrimes/WFlat/ExtensionU4U5.lean) | 21 | 18 | 0 | 15 | 20 | `Lbound4`, `Lbound4_eq_simplified`, `Lbound4_eq_Lbound_at_four`, `HPasc4`, +37 more |
| [`FunctionalRigidity.lean`](TwinPrimes/WFlat/FunctionalRigidity.lean) | 12 | 2 | 0 | 8 | 12 | `Wflat2_functional_rigidity_c0_g1`, `Wflat2_functional_rigidity_g2_ge_one_sixth`, `Wflat2_phase_transition_at_six`, `IsEisensteinCubicVal`, +16 more |
| [`Rigidity.lean`](TwinPrimes/WFlat/Rigidity.lean) | 12 | 0 | 0 | 2 | 5 | `Wa`, `Wa_eq_linear_Wflat`, `Wa_half_eq_Wflat`, `Wa_prime`, +10 more |
| [`SiegelCharacters.lean`](TwinPrimes/WFlat/SiegelCharacters.lean) | 6 | 0 | 0 | 4 | 4 | `SchiWflat`, `SchiErr`, `SWflat_eq_SchiWflat_add_SchiErr`, `HSchiWflat`, +6 more |

## Verification

Run `python scripts/build_atlas.py --check` to verify index determinism and static hygiene, or `lake build <Target>` (see `lakefile.toml` for per-domain targets such as `TwinPrimesUpper` or `TwinPrimesSieve`). See [CONTRIBUTING.md](CONTRIBUTING.md#reproduce-the-build) for full Lean build instructions.
