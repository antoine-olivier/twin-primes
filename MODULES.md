# Lean theorem index

[Home](README.md) · [Contribute](CONTRIBUTING.md) · [Name aliases](ALIASES.md)

Each row gives a starting point in the source. Search for the listed declaration or prefix. The source gives the precise assumptions.

For the 38 shifts, read the [geometry requirements](research/gaps.md#from-176-to-174) before interpreting the earlier catalogue.

| Module | Topic | Search key | Proposed name |
| --- | --- | --- | --- |
| [`TwinPrimesSp.lean`](TwinPrimesSp.lean) | Signed sum and Buchstab split | `step1` | `reduction-signed-sum` |
| [`TwinPrimesSpInstances.lean`](TwinPrimesSpInstances.lean) | Wu and Lichtman parameters | `twin_primes_of_Wu_Sp_bound` | `reduction-published-instances` |
| [`TwinPrimesLambda2.lean`](TwinPrimesLambda2.lean) | Second sign reduction | `twin_primes_of_Lambda2_hypotheses` | `reduction-lambda2` |
| [`TwinPrimesW19.lean`](TwinPrimesW19.lean) | Weights on products of primes | `Wflat_prime` | `wflat-definition` |
| [`TwinPrimesW20.lean`](TwinPrimesW20.lean) | Hypersurface bounds | `hypersurface_family_exponent_le_five_sixths` | `geometry-hypersurface-ceiling` |
| [`TwinPrimesW21.lean`](TwinPrimesW21.lean) | Exceptional characters | `siegel_Wflat_prime_le_zero` | `wflat-siegel-characters` |
| [`TwinPrimesW23.lean`](TwinPrimesW23.lean) | Rigidity of character weights | `Scrit_strict_lt_half` | `wflat-rigidity` |
| [`TwinPrimesW24.lean`](TwinPrimesW24.lean) | Quadrics and hyperelliptic families | `all_quadric_ci_exponent_le_five_sixths` | `geometry-quadric-intersections` |
| [`TwinPrimesW25.lean`](TwinPrimesW25.lean) | Twisted weights | `Ftwist_semiprime` | `ftwist-quadratic` |
| [`TwinPrimesW26.lean`](TwinPrimesW26.lean) | Counting with twisted weights | `Npos_le_SFtwist_add_bad_add_three_Tw` | `ftwist-implies-twin-primes` |
| [`TwinPrimesW27.lean`](TwinPrimesW27.lean) | Geometric rank constraints | `benoist_r2_rho1_nat` | `geometry-benoist-hilbert-codim2` |
| [`TwinPrimesW29.lean`](TwinPrimesW29.lean) | Fourth order twists | `Ftwist4_prime` | `ftwist-quartic-gaussian` |
| [`TwinPrimesW31.lean`](TwinPrimesW31.lean) | Boundary at u = 4 | `Lbound4_eq_Lbound_at_four` | `wflat2-extension-u4-5` |
| [`TwinPrimesW32.lean`](TwinPrimesW32.lean) | Functional rigidity | `Wflat2_functional_rigidity_c0_g1` | `wflat2-functional-rigidity` |
| [`TwinPrimesW33.lean`](TwinPrimesW33.lean) | Sextic twists | `Ftwist6Sextic_` | `ftwist-sextic-eisenstein` |
| [`TwinPrimesW34.lean`](TwinPrimesW34.lean) | Quartic weight for 23 shifts | `quarticFlipperBoost_le_opt` | `flipper-quartic-k23` |
| [`TwinPrimesW35.lean`](TwinPrimesW35.lean) | Cubic weight for 23 shifts | `cubicFlipperBoost_23_7halves_eq` | `flipper-cubic-k23` |
| [`TwinPrimesW35k37.lean`](TwinPrimesW35k37.lean) | Weights for 37 shifts | `quadFlipperBoost_37_5_7_eq` | `flipper-quadratic-k37` |
| [`TwinPrimesW35k37Siegel.lean`](TwinPrimesW35k37Siegel.lean) | Exceptional characters for 37 shifts | `linear_flipper_37_beats_SongYue` | `flipper-linear-k37-siegel` |
| [`TwinPrimesW35k38Anti.lean`](TwinPrimesW35k38Anti.lean) | Excluding the endpoint pair under positivity | `anti_pair_weight_nonneg` | `flipper-anti-pair-k38` |
| [`TwinPrimesW40.lean`](TwinPrimesW40.lean) | Bilinear and octic reductions | `twin_primes_of_partial_bilinear_Wflat2_u450` | `bilinear-octic-cauchy` |
| [`TwinPrimesW41.lean`](TwinPrimesW41.lean) | Cauchy identities and conditional reductions | `twin_primes_of_partial_bilinear_Wflat2_u450_uncond_core` | `bilinear-cauchy-hard-core` |
| [`TwinPrimesW42.lean`](TwinPrimesW42.lean) | Parity and common rescaling | `global_parity_excess_le_two_mul_err` | `bilinear-parity-exclusion` |

## Verification

The [archived catalogue](https://github.com/antoine-olivier/twin-primes/blob/663dbcab5220134e6dfa7bdfbfe212ddacc6182f/README.md) reports a successful build of `bb2abf2` on 11 December 2026. It covers 23 modules and 8,848 jobs. The report lists zero errors, warnings or uses of `sorryAx`.

The 201 axiom checks reported only subsets of `propext`, `Classical.choice` and `Quot.sound`. The original log was not attached. [Repeat the build](CONTRIBUTING.md#reproduce-the-build) for the revision you use.

### Known errors in the archived catalogue

Use the index above for theorem names. The archived page keeps four inaccurate descriptions.

- `TwinPrimesW29`. The zero is proved state by state, when at least two of three factors take the value i. An average with no first-order term also needs a joint assumption on the exceptions.
- `TwinPrimesW34` and `TwinPrimesW35`. No statement of Chowla's conjecture is formalized. The theorems are finite and assume a positive weighted sum.
- `TwinPrimesW35k37Siegel`. The names `linFlipperBoost_37_eq` and `quad3FlipperBoost_37_eq` do not exist. Search for `linear_flipper_37_beats_OpenAI` and `subset3_quad_boost_37_eq`.
- `TwinPrimesW35k37Siegel`. The three-pair weight is not minimal. A weight on one pair gives the same average of 39/37.
