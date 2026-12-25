# Research library

[Home](../README.md) · [Twin primes](twins.md) · [Bounded gaps](gaps.md)

### Papers and computations

| Resource | What to inspect |
| --- | --- |
| [182 reduction, version 1.0.1](https://doi.org/10.5281/zenodo.24919097) | Preprint. Compare its assumptions with the target bound. |
| [Song–Yue 176 audit](https://github.com/discoveria-ai/song-yue-176-audit) | Independent checks of calculations. Cite the audit separately from the original argument. |
| [Lean catalogue](../MODULES.md) | Theorem statements, hypotheses and build history. |

### Limits

- [Rigidity of a weight](../TwinPrimes/WFlatWeights/FunctionalRigidity.lean#L61-L67). Under the stated four-variable inequality and for 4 < u < 6, the function is at least 1/6 on [2/u, 1/2]. To propose a smaller value, specify which constraint changes.
- [Common rescaling](../TwinPrimes/BilinearCauchy/ParityExclusion.lean#L95-L100). Dividing a signal and its error by the same nonzero quantity leaves their ratio unchanged. A useful improvement must affect them differently.
- [Repeated shifts](gaps.md#repeated-shifts). Two indices can describe a single prime.

### Extend the library

For each new result, record the exact statement, assumptions, source version, evidence and first unresolved step. Link a failed route to the specific obstruction and describe what would reopen it. Keep superseded results linked to their corrections.
