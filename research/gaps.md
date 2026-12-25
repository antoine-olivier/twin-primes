# Bounded gaps between primes

[Home](../README.md) · [Research library](README.md)

One close pair is a finite observation. A recurring bound needs pairs beyond every threshold.

### Repeated shifts

**G1 · First Lean task.** Read [the cubic weight theorem](../TwinPrimes/FlipperWeights/CubicK23.lean#L124-L134).

Set k = 2, both shifts to zero, I = {2}, W = 1, S = 0 and r = 1.

The sum is $1 \cdot 2 \cdot 1 \cdot 1=2$.

The conclusion gives two indices. Both name the prime 2. This example refutes a stronger reading of the conclusion.

Formalize this example and prove a corollary with `Function.Injective H`. Show the two prime values differ. Preserve the original theorem and include the axiom output.

### From 176 to 174

**G2 · Geometry lemma.** [The 38-shift theorem](../TwinPrimes/FlipperWeights/AntiPairK38.lean#L131-L140) assumes a positive weighted sum on a finite set. It gives distinct indices other than the two endpoints taken together.

Assume strictly increasing natural shifts with span 176. Require both outer steps to be at least 2.

Order the selected indices. Either the lower index is at least 1 or the upper index is at most 36. In either case the distance lies between 1 and 174.

Prove this inequality in Lean and apply it to `exists_two_primes_excluding_extremes_38`.

Test why an outer step of 1 can leave distance 175.

Keep positivity explicit. To infer a recurring gap bound, one still needs positivity on sets lying arbitrarily far out.

### What does 94 mean?

The [quartic](../TwinPrimes/FlipperWeights/QuarticK23.lean) and [cubic](../TwinPrimes/FlipperWeights/CubicK23.lean) calculations target 23 shifts of diameter 94. Turning these weight comparisons into recurring gaps would require additional analytic estimates, including control of correlations of signs.

[Submit a lemma](../CONTRIBUTING.md) · [Related computations](README.md)
