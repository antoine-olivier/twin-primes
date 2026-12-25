# Twin primes

[Home](../README.md) · [Research library](README.md)

Can we find a prime p above every threshold such that p + 2 is prime too?

### What Lean checks

[The reduction](../TwinPrimes/SignedSumReduction/SignedSum.lean#L217-L265) proves this conclusion from explicit assumptions. Search for `twin_primes_of_hypotheses`. [Two instances](../TwinPrimes/SignedSumReduction/PublishedInstances.lean) specialize the parameters.

We keep primes $p \le x$ whose $p+2$ has no prime factor below $x^{1/u}$. The signed sum counts each sifted prime p with the sign of p + 2. That sign is positive for an even number of prime factors counted with multiplicity and negative for an odd number.

### What remains to check

We suppress function arguments below. See the linked definitions for the dependence on u, K and x.

- `HSp` is open here. For every positive ε and all sufficiently large x, we need $S_p\le [\delta+\varepsilon]\Pi_2$.
- `HBFI`, `HPasc` and `HC3` are inputs to this theorem. Each application needs a justification with matching weights, ranges and constants.
- The theorem also requires $K>0$, $5/2<u\le4$, nonnegative κ, $I_3\le I$ and $\delta+2\kappa I<\mathrm{Lbound}$.

### Audit the triprime estimate

**T1 · Paper audit.**

Compare `HC3` with [Lichtman, Proposition 6.3](https://arxiv.org/abs/2109.02851). Trace the shift by two, the ordering of the three factors and the factor of two in $\Pi_2=2Kx/(\log x)^2$.

Return a row for each change of variables, with a page or equation and the matching Lean definition. Mark the first unsupported step. A precise mismatch is a complete submission.

[Submit an audit](../CONTRIBUTING.md) · [See constraints on alternative weights](README.md#limits)
