# Contribute one check

[Copy a guided prompt](PROMPTS.md) or work independently.

A counterexample, a corrected citation or a failed reproduction can settle a question. You can start without installing Lean.

| Task | Submit |
| --- | --- |
| [T1 · Read a paper](research/twins.md#audit-the-triprime-estimate) | A comparison of definitions with page references |
| [G1 · Test repeated shifts](research/gaps.md#repeated-shifts) | A small example and a corollary for distinct shifts |
| [G2 · Bound the distance](research/gaps.md#from-176-to-174) | A geometry lemma and its finite application |
| R1 · Reproduce the build | Commit, toolchain, exit status and first discrepancy |

### Share your result

1. [Search existing issues](https://github.com/antoine-olivier/twin-primes/issues). Add evidence to a matching thread or [open a research note](https://github.com/antoine-olivier/twin-primes/issues/new?template=research.md). Include the task ID.

2. Quote the exact claim and the smallest step you checked. Distinguish an example, a conditional theorem and an asymptotic conclusion.

3. For code, open a pull request linked to the issue. Include the command and output after removing local paths and private data. Only submit material you have the right to share.

### Reproduce the build

With Git and the Lean toolchain manager elan installed, run from a fresh checkout.

```sh
git clone https://github.com/antoine-olivier/twin-primes.git
cd twin-primes
git rev-parse HEAD
lake env lean --version
lake exe cache get
lake build
```

Record the exit status immediately. Compare the version with [lean-toolchain](lean-toolchain).

For a specific module, run `lake env lean TwinPrimes/SignedSumReduction/SignedSum.lean` and inspect the printed axioms. The [build report](MODULES.md#verification) describes an earlier commit.

### Review and credit

A second reader should replay the check at the submitted commit before calling it independently reproduced. Record the outcome and any remaining assumptions on the issue.

Credit the author and reviewer separately using their preferred public names or handles. Link the merged change or the reason a route failed.

### Maintain the prompts

Review the [starter](README.md) and [specialist prompts](PROMPTS.md) whenever the repository changes and at least every seven days. The daily workflow reports overdue reviews through a failed check. It never publishes an edit.

1. Check recent issues and merged changes. Replace finished tasks with a useful next check. Verify the cited declarations, assumptions and expected evidence.
2. Update the guide and [prompt source](scripts/prompts.py). Stage any new source files so Git includes them in the inventory.
3. After reviewing, run `python3 scripts/prompts.py --reviewed` with Python 3.10 or later. Inspect the generated changes in README.md, PROMPTS.md and .github/prompt-review.
4. Run `python3 scripts/prompts.py` and include the reviewed files in the same pull request.

The review record covers tracked content except the generated prompt page and the record itself. The check compares both rendered pages with their source. It cannot assess the mathematics or detect changes to issue status by itself.
