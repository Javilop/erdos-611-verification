# Erdős 611 · Clique transversals and varying thresholds

The answer to the first question is **no**. The second threshold has order **n** for each fixed c strictly between 0 and 1. This repository reproduces both parts and gives a corollary for a sequence of parameters c(n).

## Source and attribution

- Cinna Davis, with OpenAI Codex, gave the [mathematical arguments](https://github.com/1337isnot1337/solved-conjectures/tree/dadaaae8c4a91f953740c790566281c5850c27d4/results/erdos-611-clique-transversals) building on work including 21ybv and Fischer et al.
- Hong Haomiao (dumbjack) supplied the [Lean formalization](https://github.com/dumbjack/erdos-611-lean/tree/563c80cd4ec330899ac49ba37cbb9074377b61e9) including three library files from OpenAI's math project. See the [source manifest](https://github.com/dumbjack/erdos-611-lean/blob/563c80cd4ec330899ac49ba37cbb9074377b61e9/formalization.yaml) and [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000234&version=1).
- The comparison uses [Formal Conjectures 611](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/611.lean) and [the exact same clique definitions](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean).

A transversal meets every maximal clique of size at least two. The lower bound on maximal clique size itself does include singletons. Part (i) is negated as a whole. Part (ii) fills the function in the question with `fun _ n => (n : ℝ)` and retains both comparisons in Θ. The statement of the threshold uses a strict upper bound on the transversal number.

## A varying parameter

[Review611.lean](Review611.lean) proves in `sublinear` that for any sequence 0 < c(n) < 1,

  k_{c(n)}(n) / n → 0 if and only if c(n) → 0.

For the forward implication, the fixed-parameter lower bound at any a > 0 below 1 holds uniformly for all c ≥ a by monotonicity. For the reverse implication the elementary bound k_c(n) ≤ floor(cn) + 2 suffices. If every maximal clique has at least that many vertices, the complement of any set of size floor(cn) + 1 meets every such clique and contains fewer than (1−c)n vertices. Cases in which the clique-size hypothesis is impossible are included. No assertion of priority is made for this corollary.

## Run the review

Use a fresh checkout, Git, Python 3.11 or later and the exact Lean 4.36.0 release. The [GitHub workflow](.github/workflows/verify.yml) includes the Linux checksum. Run

```sh
python3 -B -u verify.py
```

With `--sources-only`, the script stops before building Lean files. Each run creates a new `.work` directory. The script checks the hashes of 38 files, verifies the dependency graph and compares the two answers to Formal Conjectures. The auxiliary clique file is compared byte for byte. The catalogue itself and the statement-only Challenge are never imported.

The build compiles the 35 source modules of the proof and the review against the pinned Mathlib revision. It requests 18 axiom reports, allowing only propext, Classical.choice and Quot.sound, and runs `leanchecker --fresh -v Review611`. Negative tests cover seven changes to the texts, 14 changes to Lean types and two missing or altered axiom reports. A type test checks that a particular proof does not silently supply a different statement. It gives no verdict on the truth of that other statement.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
