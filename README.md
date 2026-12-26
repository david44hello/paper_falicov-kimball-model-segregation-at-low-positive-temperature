<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The 17 mapped results use no custom axioms. Lemmas 2.1, 2.2, 3.1 and 5.1, equation (3.4) and Proposition 7.1 need no external inputs. Lemma 2.3 and Propositions 3.2, 4.1, 4.2 and 6.1 assume `MatrixEntropyInput d`. Lemma 3.3 assumes `ConvexAnalysisInput` and `InfiniteSystemInput`. Theorem 1.1, Corollary 1.2, Theorem 1.3(a)–(b) and Equation (1.3) use all three structures. The infinite-volume input includes six assumptions from this paper. These concern torus restriction, subsequential convergence of the specified observables with a free-energy-density bound, two-part ergodic decomposition, and the canonical limit, convexity and duality. See the [Lean README](lean/README.md) for the hypotheses and the seven compared declarations.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the seven compared theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_falicov-kimball-model-segregation-at-low-positive-temperature/
<!-- LIVE-LINKS-END -->

# Strong Repulsion Separates Heavy and Light Particles in the Falicov–Kimball Model at Low Positive Temperature

What is in this repository:

- `lean/` — Lean 4 formalization of the main theorems and supporting lemmas of the paper, with `RegistryChallenge.lean`, `RegistrySolution.lean`, and `comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
