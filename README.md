<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lemma 2.1, Proposition 3.2, Theorem 1.1, Corollary 1.2, Theorem 1.3(a)–(b), and Equation (1.3) (plus 10 supporting results in `lean/FalicovKimball/`) are proved in Lean with zero custom `axiom` declarations: Lemma 2.1, Lemma 2.2, eq. (3.4), Lemma 3.1, Lemma 5.1, and Proposition 7.1 use no assumed inputs; Lemma 2.3, Propositions 4.1–4.2, Proposition 6.1, and Proposition 3.2 assume `MatrixEntropyInput d` (Hansen–Pedersen 2003); and Lemma 3.3, Theorem 1.1, Corollary 1.2, Theorem 1.3(a)–(b), and Equation (1.3) assume `MatrixEntropyInput d`, `ConvexAnalysisInput` (Rockafellar 1970), and `InfiniteSystemInput` (citing Araki–Moriya 2003, Israel 1979, Bratteli–Robinson 1987, Ruelle 1969, and three short standard steps of this paper's own proof to the infinite system are assumed; all listed in `lean/README.md`, passed as theorem inputs, not formalized in Lean, and not custom Lean axioms).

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
