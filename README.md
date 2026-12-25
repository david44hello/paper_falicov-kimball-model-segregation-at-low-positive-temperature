<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature and the infinite-volume bridge interface `InfiniteSystemInput` (which packages published thermodynamic-limit results together with short infinite-volume bridge steps argued in the paper; all listed in `lean/README.md`, zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_falicov-kimball-model-segregation-at-low-positive-temperature/
<!-- LIVE-LINKS-END -->

# Strong Repulsion Separates Heavy and Light Particles in the Falicov–Kimball Model at Low Positive Temperature

What is in this repository:

- `lean/` — Lean 4 formalization of the main theorems and supporting lemmas of the paper, with `RegistryChallenge.lean`, `RegistrySolution.lean`, and `comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
