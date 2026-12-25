# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `FalicovKimball.apriori_freeEnergy_lower` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.corollary_1_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.equation_1_3` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.lemma_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.lemma_2_2` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.lemma_2_3` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.lemma_3_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.lemma_3_3` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.lemma_5_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.proposition_3_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.proposition_4_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.proposition_4_2` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.proposition_6_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.proposition_7_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.theorem_1_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.theorem_1_3_a` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `FalicovKimball.theorem_1_3_b` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
