# Strong Repulsion Separates Heavy and Light Particles in the Falicov–Kimball Model at Low Positive Temperature

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JFQRT.MKDPW  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25644291  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25604179

## Abstract

In the Falicov–Kimball model light electrons hop on the lattice Z^d and are repelled by heavy particles that do not move. For a large repulsion and zero temperature Freericks, Lieb and Ueltschi proved in 2002 that the two kinds of particles segregate: the heavy particles gather in one region and leave the rest of the lattice to the electrons. Here we prove that this phase separation persists at positive temperature in all dimensions d ≥ 2. For a large repulsion and at low temperature the density of the heavy particles, as a function of their chemical potential, jumps from nearly zero to nearly one. So the model has a phase transition of first order. If the densities ρ_e, ρ_h > 0 of the two kinds of particles are given, with ρ_e + ρ_h < 1, then for a large repulsion and at low temperature every equilibrium state with these densities that is invariant under translations is a mixture of two equilibrium states, one with a density of the heavy particles close to one and nearly no electrons, and one with nearly no heavy particles. We also prove a statement that Freericks, Lieb and Ueltschi expected: at a fixed density of the heavy particles two sites at any distance are, with a probability close to one, both occupied by heavy particles or both empty. A gas of free electrons with such a density has no gap, and our proof uses no cluster expansion. We use the variational principle, two restricted free energies, and the inequality of Shearer for the entropy of the heavy particles. We also give a short proof of the lower bound for the energy of the electrons in a domain, with a term proportional to the boundary.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_falicov-kimball-model-segregation-at-low-positive-temperature/tree/main/lean (7 headline statements checked with lake comparator and nanoda 0.4.32: 1 unconditional, 1 given a cited matrix-entropy hypothesis, and 5 given cited theorem inputs and three short own infinite-volume bridge steps passed as structure parameters; no custom axioms). Theorem numbers follow version 1 (unchanged in version 2). Across the 17 mapped declarations in CLAIM_MAP.tsv (no custom axioms, no native_decide, no sorry outside RegistryChallenge.lean): 6 declarations (lemma_2_1, lemma_2_2, eq. (3.4) apriori_freeEnergy_lower, lemma_3_1, lemma_5_1, proposition_7_1) are proved unconditionally without external hypothesis structures (including Shearer's entropy inequality and discrete relative cube isoperimetry for d ≥ 2 from Mathlib), and 11 declarations are proved from named structure hypotheses passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): 5 (lemma_2_3, proposition_4_1, proposition_4_2, proposition_6_1, proposition_3_2) from MatrixEntropyInput d (Hansen–Pedersen 2003, Corollary 2.3 and trace Jensen inequality); 1 (lemma_3_3) from ConvexAnalysisInput (Rockafellar 1970, Theorem 25.6) and InfiniteSystemInput; and 5 (theorem_1_1, corollary_1_2, theorem_1_3_a, theorem_1_3_b, equation_1_3) from MatrixEntropyInput d, ConvexAnalysisInput, and InfiniteSystemInput (citing Araki–Moriya 2003, Israel 1979, Bratteli–Robinson 1987 §4.3, and Ruelle 1969 Ch. 3, assumed for every repulsion U ≤ ∞ and temperature T > 0 before U₀ and T₀ are chosen so formally U₀ and T₀ may depend on sys, and bundling three short standard infinite-volume bridge steps of this paper's own proof: torus restriction restrict_freeEnergy_le [Section 7.1, Step 2], weak* limit extraction extract_limit [Section 3.2], and two-part ergodic decomposition ergodic_decomp [Section 7.1, Step 5 and Section 1.2]). The 7 compared statements in RegistryChallenge.lean and comparator.json are FalicovKimball.lemma_2_1 (unconditional), FalicovKimball.proposition_3_2 (assuming MatrixEntropyInput d), and FalicovKimball.theorem_1_1, FalicovKimball.corollary_1_2, FalicovKimball.theorem_1_3_a, FalicovKimball.theorem_1_3_b, and FalicovKimball.equation_1_3 (assuming all three input structures). Not formalized: that every invariant equilibrium state with densities in D is a mixture of two (Lean proves the mixture for μ ∈ K at μ_h^*), existence of such a state at prescribed densities in D, boxes with free boundary conditions, particle–hole symmetry reduction for ρ_e + ρ_h > 1, Fock-space construction of fermionLogZ (defined via its one-particle spectral formula), construction of an instance of InfiniteSystemInput, and the unformalized cited and infinite-volume bridge inputs listed above.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_falicov-kimball-model-segregation-at-low-positive-temperature/

## Contents

- `paper/falicov_kimball_segregation_low_positive_temperature_v2.pdf`: the paper (v2, 18 pages).
- `paper/falicov_kimball_segregation_low_positive_temperature_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_falicov-kimball-model-segregation-at-low-positive-temperature/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_falicov-kimball-model-segregation-at-low-positive-temperature/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 15:05:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_falicov-kimball-model-segregation-at-low-positive-temperature/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_falicov-kimball-model-segregation-at-low-positive-temperature/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:35:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
