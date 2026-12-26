# Strong Repulsion Separates Heavy and Light Particles in the Falicov–Kimball Model at Low Positive Temperature

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JFQRT.MKDPW  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25644291  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25604179

## Abstract

In the Falicov–Kimball model light electrons hop on the lattice Z^d and are repelled by heavy particles that do not move. For a large repulsion and zero temperature Freericks, Lieb and Ueltschi proved in 2002 that the two kinds of particles segregate: the heavy particles gather in one region and leave the rest of the lattice to the electrons. Here we prove that this phase separation persists at positive temperature in all dimensions d ≥ 2. For a large repulsion and at low temperature the density of the heavy particles, as a function of their chemical potential, jumps from nearly zero to nearly one. So the model has a phase transition of first order. If the densities ρ_e, ρ_h > 0 of the two kinds of particles are given, with ρ_e + ρ_h < 1, then for a large repulsion and at low temperature every equilibrium state with these densities that is invariant under translations is a mixture of two equilibrium states, one with a density of the heavy particles close to one and nearly no electrons, and one with nearly no heavy particles. We also prove a statement that Freericks, Lieb and Ueltschi expected: at a fixed density of the heavy particles two sites at any distance are, with a probability close to one, both occupied by heavy particles or both empty. A gas of free electrons with such a density has no gap, and our proof uses no cluster expansion. We use the variational principle, two restricted free energies, and the inequality of Shearer for the entropy of the heavy particles. We also give a short proof of the lower bound for the energy of the electrons in a domain, with a term proportional to the boundary.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_falicov-kimball-model-segregation-at-low-positive-temperature/tree/main/lean (7 headline statements checked with lake comparator and nanoda 0.4.32: 1 unconditional, 1 given a cited matrix-entropy hypothesis, and 5 given cited theorem inputs and six model-specific assumptions passed as structure fields, with no custom axioms).

The 17 mapped results use no custom axioms. Lemmas 2.1, 2.2, 3.1 and 5.1, equation (3.4) and Proposition 7.1 need no external inputs. Lemma 2.3 and Propositions 3.2, 4.1, 4.2 and 6.1 assume `MatrixEntropyInput d`. Lemma 3.3 assumes `ConvexAnalysisInput` and `InfiniteSystemInput`. Theorem 1.1, Corollary 1.2, Theorem 1.3(a)–(b) and Equation (1.3) use all three structures. The infinite-volume input includes six assumptions from this paper. These concern torus restriction, subsequential convergence of the specified observables with a free-energy-density bound, two-part ergodic decomposition, and the canonical limit, convexity and duality. `restrict_freeEnergy_le` is the torus restriction estimate of Section 7.1, Step 2. `extract_limit` gives subsequential convergence of the two densities and heavy-particle pair expectations with a free-energy-density upper bound. `ergodic_decomp` uses a cover of the ergodic equilibrium densities by two closed convex sets. Only components of positive weight must belong to the corresponding sets. The paper also applies Ruelle’s argument to this model for `canonical_tendsto`, `canonical_convex` and `canonical_duality`. The density interval is `0 < n < 1` and the supremum in duality is over that interval.

The cited inputs come from Hansen–Pedersen, Rockafellar, Araki–Moriya, Israel, Bratteli–Robinson and Ruelle. The infinite-system family is given for every repulsion and positive temperature before the repulsion threshold and any temperature threshold are chosen. The [guide](lean/WHAT_TO_READ.md) lists the cited inputs. The seven compared statements in `RegistryChallenge.lean` are Lemma 2.1, Proposition 3.2, Theorem 1.1, Corollary 1.2, Theorem 1.3(a)–(b) and Equation (1.3). The mixture conclusion applies at coexistence with the stated chemical potential restrictions. The bounds on each phase apply to components of positive weight. The remaining omissions include the general mixture and existence claims for prescribed densities in D, boxes with free boundary conditions, finite-U particle–hole symmetry reduction for ρ_e + ρ_h > 1, Fock-space construction of fermionLogZ (defined via its one-particle spectral formula), construction of an instance of InfiniteSystemInput, and the unformalized cited and infinite-volume bridge inputs listed above.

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
