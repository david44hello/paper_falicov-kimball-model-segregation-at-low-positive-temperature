<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lemma 2.1, Proposition 3.2, Theorem 1.1, Corollary 1.2, Theorem 1.3(a)–(b), and Equation (1.3) (plus 10 supporting results in `FalicovKimball`) are proved in Lean with zero custom `axiom` declarations: Lemma 2.1, Lemma 2.2, eq. (3.4), Lemma 3.1, Lemma 5.1, and Proposition 7.1 use no assumed inputs; Lemma 2.3, Propositions 4.1–4.2, Proposition 6.1, and Proposition 3.2 assume `MatrixEntropyInput d` (Hansen–Pedersen 2003); and Lemma 3.3, Theorem 1.1, Corollary 1.2, Theorem 1.3(a)–(b), and Equation (1.3) assume `MatrixEntropyInput d`, `ConvexAnalysisInput` (Rockafellar 1970, Theorem 25.6), and `InfiniteSystemInput` (citing Araki–Moriya 2003, Israel 1979, Bratteli–Robinson 1987, Ruelle 1969, and three short standard steps of this paper's own proof to the infinite system are assumed: torus restriction, limit extraction, and two-part ergodic decomposition).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the seven compared theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_falicov-kimball-model-segregation-at-low-positive-temperature/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization

Theorem numbers as in version 1 of the paper.

6 of 17 mapped statements (`lemma_2_1`, `lemma_2_2`, `apriori_freeEnergy_lower`, `lemma_3_1`, `lemma_5_1`, `proposition_7_1`) are proved without external hypothesis structures, and 11 statements are proved from assumed inputs citing Hansen–Pedersen (2003), Rockafellar (1970), Araki–Moriya (2003), Israel (1979), Bratteli–Robinson (1987), and Ruelle (1969), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): 5 (`lemma_2_3`, `proposition_4_1`, `proposition_4_2`, `proposition_6_1`, `proposition_3_2`) from `MatrixEntropyInput d`, 1 (`lemma_3_3`) from `ConvexAnalysisInput` and `InfiniteSystemInput`, and 5 (`theorem_1_1`, `corollary_1_2`, `theorem_1_3_a`, `theorem_1_3_b`, `equation_1_3`) from `MatrixEntropyInput d`, `ConvexAnalysisInput`, and `InfiniteSystemInput` (in which three short standard steps of this paper's own proof to the infinite system are assumed: `restrict_freeEnergy_le`, `extract_limit`, and `ergodic_decomp`).

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_falicov-kimball-model-segregation-at-low-positive-temperature).

The finite-torus Falicov–Kimball model on `(ℤ / L ℤ)^d` (`d ≥ 2`) is concrete, with the electron log-partition function `fermionLogZ` defined directly by its one-particle spectral formula (rather than constructing Fock space and creation/annihilation operators). The finite-volume argument (surface energy, Shearer's inequality, discrete cube isoperimetry, torus gas bounds, regional gluing, multiscale adaptive contours, Peierls leaf counting, and the diagonal coexistence pressure bound) is proved in Lean with zero `sorry` and zero custom `axiom` declarations. The infinite-volume states are represented by an abstract carrier type `InfState` inside `InfiniteSystemInput`, which is assumed for every `U` (any real number, or `∞`) and every `T > 0` before `U₀` and `T₀` are chosen (so formally `U₀` and `T₀` may depend on `sys`). Every checked declaration depends only on Lean's three standard axioms.

## Compared statements (`RegistryChallenge.lean`)

Seven headline statements are stated in [RegistryChallenge.lean](RegistryChallenge.lean) (self-contained definitions importing only Mathlib) and compared against [RegistrySolution.lean](RegistrySolution.lean) using `lake comparator` with [comparator.json](comparator.json):

| Paper result | Lean declaration | Module | Assumed inputs (hypotheses) |
|---|---|---|---|
| Lemma 2.1 (Surface energy) | `FalicovKimball.lemma_2_1` | `FalicovKimball/SurfaceEnergy.lean` | None (pure Mathlib) |
| Proposition 3.2 (Diagonal pressure lower bound) | `FalicovKimball.proposition_3_2` | `FalicovKimball/LeafAndPressure.lean` | `MatrixEntropyInput d` |
| Theorem 1.1 (First-order phase transition) | `FalicovKimball.theorem_1_1` | `FalicovKimball/Paper/Theorems.lean` | `MatrixEntropyInput d`, `ConvexAnalysisInput`, `InfiniteSystemInput` |
| Corollary 1.2 (Segregation) | `FalicovKimball.corollary_1_2` | `FalicovKimball/Paper/Theorems.lean` | `MatrixEntropyInput d`, `ConvexAnalysisInput`, `InfiniteSystemInput` |
| Theorem 1.3(a) (Invariant equilibrium states, ergodic dichotomy, mixture) | `FalicovKimball.theorem_1_3_a` | `FalicovKimball/Paper/Theorems.lean` | `MatrixEntropyInput d`, `ConvexAnalysisInput`, `InfiniteSystemInput` |
| Theorem 1.3(b) (Canonical two-site agreement) | `FalicovKimball.theorem_1_3_b` | `FalicovKimball/Paper/Theorems.lean` | `MatrixEntropyInput d`, `ConvexAnalysisInput`, `InfiniteSystemInput` |
| Equation (1.3) (Low-temperature two-site limit) | `FalicovKimball.equation_1_3` | `FalicovKimball/Paper/Theorems.lean` | `MatrixEntropyInput d`, `ConvexAnalysisInput`, `InfiniteSystemInput` |

## Additional paper results proved in the library

The following intermediate results from version 1 of the paper are also proved in `FalicovKimball/` (kept out of `RegistryChallenge.lean` to focus the registry comparison on the headline results):

- `FalicovKimball.lemma_2_2` (Lemma 2.2, local lower bound) and `FalicovKimball.apriori_freeEnergy_lower` (eq. (3.4)) in `FalicovKimball/TorusGas.lean` — no assumed inputs.
- `FalicovKimball.lemma_2_3` (Lemma 2.3, local entropy bound) in `FalicovKimball/TorusGas.lean` — uses `MatrixEntropyInput d`.
- `FalicovKimball.lemma_3_1` (Lemma 3.1, coexistence chemical potential and minimizers) in `FalicovKimball/TorusGas.lean` — no assumed inputs.
- `FalicovKimball.lemma_3_3` (Lemma 3.3, low-temperature pressure and densities) in `FalicovKimball/LeafAndPressure.lean` — uses `ConvexAnalysisInput`, `InfiniteSystemInput`.
- `FalicovKimball.proposition_4_1` and `FalicovKimball.proposition_4_2` (Section 4, regional gluing for electron-rich and heavy-rich phases) in `FalicovKimball/Gluing.lean` — use `MatrixEntropyInput d`.
- `FalicovKimball.lemma_5_1`, `FalicovKimball.leaf_termination_invariants`, and `FalicovKimball.proposition_7_1` (Sections 5 and 7, multiscale adaptive contours and Peierls leaf counting) in `FalicovKimball/Contours.lean` — no assumed inputs.
- `FalicovKimball.proposition_6_1` (Section 6, free energy lower bound of a leaf) in `FalicovKimball/LeafAndPressure.lean` — uses `MatrixEntropyInput d`.
- `FalicovKimball.finite_torus_nonvacuity_witness` in `FalicovKimball/Defs/Witness.lean` — exhibits an explicit finite-torus configuration on `(ℤ/3ℤ)^2` verifying non-vacuity of the finite-torus definitions (it does not construct an instance of `InfiniteSystemInput`).

Not stated in Lean: that every invariant equilibrium state with densities in `D` is a mixture of two (abstract, and after Theorem 1.3; Lean proves the mixture for `μ ∈ K` at `μ_h^*`), that such a state exists (after Corollary 1.2), boxes with free boundary conditions, and the particle–hole symmetry reduction for `ρ_e + ρ_h > 1`.

## Assumed inputs (named structure hypotheses)

Lean does not prove the following two published theorems and one infinite-volume bridge interface; each is passed explicitly as a named structure hypothesis (defined identically in `FalicovKimball/Defs/Model.lean` and `RegistryChallenge.lean`) rather than a global axiom:

1. **`MatrixEntropyInput d`** (`2` mathematical-property fields): operator concavity of binary entropy `s(u) = -u log u - (1 - u) log(1 - u)` under compression (`opBinEnt_compress`) and trace Jensen inequality (`opBinEnt_trace_jensen`), from Hansen–Pedersen (2003), Corollary 2.3 and trace Jensen inequality.
2. **`ConvexAnalysisInput`** (`1` mathematical-property field): the one-sided inclusion of Rockafellar (1970), Theorem 25.6 (`rockafellar_25_6`), that every subgradient of a finite convex function on `ℝ²` at `p` lies in the convex hull of limits of gradients at differentiability points converging to `p`.
3. **`InfiniteSystemInput d U T hT`** (`8` data fields and `17` mathematical-property fields): an abstract infinite-volume interface assumed for every `U` (any real number, or `∞`) and every `T > 0`, before `U₀` and `T₀` are chosen (so formally these constants may depend on `sys`), combining published quantum lattice statistical mechanics (Araki–Moriya 2003, Israel 1979, Bratteli–Robinson 1987 §4.3, Ruelle 1969 Ch. 3) with short infinite-volume bridge steps argued in version 1 of the paper:
   - Published grand-canonical limit, ergodic mixing, and basic state/observable properties: `pressure_tendsto`, `ergodic_cesaro`, and `elecDensity_mix`, `heavyDensity_mix`, `pairHeavy_mix`, `heavyDensity_mem`, `elecDensity_mem`, `pairHeavy_zero`, `pairHeavy_symm`, `restrict_heavy`, `restrict_pair`.
   - Canonical thermodynamic limit, convexity, and Legendre duality: `canonical_tendsto`, `canonical_convex`, `canonical_duality` (following Ruelle's standard argument, which version 1 sketches for this model in the proof of Theorem 1.3(b)).
   - Infinite-volume bridge fields that bundle short arguments from the paper itself: `restrict_freeEnergy_le` (the boundary-bond and quasi-free conditional entropy estimate of Section 7.1, Step 2, including `U = ∞`), `extract_limit` (subsequential weak* extraction with free-energy-density upper bound from Section 3.2), and `ergodic_decomp` (grouping ergodic equilibrium states into a two-state mixture over closed convex density sets `S₁, S₂` from Section 7.1, Step 5 and Section 1.2). Note also that `mixState` is only axiomatized as affine on `elecDensity`, `heavyDensity`, and `pairHeavy`.

The infinite-volume variational lower bound `FalicovKimball.universal_inf_variational_lower` (`e_0(ω) - μ ρ_e(ω) - μ_h ρ_h(ω) - T s(ω) ≥ -P(T, μ, μ_h)`) is derived in Lean from `restrict_freeEnergy_le` and `pressure_tendsto` (with the core torus restriction inequality carried by `restrict_freeEnergy_le`). Shearer's entropy inequality and discrete relative cube isoperimetry (Bollobás–Leader, for `d ≥ 2`) are proved directly from Mathlib in `FalicovKimball/ShearerAndIso.lean`.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the proof architecture, sources, modeling notes, and checker details.

## How to verify

Install Lean 4 via `elan` (the exact toolchain is pinned in `lean-toolchain`) and run from the `lean/` directory:

```bash
lake build FalicovKimball RegistrySolution && lake env lean PrintAxioms.lean
```

Expected output: the build finishes with zero errors and zero `sorry` warnings, and `PrintAxioms.lean` prints only Lean's three standard axioms for all seven headline declarations. Alternatively, run `bash scripts/check.sh` from `lean/` to verify the frozen statement checksums, source scan, full build, and `AUDIT.md` against `CLAIM_MAP.tsv`. To compare `RegistryChallenge.lean` against `RegistrySolution.lean` with Comparator (including nanoda), run:

```bash
lake comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
