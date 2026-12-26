# Guide to the Lean 4 Formalization

This guide documents the Lean 4 formalization of version 1 of *Strong Repulsion Separates Heavy and Light Particles in the Falicov–Kimball Model at Low Positive Temperature*.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Module layout

- `FalicovKimball/Defs/Model.lean` — Concrete finite-torus model definitions (`Torus d L = Fin d → ZMod L`, nearest-neighbor `hoppingMatrix`, `dispersion`, Brillouin-zone `freeDensity` and `freePressureZero`, `Repulsion`, `opBinEnt` via `cfc`, `AdmissibleDM`, `State`, grand-canonical and canonical free energies using the one-particle trace formula `fermionLogZ`, restricted functionals `restrictedFe`/`restrictedFh`, `phiE`/`phiH`) and the three input structures (`MatrixEntropyInput`, `ConvexAnalysisInput`, `InfiniteSystemInput`).
- `FalicovKimball/Defs/Multiscale.lean` — Multiscale cube hierarchy `levelSide s j = s^(2^(j-1))`, density thresholds `levelThresh`, adaptive reading algorithm `readingStep` / `runReading`, leaf data `Leaf`, contour distance `contourDist`, and payment `payCount` / `payCountIn`.
- `FalicovKimball/Defs/Witness.lean` — Explicit finite-torus non-vacuity witness on `(ℤ/3ℤ)^2` (`finite_torus_nonvacuity_witness`). It verifies non-vacuity of the finite-torus definitions; no file constructs an instance of `InfiniteSystemInput`.
- `FalicovKimball/SurfaceEnergy.lean` — Spectral splitting and Fourier multiplier lower bound proving **Lemma 2.1** (`lemma_2_1`), band-window bound with a common envelope and an eventual estimate for each chemical potential (`torus_band_window_bound`), Riemann-sum convergence (`torus_free_band_riemann_convergence`), and strict monotonicity / differentiability of the free band (`free_band_properties`), all directly from Mathlib.
- `FalicovKimball/ShearerAndIso.lean` — Self-contained Mathlib proofs of classical Shannon entropy bounds, subadditivity, Shearer's inequality for translates (`shannonEnt_shearer_translates`), finite Gibbs variational inequality (`gibbs_variational_finset`), and discrete relative cube isoperimetry for `d ≥ 2` (`discrete_cube_rel_isoperimetry`).
- `FalicovKimball/TorusGas.lean` — IMS localization (`ims_localization`), torus variational principle (`freeEnergyFunc_ge_neg_finitePressure`, `exists_finitePressure_minimizer`, `finitePressure_convex`), discrete Fourier diagonalization (`freeGasDM_diag_identity`, `freePressureL_bounds`), **Lemma 2.2** (`lemma_2_2`), a priori lower bound eq. (3.4) (`apriori_freeEnergy_lower`), **Lemma 2.3** (`lemma_2_3`), and **Lemma 3.1** (`lemma_3_1`).
- `FalicovKimball/Gluing.lean` — Regional gluing with random torus shifts and smooth cutoff partitions of unity proving **Proposition 4.1** (`proposition_4_1`) and **Proposition 4.2** (`proposition_4_2`).
- `FalicovKimball/Contours.lean` — Adaptive reading-algorithm invariants (`leaf_termination_invariants`), multiscale payment bounds **Lemma 5.1** (`lemma_5_1`), and Peierls leaf-counting partition bound **Proposition 7.1** (`proposition_7_1`).
- `FalicovKimball/LeafAndPressure.lean` — Regional decomposition and geometric `r`-averaging proving **Proposition 6.1** (`proposition_6_1`), diagonal coexistence pressure lower bound in **Proposition 3.2** (`proposition_3_2`), and low-temperature pressure & density bounds **Lemma 3.3** (`lemma_3_3`).
- `FalicovKimball/Paper/Theorems.lean` — Infinite-volume variational lower bound (`universal_inf_variational_lower`, derived from `restrict_freeEnergy_le` and `pressure_tendsto`), **Theorem 1.1** (`theorem_1_1`), **Corollary 1.2** (`corollary_1_2`), **Theorem 1.3(a)** (`theorem_1_3_a`), **Theorem 1.3(b)** (`theorem_1_3_b`), and **Equation (1.3)** (`equation_1_3`).
- `RegistryChallenge.lean` — Self-contained copy of the definitions and the seven compared headline theorem statements (with `sorry` proof placeholders) for Comparator.
- `RegistrySolution.lean` — Imports `FalicovKimball` to supply the completed proofs to Comparator.
- `PrintAxioms.lean` — Axiom-printing check file for all seven compared statements.

## Assumed inputs and sources

1. **`MatrixEntropyInput d`** (`2` mathematical-property fields, `FalicovKimball/Defs/Model.lean`):
   - `opBinEnt_compress`: compression inequality for the operator-concave binary entropy `s(u) = -u log u - (1 - u) log(1 - u)` on `[0, 1]`.
   - `opBinEnt_trace_jensen`: trace Jensen inequality for `∑_i φ_i^2 = 1`.
   - Source: F. Hansen and G. K. Pedersen, *Jensen's operator inequality*, Bull. London Math. Soc. 35 (2003), 553–564, Corollary 2.3 and trace Jensen inequality.
2. **`ConvexAnalysisInput`** (`1` mathematical-property field, `FalicovKimball/Defs/Model.lean`):
   - `rockafellar_25_6`: one-sided inclusion that for a finite convex function on `ℝ²`, every subgradient at `p` lies in the convex hull of limits of gradients at differentiability points converging to `p`.
   - Source: R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970), Theorem 25.6.
3. **`InfiniteSystemInput d U T hT`** (`8` data fields and `17` mathematical-property fields, `FalicovKimball/Defs/Model.lean`):
   - Packages the thermodynamic limits of the grand-canonical and canonical ensembles, an abstract carrier `InfState` for translation-invariant states with observable maps (`heavyDensity`, `elecDensity`, `pairHeavy`, `intrinsicFreeEnergy`, `isErgodic`, `mixState`), torus restriction and subsequential extraction, ergodic Cesàro mixing and ergodic decomposition, and canonical Legendre duality.
   - Sources for the standard infinite-volume theory: H. Araki and H. Moriya, *Equilibrium statistical mechanics of fermion lattice systems*, Rev. Math. Phys. 15 (2003), 93–198; R. B. Israel, *Convexity in the Theory of Lattice Gases*, Princeton University Press (1979); O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1* (2nd ed., Springer, 1987), §4.3; D. Ruelle, *Statistical Mechanics: Rigorous Results* (1969), Ch. 3.
   - The infinite-volume input includes six assumptions from this paper. These concern torus restriction, subsequential convergence of the specified observables with a free-energy-density bound, two-part ergodic decomposition, and the canonical limit, convexity and duality. `restrict_freeEnergy_le` is the torus restriction estimate of Section 7.1, Step 2. `extract_limit` gives subsequential convergence of the two densities and heavy-particle pair expectations with a free-energy-density upper bound. `ergodic_decomp` uses a cover of the ergodic equilibrium densities by two closed convex sets. Only components of positive weight must belong to the corresponding sets. The paper also applies Ruelle’s argument to this model for `canonical_tendsto`, `canonical_convex` and `canonical_duality`. The density interval is `0 < n < 1` and the supremum in duality is over that interval.

## Modeling notes

- **Dimension `d ≥ 2`:** Every main theorem requires `2 ≤ d`, matching the paper's setting where discrete cube isoperimetry and phase separation hold.
- **One-particle electron trace:** `fermionLogZ` defines the fermion log-partition function via the one-particle matrix formula rather than building Fock space and CAR operators `c_x`.
- **Repulsion `U`:** Represented by the inductive type `Repulsion` (`finite (u : ℝ)` or `infinite`), with `U.ge U₀` meaning `U₀ ≤ u` for finite `U` and `True` for `U = ∞`. At `U = ∞`, admissible one-particle density matrices vanish on heavy-occupied rows (`w_x n_x = 0`).
- **Torus size.** The finite-torus observables are defined for nonzero `L`. The nearest-neighbor estimates use `L ≥ 3` to keep opposite neighbors distinct.
- **Quantifier order for `sys`:** In `theorem_1_1`, `corollary_1_2`, `theorem_1_3_a`, `theorem_1_3_b`, and `equation_1_3`, the parameter `sys : ∀ U T hT, InfiniteSystemInput d U T hT` precedes `∃ U₀` in all five results. It also precedes `∃ T₀` in the first four. `equation_1_3` takes a limit as `T → 0⁺`.
- **Abstract mixture `mixState`:** `mixState θ ω₁ ω₂` is assumed affine for `0 ≤ θ ≤ 1` on `elecDensity`, `heavyDensity`, and `pairHeavy`, without constructing the full C*-algebra state space.
- **Unique transition point `μ_h^*`:** Encoded via `IsTransitionPoint d U T μ ν μh_star` (nondifferentiability of `μ_h ↦ P(T, μ, μ_h)` with one-sided slopes `≤ ν` below and `≥ 1 - ν` above), which by convexity of `P` uniquely identifies `μ_h^*` for `ν ≤ 1/4` across Theorem 1.1 and Theorem 1.3(a).

## Verification checks

- **Lean 4 kernel:** Full build of `FalicovKimball`, `RegistrySolution`, and `PrintAxioms` (`lean-toolchain` pinned to `v4.35.0`), confirming zero errors, zero `sorry` in all proof modules, and only `[propext, Classical.choice, Quot.sound]` in `#print axioms`.
- **Comparator and nanoda.** `lake comparator --config=comparator.json` checks the seven configured Lean statements against the supplied proofs under the permitted axioms and enables nanoda replay.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
