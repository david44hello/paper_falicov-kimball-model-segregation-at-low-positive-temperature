/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import Mathlib

/-!
# Falicov-Kimball Model at Low Positive Temperature: Real-Object Definitions and External Inputs

This file defines all mathematical objects for the Falicov-Kimball model on `ℤ^d` and the
finite torus `(ℤ / L ℤ)^d` (`d ≥ 2`, `L ≥ 3`):
- the finite torus `Torus d L`, lattice `Lattice d`, nearest-neighbor adjacency, and hopping matrix;
- the `Repulsion` inductive type (`finite U` and `infinite`) with the exact support restriction
  `Γ 1_W = 0` at `U = ∞`;
- binary operator entropy `opBinEnt`, one-particle density matrices, finite-volume states,
  variational free-energy functional `freeEnergyFunc`, finite-volume pressure `finitePressure`
  (with `fermionLogZ` defined via its one-particle spectral formula), infinite-volume pressure
  `pressure`, Legendre free energy `freeEnergy`, and canonical two-site agreement
  `canonicalAgreement`;
- the restricted free-energy functionals `restrictedFe`, `restrictedFh`, `phiE`, `phiH`;
- two published textbook interfaces (`MatrixEntropyInput`, `ConvexAnalysisInput`) and one
  infinite-volume bridge interface (`InfiniteSystemInput`), with zero custom axioms.
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators Matrix ComplexOrder
open MeasureTheory Filter Topology

/-! ### 0. Tactic-Free Small Arithmetic Helpers -/

/-- Plain term proof that `3 ≤ L` implies `NeZero L` (avoids tactic helpers in definitions). -/
theorem neZeroOfThreeLe {L : ℕ} (h : 3 ≤ L) : NeZero L :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) h)⟩

/-! ### 1. Lattice, Torus, Adjacency, and Hopping Operator -/

/-- The `d`-dimensional integer lattice `ℤ^d`. -/
abbrev Lattice (d : ℕ) : Type := Fin d → ℤ

/-- The `d`-dimensional discrete torus `(ℤ / L ℤ)^d`. -/
abbrev Torus (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbor adjacency on `ℤ^d`. -/
def latticeAdj {d : ℕ} (x y : Lattice d) : Prop :=
  ∃ j : Fin d, (∀ i : Fin d, i ≠ j → x i = y i) ∧ (y j = x j + 1 ∨ x j = y j + 1)

instance instDecidableLatticeAdj {d : ℕ} (x y : Lattice d) : Decidable (latticeAdj x y) :=
  inferInstanceAs
    (Decidable (∃ j : Fin d, (∀ i : Fin d, i ≠ j → x i = y i) ∧ (y j = x j + 1 ∨ x j = y j + 1)))

/-- Finite set of `2d` nearest neighbors of `x ∈ ℤ^d`. -/
def latticeNeighbors {d : ℕ} (x : Lattice d) : Finset (Lattice d) :=
  Finset.univ.biUnion fun j : Fin d =>
    {Function.update x j (x j + 1), Function.update x j (x j - 1)}

/-- `ℓ¹` distance on `ℤ^d`. -/
def l1Dist {d : ℕ} (x y : Lattice d) : ℕ :=
  ∑ j : Fin d, (x j - y j).natAbs

/-- Nearest-neighbor adjacency on `(ℤ / L ℤ)^d`. For `L ≥ 3`, every vertex has `2d` distinct
    nearest neighbors with no duplicate bonds. -/
def torusAdj {d L : ℕ} (x y : Torus d L) : Prop :=
  ∃ j : Fin d, (∀ i : Fin d, i ≠ j → x i = y i) ∧ (y j = x j + 1 ∨ x j = y j + 1)

instance instDecidableTorusAdj {d L : ℕ} (x y : Torus d L) : Decidable (torusAdj x y) :=
  inferInstanceAs
    (Decidable (∃ j : Fin d, (∀ i : Fin d, i ≠ j → x i = y i) ∧ (y j = x j + 1 ∨ x j = y j + 1)))

/-- Canonical projection `ℤ^d → (ℤ / L ℤ)^d`. -/
def toTorus {d : ℕ} (L : ℕ) (x : Lattice d) : Torus d L :=
  fun j => (x j : ZMod L)

/-- Discrete hopping matrix `(h u)(x) = -∑_{y ~ x} u(y)` on `(ℤ / L ℤ)^d`. -/
def hoppingMatrix (d L : ℕ) : Matrix (Torus d L) (Torus d L) ℂ :=
  fun x y => if torusAdj x y then (-1 : ℂ) else 0

/-- Diagonal multiplication operator by a real function `φ`. -/
def diagReal {ι : Type*} [DecidableEq ι] (φ : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x => (φ x : ℂ)

/-- Orthogonal projection `1_B` onto a finite subset `B ⊆ Λ`. -/
def projMatrix {ι : Type*} [DecidableEq ι] (B : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x => if x ∈ B then (1 : ℂ) else 0

/-- Restriction of the torus hopping matrix to `Ω = Λ \ W` (for `U = ∞`). -/
def restrictedHopping (d L : ℕ) (W : Finset (Torus d L)) :
    Matrix {x : Torus d L // x ∉ W} {x : Torus d L // x ∉ W} ℂ :=
  fun x y => hoppingMatrix d L x.1 y.1

/-- Discrete Dirichlet energy `|∇φ|_1^2 = ∑_{⟨x,y⟩} (φ(x) - φ(y))^2` on the torus. -/
noncomputable def torusGradSq {d L : ℕ} [NeZero L] (φ : Torus d L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Torus d L, ∑ y : Torus d L,
    if torusAdj x y then (φ x - φ y) ^ 2 else 0

/-- Discrete Dirichlet energy `∑_{⟨x,y⟩} (D(x) - D(y))^2` on `ℤ^d` for `D` supported in `S`. -/
noncomputable def latticeGradSq {d : ℕ} (S : Finset (Lattice d)) (D : Lattice d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x ∈ S ∪ S.biUnion latticeNeighbors, ∑ y ∈ latticeNeighbors x,
    (D x - D y) ^ 2

/-- Trace `Tr((h - μ) G)` for a finitely supported Hermitian operator `G` on `S ⊆ ℤ^d`. -/
def latticeHopTrace {d : ℕ} (μ : ℝ) (S : Finset (Lattice d)) (G : Matrix S S ℂ) : ℝ :=
  (∑ x : S, ∑ y : S, (if latticeAdj x.1 y.1 then (-1 : ℂ) else 0) * G y x).re -
    μ * (G.trace).re

/-- Number of boundary bonds `#∂W` between `W` and `Ω = Λ \ W` on the torus. -/
def bdryCard {d L : ℕ} [NeZero L] (W : Finset (Torus d L)) : ℕ :=
  ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
    p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2).card

/-- Number of boundary bonds `#∂W_Q` between `W` and `Ω` that meet a subset `Q ⊆ Λ`. -/
def bdryCardTouching {d L : ℕ} [NeZero L] (W Q : Finset (Torus d L)) : ℕ :=
  ((Finset.univ.product Finset.univ).filter fun p : Torus d L × Torus d L =>
    p.1 ∉ W ∧ p.2 ∈ W ∧ torusAdj p.1 p.2 ∧ (p.1 ∈ Q ∨ p.2 ∈ Q)).card

/-! ### 2. Free-Electron Band Dispersion, Density, and Ground-State Pressure -/

/-- Free-fermion dispersion `ε(k) = -2 ∑_{j=1}^d cos(k_j)`. -/
noncomputable def dispersion (d : ℕ) (k : Fin d → ℝ) : ℝ :=
  -2 * ∑ j : Fin d, Real.cos (k j)

/-- Brillouin zone `[-π, π]^d`. -/
def brillouinZone (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (-Real.pi) Real.pi

/-- Zero-temperature free-electron density `n(μ) = (2π)^{-d} ∫_{ε(k) < μ} dk`. -/
noncomputable def freeDensity (d : ℕ) (μ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    (MeasureTheory.volume {k : Fin d → ℝ | k ∈ brillouinZone d ∧ dispersion d k < μ}).toReal

/-- Zero-temperature free-electron pressure `p_0(μ) = (2π)^{-d} ∫ (ε(k) - μ)_- dk`. -/
noncomputable def freePressureZero (d : ℕ) (μ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ k in brillouinZone d, max 0 (μ - dispersion d k)

/-- Discrete torus momentum `k ∈ (2π / L) (ℤ / L ℤ)^d`. -/
noncomputable def torusMom {d : ℕ} (L : ℕ) (k : Torus d L) : Fin d → ℝ :=
  fun j => (2 * Real.pi / (L : ℝ)) * ((k j).val : ℝ)

/-- Finite-torus free-gas pressure `p_L = (T / N) ∑_k log(1 + exp(-(ε(k) - μ) / T))`. -/
noncomputable def freePressureL (d L : ℕ) [NeZero L] (T μ : ℝ) : ℝ :=
  (T / ((L ^ d : ℕ) : ℝ)) *
    ∑ k : Torus d L, Real.log (1 + Real.exp (-(dispersion d (torusMom L k) - μ) / T))

/-- Finite-torus free-gas one-particle density matrix `γ = (1 + exp((h - μ)/T))⁻¹`. -/
noncomputable def freeGasDM (d L : ℕ) [NeZero L] (T μ : ℝ) :
    Matrix (Torus d L) (Torus d L) ℂ :=
  cfc (fun e : ℝ => (1 + Real.exp ((e - μ) / T))⁻¹) (hoppingMatrix d L)

/-! ### 3. Repulsion Parameter, Binary Operator Entropy, States, and Free Energy -/

/-- Exact repulsion parameter: either a finite real `U` or hard-core `U = ∞`. -/
inductive Repulsion : Type where
  | finite (U : ℝ)
  | infinite

/-- Order predicate `U ≥ U₀`, always true for `U = ∞`. -/
def Repulsion.ge (U : Repulsion) (U₀ : ℝ) : Prop :=
  match U with
  | .finite u => U₀ ≤ u
  | .infinite => True

/-- Scalar binary entropy `s(u) = -u log u - (1 - u) log(1 - u)` on `[0, 1]` (`0 log 0 = 0`). -/
noncomputable def binEnt (u : ℝ) : ℝ :=
  -(u * Real.log u) - (1 - u) * Real.log (1 - u)

/-- Operator binary entropy `s(Γ)` via continuous functional calculus on Hermitian matrices. -/
noncomputable def opBinEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  cfc binEnt Γ

/-- Trace of binary operator entropy `Tr s(Γ)`. -/
noncomputable def trBinEnt {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℂ) : ℝ :=
  (opBinEnt Γ).trace.re

/-- One-particle density matrix condition `0 ≤ Γ ≤ 1`. -/
def IsOneParticleDM {ι : Type*} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι ℂ) : Prop :=
  Γ.PosSemidef ∧ (1 - Γ).PosSemidef

/-- Admissible one-particle density matrix for heavy configuration `W` and repulsion `U`:
    `0 ≤ Γ ≤ 1`, and at `U = ∞` electrons are excluded from `W` (`Γ 1_W = 0`). -/
def AdmissibleDM {d L : ℕ} [NeZero L] (U : Repulsion) (W : Finset (Torus d L))
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) : Prop :=
  IsOneParticleDM Γ ∧ (U = .infinite → ∀ x ∈ W, ∀ y : Torus d L, Γ x y = 0)

/-- Single-particle electron energy `Tr((h + U 1_W - μ) Γ)` with `U 1_W Γ = 0` at `U = ∞`. -/
def elecEnergy {d L : ℕ} [NeZero L] (U : Repulsion) (μ : ℝ) (W : Finset (Torus d L))
    (Γ : Matrix (Torus d L) (Torus d L) ℂ) : ℝ :=
  ((hoppingMatrix d L - (μ : ℂ) • (1 : Matrix (Torus d L) (Torus d L) ℂ)) * Γ).trace.re +
    match U with
    | .finite u => u * ∑ x ∈ W, (Γ x x).re
    | .infinite => 0

/-- Exact free-fermion log-partition function `log Tr exp(-(H(W) - μ N_e) / T)` for fixed `W`,
    expressed via the single-particle spectrum of `h + U 1_W` (or `h|_Ω` for `U = ∞`). -/
noncomputable def fermionLogZ (d L : ℕ) [NeZero L] (U : Repulsion) (T μ : ℝ)
    (W : Finset (Torus d L)) : ℝ :=
  match U with
  | .finite u =>
      (cfc (fun e : ℝ => Real.log (1 + Real.exp (-(e - μ) / T)))
        (hoppingMatrix d L + (u : ℂ) • projMatrix W)).trace.re
  | .infinite =>
      (cfc (fun e : ℝ => Real.log (1 + Real.exp (-(e - μ) / T)))
        (restrictedHopping d L W)).trace.re

/-- Classical Shannon entropy `S(P) = -∑_W P(W) log P(W)` of a law on a finite type. -/
noncomputable def shannonEnt {ι : Type*} [Fintype ι] (P : ι → ℝ) : ℝ :=
  -∑ x : ι, P x * Real.log (P x)

/-- Marginal law `P_Y` of `W ∩ Y` on subsets of `Torus d L`. -/
def marginalLaw {d L : ℕ} [NeZero L] (P : Finset (Torus d L) → ℝ) (Y : Finset (Torus d L)) :
    Finset (Torus d L) → ℝ :=
  fun A => ∑ W : Finset (Torus d L), if W ∩ Y = A then P W else 0

/-- Finite-volume state `f = (P, {Γ_W})` of Section 3.1. -/
structure State (d L : ℕ) [NeZero L] (U : Repulsion) where
  heavyLaw : Finset (Torus d L) → ℝ
  heavyLaw_nonneg : ∀ W, 0 ≤ heavyLaw W
  heavyLaw_sum : ∑ W : Finset (Torus d L), heavyLaw W = 1
  dm : Finset (Torus d L) → Matrix (Torus d L) (Torus d L) ℂ
  dm_admissible : ∀ W, AdmissibleDM U W (dm W)

/-- Mean heavy-particle density `g(f) = E|W| / N`. -/
noncomputable def heavyDensityFinite {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) : ℝ :=
  (∑ W : Finset (Torus d L), f.heavyLaw W * (W.card : ℝ)) / ((L ^ d : ℕ) : ℝ)

/-- Mean electron density `ρ_e(f) = E[Tr Γ_W] / N`. -/
noncomputable def elecDensityFinite {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) : ℝ :=
  (∑ W : Finset (Torus d L), f.heavyLaw W * (f.dm W).trace.re) / ((L ^ d : ℕ) : ℝ)

/-- Finite-volume two-site heavy-occupancy expectation `P(x ∈ W ∧ y ∈ W)`. -/
def pairHeavyFinite {d L : ℕ} [NeZero L] {U : Repulsion}
    (f : State d L U) (x y : Lattice d) : ℝ :=
  ∑ W : Finset (Torus d L),
    if toTorus L x ∈ W ∧ toTorus L y ∈ W then f.heavyLaw W else 0

/-- Variational free-energy functional `F^{μ_h}(f)` of eq. (3.1). -/
noncomputable def freeEnergyFunc (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μh : ℝ)
    (f : State d L U) : ℝ :=
  (∑ W : Finset (Torus d L), f.heavyLaw W *
      (elecEnergy U μ W (f.dm W) - T * trBinEnt (f.dm W) - μh * (W.card : ℝ))) -
    T * shannonEnt f.heavyLaw

/-- Finite-volume grand-canonical pressure `P_L(T, μ, μ_h)` of eq. (1.2). -/
noncomputable def finitePressure (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μh : ℝ) : ℝ :=
  (T / ((L ^ d : ℕ) : ℝ)) *
    Real.log (∑ W : Finset (Torus d L),
      Real.exp (μh * (W.card : ℝ) / T + fermionLogZ d L U T μ W))

/-- Safe wrapper for `finitePressure` on any `L : ℕ` (returns `0` for `L < 3`). -/
noncomputable def finitePressureNat (d L : ℕ) (U : Repulsion) (T μ μh : ℝ) : ℝ :=
  if h : 3 ≤ L then
    letI : NeZero L := neZeroOfThreeLe h
    finitePressure d L U T μ μh
  else 0

/-- Infinite-volume pressure `P(T, μ, μ_h) = lim_{L→∞} P_L`. -/
noncomputable def pressure (d : ℕ) (U : Repulsion) (T μ μh : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun L : ℕ => finitePressureNat d L U T μ μh

/-- Legendre-Fenchel free energy `f(ρ_e, ρ_h) = sup_{μ, μ_h} (μ ρ_e + μ_h ρ_h - P)`. -/
noncomputable def freeEnergy (d : ℕ) (U : Repulsion) (T ρe ρh : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ μ μh : ℝ, v = μ * ρe + μh * ρh - pressure d U T μ μh}

/-- Canonical finite-volume free energy per site with `[n N]` heavy particles. -/
noncomputable def canonicalFreeEnergyL (d L : ℕ) [NeZero L] (U : Repulsion) (T μ n : ℝ) : ℝ :=
  -(T / ((L ^ d : ℕ) : ℝ)) *
    Real.log (∑ W ∈ Finset.univ.filter (fun W : Finset (Torus d L) =>
        W.card = Nat.floor (n * ((L ^ d : ℕ) : ℝ))),
      Real.exp (fermionLogZ d L U T μ W))

/-- Safe wrapper for `canonicalFreeEnergyL` on any `L : ℕ`. -/
noncomputable def canonicalFreeEnergyNat (d L : ℕ) (U : Repulsion) (T μ n : ℝ) : ℝ :=
  if h : 3 ≤ L then
    letI : NeZero L := neZeroOfThreeLe h
    canonicalFreeEnergyL d L U T μ n
  else 0

/-- Infinite-volume canonical free energy `f_c(n)`. -/
noncomputable def canonicalFreeEnergy (d : ℕ) (U : Repulsion) (T μ n : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun L : ℕ => canonicalFreeEnergyNat d L U T μ n

/-- Canonical two-site agreement probability `⟨δ_{w_x, w_y}⟩_L` on the torus with
    `[n_h N]` heavy particles. -/
noncomputable def canonicalAgreementL (d L : ℕ) [NeZero L] (U : Repulsion) (T μ nh : ℝ)
    (x y : Lattice d) : ℝ :=
  let S := Finset.univ.filter fun W : Finset (Torus d L) =>
    W.card = Nat.floor (nh * ((L ^ d : ℕ) : ℝ))
  (∑ W ∈ S, (if (toTorus L x ∈ W ↔ toTorus L y ∈ W) then (1 : ℝ) else 0) *
      Real.exp (fermionLogZ d L U T μ W)) /
    (∑ W ∈ S, Real.exp (fermionLogZ d L U T μ W))

/-- Safe wrapper for `canonicalAgreementL` on any `L : ℕ`. -/
noncomputable def canonicalAgreement (d L : ℕ) (U : Repulsion) (T μ nh : ℝ)
    (x y : Lattice d) : ℝ :=
  if h : 3 ≤ L then
    letI : NeZero L := neZeroOfThreeLe h
    canonicalAgreementL d L U T μ nh x y
  else 0

/-! ### 4. Restricted Free Energies (Section 3.2) and Regional Cutoffs (Section 4) -/

/-- Electron-rich restricted free energy `F_e^{μ_h}(f)` of eq. (3.5). -/
noncomputable def restrictedFe (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μh b : ℝ)
    (baseSide : ℕ) (f : State d L U) : ℝ :=
  freeEnergyFunc d L U T μ μh f +
    (((L ^ d : ℕ) : ℝ) / (baseSide : ℝ)) * max 0 (heavyDensityFinite f - 3 * b)

/-- Heavy-rich restricted free energy `F_h^{μ_h}(f)` of eq. (3.5). -/
noncomputable def restrictedFh (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μh b : ℝ)
    (baseSide : ℕ) (f : State d L U) : ℝ :=
  freeEnergyFunc d L U T μ μh f +
    (((L ^ d : ℕ) : ℝ) / (baseSide : ℝ)) * max 0 (1 - 3 * b - heavyDensityFinite f)

/-- Minimum per site `φ_e(μ_h)` of `F_e^{μ_h}`. -/
noncomputable def phiE (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μh b : ℝ)
    (baseSide : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ f : State d L U, v = restrictedFe d L U T μ μh b baseSide f / ((L ^ d : ℕ) : ℝ)}

/-- Minimum per site `φ_h(μ_h)` of `F_h^{μ_h}`. -/
noncomputable def phiH (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μh b : ℝ)
    (baseSide : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ f : State d L U, v = restrictedFh d L U T μ μh b baseSide f / ((L ^ d : ℕ) : ℝ)}

/-! ### 6. Clean Typed Aim-1 Published Textbook Interfaces (Zero Custom Axioms) -/

/-- Supporting-plane slope (subgradient) of a function `f : ℝ × ℝ → ℝ` at `p`. -/
def IsSubgrad2 (f : ℝ × ℝ → ℝ) (p g : ℝ × ℝ) : Prop :=
  ∀ q : ℝ × ℝ, f p + g.1 * (q.1 - p.1) + g.2 * (q.2 - p.2) ≤ f q

/-- **Published Textbook Input EI-02 (Hansen-Pedersen 2003, Cor 2.3 & Trace Jensen):**
    Operator concavity of binary entropy `s(u) = -u log u - (1 - u) log(1 - u)` on `[0, 1]`. -/
structure MatrixEntropyInput (d : ℕ) : Prop where
  opBinEnt_compress :
    ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ (B : Finset (Torus d L)) (Γ : Matrix (Torus d L) (Torus d L) ℂ),
        IsOneParticleDM Γ →
        (opBinEnt (projMatrix B * Γ * projMatrix B) -
          projMatrix B * opBinEnt Γ * projMatrix B).PosSemidef
  opBinEnt_trace_jensen :
    ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ (m : ℕ) (φ : Fin m → Torus d L → ℝ) (Γ : Fin m → Matrix (Torus d L) (Torus d L) ℂ),
        (∀ x : Torus d L, ∑ i : Fin m, (φ i x) ^ 2 = 1) →
        (∀ i : Fin m, IsOneParticleDM (Γ i)) →
        ∑ i : Fin m, ((diagReal (φ i) * opBinEnt (Γ i) * diagReal (φ i)).trace).re ≤
          trBinEnt (∑ i : Fin m, diagReal (φ i) * Γ i * diagReal (φ i))

/-- **Published Textbook Input EI-06 (Rockafellar 1970, Theorem 25.6):**
    For a finite convex function on `ℝ²`, every supporting-plane slope at `p` lies in the
    convex hull of limits of gradients at differentiability points converging to `p`. -/
structure ConvexAnalysisInput : Prop where
  rockafellar_25_6 :
    ∀ (f : ℝ × ℝ → ℝ), ConvexOn ℝ Set.univ f →
      ∀ (p g : ℝ × ℝ), IsSubgrad2 f p g →
        g ∈ convexHull ℝ {ξ : ℝ × ℝ |
          ∃ (u gu : ℕ → ℝ × ℝ),
            Filter.Tendsto u Filter.atTop (nhds p) ∧
            Filter.Tendsto gu Filter.atTop (nhds ξ) ∧
            ∀ n : ℕ, HasFDerivAt f
              ((gu n).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (gu n).2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u n)}

/-- **Infinite-Volume Interface (Araki-Moriya 2003, Israel 1979, Bratteli-Robinson 1987 §4.3,
    Ruelle 1969 Ch. 3, plus short infinite-volume bridge steps argued in version 1 of the paper):**
    Packages the thermodynamic limits of the grand-canonical and canonical ensembles, an abstract
    carrier `InfState` for translation-invariant states with observable maps, torus restriction
    (`restrict_freeEnergy_le`, bundling Section 7.1 Step 2 for all `U ≤ ∞`), weak*-subsequential
    limit extraction (`extract_limit`, bundling Section 3.2), ergodic Cesàro mixing and two-part
    ergodic decomposition (`ergodic_decomp`, bundling Section 7.1 Step 5 and Section 1.2), and
    canonical Legendre duality. -/
structure InfiniteSystemInput (d : ℕ) (U : Repulsion) (T : ℝ) (hT : 0 < T) where
  /-- Thermodynamic limit of grand-canonical pressure. -/
  pressure_tendsto :
    ∀ (μ μh : ℝ),
      Filter.Tendsto (fun L : ℕ => finitePressureNat d L U T μ μh)
        Filter.atTop (nhds (pressure d U T μ μh))
  /-- Type of translation-invariant states of the infinite system admissible for `U`. -/
  InfState : Type
  heavyDensity : InfState → ℝ
  elecDensity : InfState → ℝ
  pairHeavy : InfState → Lattice d → ℝ
  /-- Intrinsic free energy per site `e_0(ω) - T s(ω)` (hopping + repulsion minus `T` times
      entropy per site, independent of chemical potentials `μ, μ_h`). -/
  intrinsicFreeEnergy : InfState → ℝ
  isErgodic : InfState → Prop
  /-- Convex mixture `(1 - θ) ω₁ + θ ω₂` on the convex space of translation-invariant states. -/
  mixState : ℝ → InfState → InfState → InfState
  elecDensity_mix :
    ∀ (θ : ℝ) (ω₁ ω₂ : InfState), θ ∈ Set.Icc (0 : ℝ) 1 →
      elecDensity (mixState θ ω₁ ω₂) = (1 - θ) * elecDensity ω₁ + θ * elecDensity ω₂
  heavyDensity_mix :
    ∀ (θ : ℝ) (ω₁ ω₂ : InfState), θ ∈ Set.Icc (0 : ℝ) 1 →
      heavyDensity (mixState θ ω₁ ω₂) = (1 - θ) * heavyDensity ω₁ + θ * heavyDensity ω₂
  pairHeavy_mix :
    ∀ (θ : ℝ) (ω₁ ω₂ : InfState) (r : Lattice d), θ ∈ Set.Icc (0 : ℝ) 1 →
      pairHeavy (mixState θ ω₁ ω₂) r = (1 - θ) * pairHeavy ω₁ r + θ * pairHeavy ω₂ r
  heavyDensity_mem : ∀ ω, heavyDensity ω ∈ Set.Icc (0 : ℝ) 1
  elecDensity_mem : ∀ ω, elecDensity ω ∈ Set.Icc (0 : ℝ) 1
  pairHeavy_zero : ∀ ω, pairHeavy ω 0 = heavyDensity ω
  pairHeavy_symm : ∀ ω r, pairHeavy ω (-r) = pairHeavy ω r
  /-- Torus restriction of an infinite-volume state (`restrict_freeEnergy_le` assumes the
      finite-torus restriction free-energy bound argued in Section 7.1, Step 2 of version 1,
      for all `U ≤ ∞`). -/
  restrictToTorus : InfState → ∀ (L : ℕ) [NeZero L], 3 ≤ L → State d L U
  restrict_heavy :
    ∀ (ω : InfState) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (x : Torus d L),
      (∑ W : Finset (Torus d L), if x ∈ W then (restrictToTorus ω L hL).heavyLaw W else 0) =
        heavyDensity ω
  restrict_pair :
    ∀ (ω : InfState) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (x r : Lattice d),
      (∀ j : Fin d, 0 ≤ x j ∧ x j < (L : ℤ) ∧ 0 ≤ x j + r j ∧ x j + r j < (L : ℤ)) →
      pairHeavyFinite (restrictToTorus ω L hL) x (x + r) = pairHeavy ω r
  restrict_freeEnergy_le :
    ∀ (ω : InfState) (μ μh : ℝ),
      ∃ C_bdry : ℝ, ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L),
        freeEnergyFunc d L U T μ μh (restrictToTorus ω L hL) ≤
          ((L ^ d : ℕ) : ℝ) *
              (intrinsicFreeEnergy ω - μ * elecDensity ω - μh * heavyDensity ω) +
            C_bdry * ((L ^ (d - 1) : ℕ) : ℝ)
  /-- Subsequential weak* limit extraction and free-energy-density upper bound for
      finite-volume states whose heavy law is translation-invariant (argued in Section 3.2 of
      version 1 via concavity of entropy, Shearer's inequality / strong subadditivity, and
      Araki-Moriya 2003). -/
  extract_limit :
    ∀ (Lseq : ℕ → ℕ) (hL3 : ∀ n, 3 ≤ Lseq n) (_hLtop : Filter.Tendsto Lseq Filter.atTop Filter.atTop)
      (fseq : ∀ n, letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n); State d (Lseq n) U)
      (_hInv : ∀ n,
        letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
        ∀ (t : Torus d (Lseq n)) (W : Finset (Torus d (Lseq n))),
          (fseq n).heavyLaw (W.image (· + t)) = (fseq n).heavyLaw W),
      ∃ (sub : ℕ → ℕ) (ω : InfState),
        StrictMono sub ∧
        Filter.Tendsto
          (fun n : ℕ =>
            letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
            heavyDensityFinite (fseq (sub n)))
          Filter.atTop (nhds (heavyDensity ω)) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
            elecDensityFinite (fseq (sub n)))
          Filter.atTop (nhds (elecDensity ω)) ∧
        (∀ x y : Lattice d,
          Filter.Tendsto
            (fun n : ℕ =>
              letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
              pairHeavyFinite (fseq (sub n)) x y)
            Filter.atTop (nhds (pairHeavy ω (y - x)))) ∧
        (∀ (μ μh M : ℝ),
          (∀ᶠ (n : ℕ) in Filter.atTop,
            letI : NeZero (Lseq (sub n)) := neZeroOfThreeLe (hL3 (sub n))
            freeEnergyFunc d (Lseq (sub n)) U T μ μh (fseq (sub n)) /
              (((Lseq (sub n)) ^ d : ℕ) : ℝ) ≤ M) →
          intrinsicFreeEnergy ω - μ * elecDensity ω - μh * heavyDensity ω ≤ M)
  /-- Ergodic Cesàro mixing (Bratteli-Robinson 1987, §4.3). -/
  ergodic_cesaro :
    ∀ ω : InfState, isErgodic ω →
      Filter.Tendsto
        (fun R : ℕ =>
          let box : Finset (Lattice d) :=
            Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)
          (∑ r ∈ box, pairHeavy ω r) / (box.card : ℝ))
        Filter.atTop (nhds ((heavyDensity ω) ^ 2))
  /-- Ergodic decomposition of translation-invariant equilibrium states
      (Bratteli-Robinson 1987, §4.3): if every ergodic equilibrium state has densities in
      `S₁ ∪ S₂` (for closed convex sets `S₁, S₂`), then `ω` is a mixture of two equilibrium states
      with densities in `S₁` and `S₂`. -/
  ergodic_decomp :
    ∀ (μ μh : ℝ) (ω : InfState),
      intrinsicFreeEnergy ω - μ * elecDensity ω - μh * heavyDensity ω = -pressure d U T μ μh →
      ∀ (S₁ S₂ : Set (ℝ × ℝ)),
        IsClosed S₁ → Convex ℝ S₁ → IsClosed S₂ → Convex ℝ S₂ →
        (∀ ω' : InfState,
          intrinsicFreeEnergy ω' - μ * elecDensity ω' - μh * heavyDensity ω' =
            -pressure d U T μ μh →
          isErgodic ω' →
          (elecDensity ω', heavyDensity ω') ∈ S₁ ∨ (elecDensity ω', heavyDensity ω') ∈ S₂) →
        ∃ (θ : ℝ) (ω₁ ω₂ : InfState),
          θ ∈ Set.Icc (0 : ℝ) 1 ∧
          intrinsicFreeEnergy ω₁ - μ * elecDensity ω₁ - μh * heavyDensity ω₁ =
            -pressure d U T μ μh ∧
          intrinsicFreeEnergy ω₂ - μ * elecDensity ω₂ - μh * heavyDensity ω₂ =
            -pressure d U T μ μh ∧
          ((elecDensity ω₁, heavyDensity ω₁) ∈ S₁ ∨ θ = 1) ∧
          ((elecDensity ω₂, heavyDensity ω₂) ∈ S₂ ∨ θ = 0) ∧
          ω = mixState θ ω₁ ω₂
  /-- Canonical thermodynamic limit, convexity, and Legendre duality (Ruelle 1969, Ch. 3). -/
  canonical_tendsto :
    ∀ (μ n : ℝ), n ∈ Set.Ioo (0 : ℝ) 1 →
      Filter.Tendsto (fun L : ℕ => canonicalFreeEnergyNat d L U T μ n)
        Filter.atTop (nhds (canonicalFreeEnergy d U T μ n))
  canonical_convex :
    ∀ (μ : ℝ), ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (canonicalFreeEnergy d U T μ)
  canonical_duality :
    ∀ (μ μh : ℝ),
      pressure d U T μ μh =
        sSup {v : ℝ | ∃ n ∈ Set.Ioo (0 : ℝ) 1, v = μh * n - canonicalFreeEnergy d U T μ n}

/-- Grand-canonical free energy per site `e_0(ω) - μ ρ_e(ω) - μ_h ρ_h(ω) - T s(ω)`. -/
def freeEnergyDensity {d : ℕ} {U : Repulsion} {T : ℝ} {hT : 0 < T}
    (sys : InfiniteSystemInput d U T hT)
    (ω : sys.InfState) (μ μh : ℝ) : ℝ :=
  sys.intrinsicFreeEnergy ω - μ * sys.elecDensity ω - μh * sys.heavyDensity ω

/-- Equilibrium state predicate via the Araki-Moriya / Israel variational principle. -/
def IsEquilibrium {d : ℕ} {U : Repulsion} {T : ℝ} {hT : 0 < T}
    (sys : InfiniteSystemInput d U T hT)
    (μ μh : ℝ) (ω : sys.InfState) : Prop :=
  freeEnergyDensity sys ω μ μh = -pressure d U T μ μh

/-- Two-site disagreement probability `ω(w_x ≠ w_y) = 2 ω(w_0) - 2 ω(w_0 w_{y - x})`. -/
def disagreeProb {d : ℕ} {U : Repulsion} {T : ℝ} {hT : 0 < T}
    (sys : InfiniteSystemInput d U T hT)
    (ω : sys.InfState) (x y : Lattice d) : ℝ :=
  2 * sys.heavyDensity ω - 2 * sys.pairHeavy ω (y - x)

/-- First-order transition point predicate of Theorem 1.1: `|μ_h^* - p_0(μ)| ≤ ν`,
    nondifferentiable at `μ_h^*`, and one-sided slopes `≤ ν` below `μ_h^*` and `≥ 1 - ν`
    above `μ_h^*` (uniqueness follows by convexity for `ν ≤ 1/4`, not separately stated as a
    Lean theorem). -/
def IsTransitionPoint (d : ℕ) (U : Repulsion) (T μ ν μh_star : ℝ) : Prop :=
  |μh_star - freePressureZero d μ| ≤ ν ∧
  ¬ DifferentiableAt ℝ (fun μh : ℝ => pressure d U T μ μh) μh_star ∧
  (∀ μh : ℝ, μh < μh_star → ∀ r_h : ℝ,
    (∀ μh' : ℝ, pressure d U T μ μh + r_h * (μh' - μh) ≤ pressure d U T μ μh') →
    r_h ≤ ν) ∧
  (∀ μh : ℝ, μh_star < μh → ∀ r_h : ℝ,
    (∀ μh' : ℝ, pressure d U T μ μh + r_h * (μh' - μh) ≤ pressure d U T μ μh') →
    1 - ν ≤ r_h)
/-! ### 7. Main and Section 1-3 Results -/

/-- **Lemma 2.1 (Surface energy).** For `d ≥ 2`, compact `K ⊆ (-2d, 2d)`, there exists
    `c_* > 0` depending only on `d, K` such that for every `μ ∈ K`, finite `S ⊆ ℤ^d`,
    `D : ℤ^d → [0, 1]` supported in `S`, and `0 ≤ G ≤ diag(D)` on `S`,
    `Tr((h - μ) G) + p_0(μ) ∑_x D(x) ≥ c_* ∑_{⟨x,y⟩} (D(x) - D(y))^2`. -/
theorem lemma_2_1 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ))) :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ μ ∈ K, ∀ (S : Finset (Lattice d)) (D : Lattice d → ℝ),
        (∀ x : Lattice d, x ∉ S → D x = 0) →
        (∀ x : Lattice d, D x ∈ Set.Icc (0 : ℝ) 1) →
        ∀ (G : Matrix S S ℂ),
          G.PosSemidef →
          (Matrix.diagonal (fun x : S => (D x.1 : ℂ)) - G).PosSemidef →
          c_star * latticeGradSq S D ≤
            latticeHopTrace μ S G + freePressureZero d μ * ∑ x ∈ S, D x := by sorry

/-- **Proposition 3.2 (Diagonal pressure lower bound).** Given `MatrixEntropyInput d`, `d ≥ 2`,
    compact `K ⊆ (-2d, 2d)`, there exist `b_*, U₀ > 0` depending only on `d, K`, and for every
    `0 < b ≤ b_*` there exist `s ≥ 1` and `0 < η₀ ≤ b/(4s)` (depending only on `d, K, b`) such
    that for every `0 < η ≤ η₀`, `μ ∈ K`, `U ≥ U₀`, `0 < T ≤ η/8`, along a sequence `L_n → ∞`
    with coexistence `μ_{L_n}`, `-P_{L_n}(μ_{L_n}) ≥ φ_{L_n} - o(1)`. -/
theorem proposition_3_2 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) :
    ∃ b_star U₀ : ℝ, 0 < b_star ∧ b_star ≤ 1 / 16 ∧ 0 < U₀ ∧
      ∀ (b : ℝ), 0 < b → b ≤ b_star →
        ∃ (s : ℕ) (η₀ : ℝ), 1 ≤ s ∧ 0 < η₀ ∧ η₀ ≤ b / (4 * (s : ℝ)) ∧
          ∀ (η : ℝ), 0 < η → η ≤ η₀ →
            ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ → ∀ (T : ℝ), 0 < T → T ≤ η / 8 →
              ∃ (Lseq : ℕ → ℕ) (hL3 : ∀ n, 3 ≤ Lseq n) (μseq : ℕ → ℝ) (err : ℕ → ℝ),
                Filter.Tendsto Lseq Filter.atTop Filter.atTop ∧
                Filter.Tendsto err Filter.atTop (nhds 0) ∧
                ∀ n : ℕ,
                  letI : NeZero (Lseq n) := neZeroOfThreeLe (hL3 n)
                  |μseq n - freePressureZero d μ| ≤ η ∧
                  phiE d (Lseq n) U T μ (μseq n) b s = phiH d (Lseq n) U T μ (μseq n) b s ∧
                  phiE d (Lseq n) U T μ (μseq n) b s - err n ≤
                    -finitePressure d (Lseq n) U T μ (μseq n) := by sorry

/-- **Theorem 1.1 (First-order transition).** Given `MatrixEntropyInput d`, `ConvexAnalysisInput`,
    `InfiniteSystemInput` family `sys`, `d ≥ 2`, and compact `K ⊆ (-2d, 2d)`, there exists
    `U₀ > 0` (uniform in `ν`), and for every `0 < ν ≤ 1/4` there exists `T₀ > 0`, such that
    for all `μ ∈ K`, `U ≥ U₀` (including `U = ∞`), and `0 < T ≤ T₀`, there exists a transition
    point `μ_h^*` (`IsTransitionPoint`, uniqueness follows by convexity for `ν ≤ 1/4`, not
    separately stated as a Lean theorem) with
    `|μ_h^* - p_0(μ)| ≤ ν` at which `μ_h ↦ P(T, μ, μ_h)` is not differentiable, supporting slopes
    in `μ_h` are `≤ ν` for `μ_h < μ_h^*` and `≥ 1 - ν` for `μ_h > μ_h^*`, and at `μ_h^*` there
    exist two equilibrium states in `InfState` with the stated heavy and electron densities. -/
theorem theorem_1_1 (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) (hConv : ConvexAnalysisInput)
    (sys : ∀ (U : Repulsion) (T : ℝ) (hT : 0 < T), InfiniteSystemInput d U T hT) :
    ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 4 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ →
            ∀ (T : ℝ) (hT : 0 < T), T ≤ T₀ →
              ∃ μh_star : ℝ,
                IsTransitionPoint d U T μ ν μh_star ∧
                (∃ ωe ωh : (sys U T hT).InfState,
                  IsEquilibrium (sys U T hT) μ μh_star ωe ∧
                  IsEquilibrium (sys U T hT) μ μh_star ωh ∧
                  (sys U T hT).heavyDensity ωe ≤ ν ∧
                  |(sys U T hT).elecDensity ωe - freeDensity d μ| ≤ ν ∧
                  1 - ν ≤ (sys U T hT).heavyDensity ωh ∧
                  (sys U T hT).elecDensity ωh ≤ ν) := by sorry

/-- **Corollary 1.2 (Segregation).** Given `MatrixEntropyInput d`, `ConvexAnalysisInput`,
    `InfiniteSystemInput` family `sys`, `d ≥ 2`, and compact
    `D ⊆ {(ρ_e, ρ_h) : ρ_e > 0, ρ_h > 0, ρ_e + ρ_h < 1}`, there exists `U₀ > 0` (uniform in `ν`),
    and for every `0 < ν ≤ 1/4` there exists `T₀ > 0`, such that for all `U ≥ U₀`, `0 < T ≤ T₀`,
    and `p = (ρ_e, ρ_h) ∈ D`, the Legendre free energy `f` is finite (bounded supremum) and
    affine on a feasible segment `[p₁, p₂]` containing `p` whose endpoints lie within Euclidean
    distance `ν` of `(ρ_e / (1 - ρ_h), 0)` and `(0, 1)`. -/
theorem corollary_1_2 (d : ℕ) (hd : 2 ≤ d) (D : Set (ℝ × ℝ)) (hD_comp : IsCompact D)
    (hD_sub : D ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
    (hEnt : MatrixEntropyInput d) (hConv : ConvexAnalysisInput)
    (sys : ∀ (U : Repulsion) (T : ℝ) (hT : 0 < T), InfiniteSystemInput d U T hT) :
    ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 4 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ U : Repulsion, U.ge U₀ →
            ∀ (T : ℝ) (_hT : 0 < T), T ≤ T₀ →
              ∀ p ∈ D,
                ∃ (p₁ p₂ : ℝ × ℝ) (t : ℝ),
                  t ∈ Set.Icc (0 : ℝ) 1 ∧
                  p₁.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p₁.2 ∈ Set.Icc (0 : ℝ) 1 ∧
                  p₂.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p₂.2 ∈ Set.Icc (0 : ℝ) 1 ∧
                  BddAbove {v : ℝ | ∃ μ μh : ℝ, v = μ * p₁.1 + μh * p₁.2 - pressure d U T μ μh} ∧
                  BddAbove {v : ℝ | ∃ μ μh : ℝ, v = μ * p₂.1 + μh * p₂.2 - pressure d U T μ μh} ∧
                  p = ((1 - t) * p₁.1 + t * p₂.1, (1 - t) * p₁.2 + t * p₂.2) ∧
                  Real.sqrt ((p₁.1 - p.1 / (1 - p.2)) ^ 2 + p₁.2 ^ 2) ≤ ν ∧
                  Real.sqrt (p₂.1 ^ 2 + (p₂.2 - 1) ^ 2) ≤ ν ∧
                  ∀ θ ∈ Set.Icc (0 : ℝ) 1,
                    freeEnergy d U T ((1 - θ) * p₁.1 + θ * p₂.1) ((1 - θ) * p₁.2 + θ * p₂.2) =
                      (1 - θ) * freeEnergy d U T p₁.1 p₁.2 + θ * freeEnergy d U T p₂.1 p₂.2 := by sorry

/-- **Theorem 1.3(a) (Invariant equilibrium states, ergodic dichotomy, and mixture).**
    Under the same hypotheses as Theorem 1.1, there exists `U₀ > 0` (uniform in `ν`), and for
    every `0 < ν ≤ 1/4` there exists `T₀ > 0`, such that for all `μ ∈ K`, `U ≥ U₀`, `0 < T ≤ T₀`,
    at a transition point `μ_h^*` (`IsTransitionPoint`, uniqueness follows by convexity for
    `ν ≤ 1/4`, not separately stated as a Lean theorem), every equilibrium state `ω` in
    `InfState` satisfies `disagreeProb ω x y ≤ ν`, every ergodic equilibrium state has
    `heavyDensity ω ≤ ν` or `heavyDensity ω ≥ 1 - ν`, and every equilibrium state decomposes via
    `mixState` for some `θ ∈ [0, 1]` as `ω = mixState θ ω_e ω_h` of equilibrium states `ω_e, ω_h`,
    with `ω_e` electron-rich if `θ < 1` and `ω_h` heavy-rich if `θ > 0`. -/
theorem theorem_1_3_a (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) (hConv : ConvexAnalysisInput)
    (sys : ∀ (U : Repulsion) (T : ℝ) (hT : 0 < T), InfiniteSystemInput d U T hT) :
    ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 4 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ →
            ∀ (T : ℝ) (hT : 0 < T), T ≤ T₀ →
              ∃ μh_star : ℝ,
                IsTransitionPoint d U T μ ν μh_star ∧
                ∀ ω : (sys U T hT).InfState,
                  IsEquilibrium (sys U T hT) μ μh_star ω →
                  (∀ x y : Lattice d, disagreeProb (sys U T hT) ω x y ≤ ν) ∧
                  ((sys U T hT).isErgodic ω →
                    (sys U T hT).heavyDensity ω ≤ ν ∨ 1 - ν ≤ (sys U T hT).heavyDensity ω) ∧
                  (∃ (θ : ℝ) (ωe ωh : (sys U T hT).InfState),
                    θ ∈ Set.Icc (0 : ℝ) 1 ∧
                    IsEquilibrium (sys U T hT) μ μh_star ωe ∧
                    IsEquilibrium (sys U T hT) μ μh_star ωh ∧
                    ((sys U T hT).heavyDensity ωe ≤ ν ∧
                      |(sys U T hT).elecDensity ωe - freeDensity d μ| ≤ ν ∨ θ = 1) ∧
                    (1 - ν ≤ (sys U T hT).heavyDensity ωh ∧
                      (sys U T hT).elecDensity ωh ≤ ν ∨ θ = 0) ∧
                    ω = (sys U T hT).mixState θ ωe ωh) := by sorry

/-- **Theorem 1.3(b) (Canonical two-site agreement).** Under the same hypotheses as Theorem 1.1,
    there exists `U₀ > 0` (uniform in `ν`), and for every `0 < ν ≤ 1/4` there exists `T₀ > 0`,
    such that for all `μ ∈ K`, `U ≥ U₀`, `0 < T ≤ T₀`, `n_h ∈ [ν, 1 - ν]`, and all `x, y ∈ ℤ^d`,
    `liminf_{L → ∞} ⟨δ_{w_x, w_y}⟩_L ≥ 1 - ν`. -/
theorem theorem_1_3_b (d : ℕ) (hd : 2 ≤ d) (K : Set ℝ) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) (hConv : ConvexAnalysisInput)
    (sys : ∀ (U : Repulsion) (T : ℝ) (hT : 0 < T), InfiniteSystemInput d U T hT) :
    ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 4 →
        ∃ T₀ : ℝ, 0 < T₀ ∧
          ∀ μ ∈ K, ∀ U : Repulsion, U.ge U₀ →
            ∀ (T : ℝ) (_hT : 0 < T), T ≤ T₀ →
              ∀ nh ∈ Set.Icc ν (1 - ν),
                ∀ x y : Lattice d,
                  1 - ν ≤ Filter.liminf (fun L : ℕ => canonicalAgreement d L U T μ nh x y)
                    Filter.atTop := by sorry

/-- **Equation (1.3) (Freericks-Lieb-Ueltschi two-site segregation limit with lower limits).**
    Given `MatrixEntropyInput d`, `ConvexAnalysisInput`, `InfiniteSystemInput` family `sys`,
    `d ≥ 2`, and `μ ∈ (-2d, 2d)`, there exists `U₀ > 0` such that for all `U ≥ U₀` and
    `0 < n_h < 1`,
    `lim_{T → 0⁺} liminf_{|x-y| → ∞} liminf_{L → ∞} ⟨δ_{w_x, w_y}⟩_L = 1`. -/
theorem equation_1_3 (d : ℕ) (hd : 2 ≤ d) (μ : ℝ)
    (hμ : μ ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)))
    (hEnt : MatrixEntropyInput d) (hConv : ConvexAnalysisInput)
    (sys : ∀ (U : Repulsion) (T : ℝ) (hT : 0 < T), InfiniteSystemInput d U T hT) :
    ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ U : Repulsion, U.ge U₀ →
        ∀ nh ∈ Set.Ioo (0 : ℝ) 1,
          Filter.Tendsto
            (fun T : ℝ =>
              Filter.liminf
                (fun R : ℕ =>
                  sInf {v : ℝ | ∃ x y : Lattice d, R ≤ l1Dist x y ∧
                    v = Filter.liminf (fun L : ℕ => canonicalAgreement d L U T μ nh x y)
                      Filter.atTop})
                Filter.atTop)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by sorry

end FalicovKimball
