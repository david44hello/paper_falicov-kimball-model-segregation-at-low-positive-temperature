/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import FalicovKimball.Defs.Model

/-!
# Regional Cutoffs (Section 4) and Multiscale Contour Reading Algorithm (Section 5)

Defines the torus `ℓ^∞` distance, regional cutoffs `gasPhi`, `gasPhiPrime`, `gasCutoff`,
localized functionals `localFe`, `localFh`, multiscale blocks `GridBlock`, deterministic
reading algorithm `(R1)-(R3)`, leaves `Leaf`, cube kinds, and contour payment `payCount`.
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators Matrix ComplexOrder

/-- One-dimensional torus distance between residues in `ZMod L`. -/
def zmodDist {L : ℕ} [NeZero L] (a b : ZMod L) : ℕ :=
  min (a - b).val (b - a).val

/-- Maximum-norm (`ℓ^∞`) distance on `Torus d L`. -/
def torusLinfDist {d L : ℕ} [NeZero L] (x y : Torus d L) : ℕ :=
  Finset.univ.sup fun j : Fin d => zmodDist (x j) (y j)

/-- Distance `v(x)` of a site `x` from `Λ \ O` in the maximum norm (`L` if `O = Λ`). -/
def distToComp {d L : ℕ} [NeZero L] (O : Finset (Torus d L)) (x : Torus d L) : ℕ :=
  if h : (Finset.univ \ O).Nonempty then
    ((Finset.univ \ O).image (fun y => torusLinfDist x y)).min' (h.image _)
  else L

/-- Clamp function `ϰ(u) = min(max(u, 0), 1)`. -/
def clamp01 (u : ℝ) : ℝ := min (max u 0) 1

/-- Regional cutoff `φ` of Section 4.1 for shifted region `O_τ = O + τ`. -/
noncomputable def gasPhi {d L : ℕ} [NeZero L] (O : Finset (Torus d L)) (w : ℕ)
    (τ x : Torus d L) : ℝ :=
  let Oτ := O.image (· + τ)
  if Oτ = Finset.univ then 1
  else Real.sin ((Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ) - 1))

/-- Exterior cutoff `φ'` of Section 4.1. -/
noncomputable def gasPhiPrime {d L : ℕ} [NeZero L] (O : Finset (Torus d L)) (w : ℕ)
    (τ x : Torus d L) : ℝ :=
  let Oτ := O.image (· + τ)
  if Oτ = Finset.univ then 0
  else Real.cos ((Real.pi / 2) * clamp01 ((distToComp Oτ x : ℝ) / (w : ℝ)))

/-- Layer cutoff `ψ_{\S 4} = (1 - φ^2 - φ'^2)^{1/2}` of Section 4.1. -/
noncomputable def gasCutoff {d L : ℕ} [NeZero L] (O : Finset (Torus d L)) (w : ℕ)
    (τ x : Torus d L) : ℝ :=
  Real.sqrt (max 0 (1 - (gasPhi O w τ x) ^ 2 - (gasPhiPrime O w τ x) ^ 2))

/-- Localized electron-rich functional `F_φ(f)` of Section 4.2. -/
noncomputable def localFe (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μL : ℝ)
    (φ : Torus d L → ℝ) (f : State d L U) : ℝ :=
  let suppPhi : Finset (Torus d L) := Finset.univ.filter fun x => φ x ≠ 0
  (∑ W : Finset (Torus d L), f.heavyLaw W *
      (elecEnergy U μ W (diagReal φ * f.dm W * diagReal φ) -
        T * ((diagReal φ * opBinEnt (f.dm W) * diagReal φ).trace).re -
        μL * ∑ x ∈ W, (φ x) ^ 2)) -
    T * shannonEnt (marginalLaw f.heavyLaw suppPhi)

/-- Localized heavy-rich functional `F_A(f)` of Section 4.3 (`A° = {x : v(x) ≥ 2}`). -/
noncomputable def localFh (d L : ℕ) [NeZero L] (U : Repulsion) (T μ μL : ℝ)
    (A : Finset (Torus d L)) (f : State d L U) : ℝ :=
  let Aint : Finset (Torus d L) :=
    if A = Finset.univ then Finset.univ else Finset.univ.filter fun x => 2 ≤ distToComp A x
  (∑ W : Finset (Torus d L), f.heavyLaw W *
      (elecEnergy U μ W (projMatrix Aint * f.dm W * projMatrix Aint) -
        T * ((projMatrix Aint * opBinEnt (f.dm W)).trace).re -
        μL * ((W ∩ A).card : ℝ))) -
    T * shannonEnt (marginalLaw f.heavyLaw A)

/-- Cube-level coordinates `Torus d (L / s)` and cube sites in `Torus d L`. -/
def cubeSites {d : ℕ} (L s : ℕ) [NeZero L] (q : Fin d → ZMod (L / s)) : Finset (Torus d L) :=
  Finset.univ.filter fun x : Torus d L => ∀ j : Fin d, (x j).val / s = (q j).val

/-- `L^∞` neighbor relation on a torus grid of side `m` (closures of cubes meet, distinct). -/
def gridNeighbor {d m : ℕ} (c c' : Fin d → ZMod m) : Prop :=
  c ≠ c' ∧ ∀ j : Fin d, c' j = c j ∨ c' j = c j + 1 ∨ c j = c' j + 1

instance instDecidableGridNeighbor {d m : ℕ} (c c' : Fin d → ZMod m) :
    Decidable (gridNeighbor c c') :=
  inferInstanceAs
    (Decidable (c ≠ c' ∧ ∀ j : Fin d, c' j = c j ∨ c' j = c j + 1 ∨ c j = c' j + 1))

/-- Boundary cubes `Q_O` of Section 4.1: cubes at `L^∞`-distance `≤ 2` from both `O_cubes`
    and its complement. -/
def boundaryCubes {d m : ℕ} [NeZero m] (Ocubes : Finset (Torus d m)) : Finset (Torus d m) :=
  Finset.univ.filter fun q =>
    (∃ q₁ ∈ Ocubes, torusLinfDist q q₁ ≤ 2) ∧ (∃ q₂, q₂ ∉ Ocubes ∧ torusLinfDist q q₂ ≤ 2)

/-- Union of sites in a collection of cubes of side `s`. -/
def unionCubes {d : ℕ} (L s : ℕ) [NeZero L] (Ocubes : Finset (Torus d (L / s))) :
    Finset (Torus d L) :=
  Ocubes.biUnion (cubeSites L s)

/-- Shift set `{0, ..., s - 1}^d` embedded into `Torus d L`. -/
def shiftVectors (d L s : ℕ) : Finset (Torus d L) :=
  (Finset.univ : Finset (Fin d → Fin s)).image fun v j => ((v j).val : ZMod L)

/-! ### 5. Multiscale Grid, Reading Algorithm (R1)-(R3), Leaves, and Contour Payment -/

/-- Level side length `ℓ_j` with `ℓ_1 = s` and `ℓ_{j+1} = ℓ_j^2` (1-indexed for `j ≥ 1`). -/
def levelSide (s : ℕ) : ℕ → ℕ
  | 0 => s
  | 1 => s
  | j + 2 => (levelSide s (j + 1)) ^ 2

/-- Level threshold `b_j = (2 - 2^{1-j}) b` (for `j ≥ 1`). -/
noncomputable def levelThresh (b : ℝ) (j : ℕ) : ℝ :=
  (2 - (2 : ℝ) ^ (1 - (j : ℤ))) * b

/-- Level gap `γ_1 = b`, `γ_j = 2^{1-j} b` (`j ≥ 2`). -/
noncomputable def levelGap (b : ℝ) (j : ℕ) : ℝ :=
  if j ≤ 1 then b else (2 : ℝ) ^ (1 - (j : ℤ)) * b

/-- Block label `e`, `h`, or `n` of Section 5.1. -/
inductive BlockLabel : Type where
  | e
  | h
  | n
  deriving DecidableEq

/-- A block of level `j` (`1 ≤ j ≤ k`) on the multiscale grid of `Torus d L`. -/
abbrev GridBlock (d s k L : ℕ) : Type :=
  Σ j : Fin k, Torus d (L / levelSide s (j.val + 1))

/-- Sites of a `GridBlock` in `Torus d L`. -/
def blockSites {d s k L : ℕ} [NeZero L] (B : GridBlock d s k L) : Finset (Torus d L) :=
  cubeSites L (levelSide s (B.1.val + 1)) B.2

/-- Label of a block `B` for heavy configuration `W` and parameter `b`. -/
noncomputable def blockLabelOf {d s k L : ℕ} [NeZero L] (b : ℝ) (W : Finset (Torus d L))
    (B : GridBlock d s k L) : BlockLabel :=
  let sites := blockSites B
  let u := ((W ∩ sites).card : ℝ) / (sites.card : ℝ)
  let bj := levelThresh b (B.1.val + 1)
  if u ≤ bj then .e
  else if 1 - bj ≤ u then .h
  else .n

/-- Children of a block `B` of level `j + 1 ≥ 2` (all level-`j` blocks contained in `B`). -/
def blockChildren {d s k L : ℕ} [NeZero L] [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (B : GridBlock d s k L) : Finset (GridBlock d s k L) :=
  if _h : 0 < B.1.val then
    let jPrev : Fin k := ⟨B.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) B.1.isLt⟩
    let ratio := levelSide s (B.1.val + 1) / levelSide s (jPrev.val + 1)
    Finset.univ.filter fun C : GridBlock d s k L =>
      ∃ hEq : C.1 = jPrev,
        ∀ i : Fin d, ((hEq ▸ C.2) i).val / ratio = (B.2 i).val
  else ∅

/-- `3B`: union of a block `B` and its `L^∞` neighbors of the same level. -/
def blockNeighborhood {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (B : GridBlock d s k L) : Finset (Torus d L) :=
  let m := L / levelSide s (B.1.val + 1)
  let nbrs : Finset (Torus d m) :=
    Finset.univ.filter fun c => c = B.2 ∨ gridNeighbor B.2 c
  nbrs.biUnion fun c => blockSites ⟨B.1, c⟩

/-- Canonical natural-number key on `GridBlock d s k L` (highest level first, then lex coords). -/
def blockKey {d s k L : ℕ} (B : GridBlock d s k L) : ℕ :=
  (k - 1 - B.1.val) * (L + 1) ^ d +
    Fin.foldl d (fun acc i => acc * (L + 1) + (B.2 i).val) 0

/-- Whether a read block `B` is deep with respect to the current read set `read` and labels `lbl`. -/
def isDeepBlock {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (read : Finset (GridBlock d s k L)) (lbl : GridBlock d s k L → BlockLabel)
    (B : GridBlock d s k L) : Prop :=
  0 < B.1.val ∧
    B ∈ read ∧
    (lbl B = .e ∨ lbl B = .h) ∧
    (∀ C ∈ blockChildren B, C ∉ read) ∧
    (∀ c' : Torus d (L / levelSide s (B.1.val + 1)),
      gridNeighbor B.2 c' → (⟨B.1, c'⟩ : GridBlock d s k L) ∈ read → lbl ⟨B.1, c'⟩ = lbl B)

/-- Final cube kind (`E`, `H`, `N`) induced by a read set `read` and block labels `lbl`. -/
noncomputable def cubeKindOf {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (read : Finset (GridBlock d s k L)) (lbl : GridBlock d s k L → BlockLabel)
    (q : Torus d (L / levelSide s 1)) : BlockLabel :=
  let B0 : GridBlock d s k L := ⟨⟨0, hk⟩, q⟩
  if B0 ∈ read then lbl B0
  else
    letI := Classical.decPred fun B : GridBlock d s k L =>
      isDeepBlock read lbl B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B
    let anc := read.filter fun B =>
      isDeepBlock read lbl B ∧ cubeSites L (levelSide s 1) q ⊆ blockSites B
    if h : anc.Nonempty then lbl (Classical.choose h) else .n

/-- Contour cubes of a cube-kind assignment `kind`: all `N`-cubes and all cubes belonging to
    an adjacent `(E, H)` pair. -/
def contourCubes {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel) : Finset (Torus d m) :=
  Finset.univ.filter fun q =>
    kind q = .n ∨
      (kind q = .e ∧ ∃ q' : Torus d m, gridNeighbor q q' ∧ kind q' = .h) ∨
      (kind q = .h ∧ ∃ q' : Torus d m, gridNeighbor q q' ∧ kind q' = .e)

/-- Distance `dist(Q)` of a cube `q` from the contour (`⊤` if contour is empty). -/
def contourDist {d m : ℕ} [NeZero m] (kind : Torus d m → BlockLabel) (q : Torus d m) :
    WithTop ℕ :=
  let C := contourCubes kind
  if h : C.Nonempty then
    (((C.image (fun q' => torusLinfDist q q')).min' (h.image _) : ℕ) : WithTop ℕ)
  else ⊤

/-- Pick the unique element of a nonempty finset of blocks minimizing `blockKey`
    (tactic-free). -/
noncomputable def pickFirstBlock {d s k L : ℕ}
    (cands : Finset (GridBlock d s k L)) (h : cands.Nonempty) : GridBlock d s k L :=
  let minK := (cands.image blockKey).min' (h.image blockKey)
  have hmem : minK ∈ cands.image blockKey := Finset.min'_mem _ _
  Classical.choose (Finset.mem_image.mp hmem)

/-- One deterministic step of `(R2)`/`(R3)` of the reading algorithm. -/
noncomputable def readingStep {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel)
    (read : Finset (GridBlock d s k L)) : Finset (GridBlock d s k L) :=
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  letI := Classical.decPred fun B : GridBlock d s k L =>
    0 < B.1.val ∧ ¬ isDeepBlock read lbl B ∧ ∃ C ∈ blockChildren B, C ∉ read
  let r2Cands := read.filter fun B =>
    0 < B.1.val ∧ ¬ isDeepBlock read lbl B ∧ ∃ C ∈ blockChildren B, C ∉ read
  if h2 : r2Cands.Nonempty then
    read ∪ blockChildren (pickFirstBlock r2Cands h2)
  else
    let kind := cubeKindOf hk read lbl
    let C := contourCubes kind
    letI := Classical.decPred fun B : GridBlock d s k L =>
      isDeepBlock read lbl B ∧
        ∃ q : Torus d (L / levelSide s 1),
          cubeSites L (levelSide s 1) q ⊆ blockSites B ∧
          ∃ q' ∈ C, torusLinfDist q q' ≤ M
    let r3Cands := read.filter fun B =>
      isDeepBlock read lbl B ∧
        ∃ q : Torus d (L / levelSide s 1),
          cubeSites L (levelSide s 1) q ⊆ blockSites B ∧
          ∃ q' ∈ C, torusLinfDist q q' ≤ M
    if h3 : r3Cands.Nonempty then
      read ∪ blockChildren (pickFirstBlock r3Cands h3)
    else read

/-- Initial read set `(R1)`: all blocks of the top level `k`. -/
def initialRead {d s k L : ℕ} [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) : Finset (GridBlock d s k L) :=
  Finset.univ.filter fun B : GridBlock d s k L => B.1 = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

/-- Final read set after running `(R1)-(R3)` to termination (structural fuel recursion). -/
noncomputable def runReading {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (lbl : GridBlock d s k L → BlockLabel) :
    Finset (GridBlock d s k L) :=
  let fuel := Fintype.card (GridBlock d s k L)
  Nat.iterate (readingStep hk M lbl) fuel (initialRead hk)

/-- A leaf `λ`: the finite set of read blocks together with their labels on read blocks. -/
structure Leaf (d s k L : ℕ) where
  read : Finset (GridBlock d s k L)
  label : GridBlock d s k L → Option BlockLabel

/-- The leaf `λ(W)` produced by the reading algorithm on heavy configuration `W`. -/
noncomputable def leafOf {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (M : ℕ) (b : ℝ) (W : Finset (Torus d L)) : Leaf d s k L :=
  let lbl := blockLabelOf b W
  let rd := runReading hk M lbl
  ⟨rd, fun B => if B ∈ rd then some (lbl B) else none⟩

/-- Cube kind determined solely by a leaf `λ`. -/
noncomputable def leafCubeKind {d s k L : ℕ} [NeZero L]
    [∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (lam : Leaf d s k L) : Torus d (L / levelSide s 1) → BlockLabel :=
  cubeKindOf hk lam.read (fun B => (lam.label B).getD .n)

/-- Contour payment `Pay(λ) = #N + #{(Q, Q') neighbors : Q ∈ E, Q' ∈ H}`. -/
noncomputable def payCount {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (lam : Leaf d s k L) : ℕ :=
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  let kind := leafCubeKind hk lam
  (Finset.univ.filter fun q => kind q = .n).card +
    ((Finset.univ.product Finset.univ).filter fun p =>
      gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card

/-- Localized contour payment `Pay_A(λ)` restricted to cubes contained in `A ⊆ Λ`. -/
noncomputable def payCountIn {d s k L : ℕ} [NeZero L]
    [hgrid : ∀ j : Fin k, NeZero (L / levelSide s (j.val + 1))]
    (hk : 0 < k) (lam : Leaf d s k L) (A : Finset (Torus d L)) : ℕ :=
  letI : NeZero (L / levelSide s 1) := hgrid ⟨0, hk⟩
  let kind := leafCubeKind hk lam
  let inA (q : Torus d (L / levelSide s 1)) : Prop :=
    cubeSites L (levelSide s 1) q ⊆ A
  (Finset.univ.filter fun q => inA q ∧ kind q = .n).card +
    ((Finset.univ.product Finset.univ).filter fun p =>
      inA p.1 ∧ inA p.2 ∧ gridNeighbor p.1 p.2 ∧ kind p.1 = .e ∧ kind p.2 = .h).card

end FalicovKimball
