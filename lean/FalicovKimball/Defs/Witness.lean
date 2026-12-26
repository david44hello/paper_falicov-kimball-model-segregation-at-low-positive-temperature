/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Author: Dave Goel
-/
module

public import FalicovKimball.Defs.Model

/-!
# Non-Vacuity Witness for Falicov-Kimball Definitions

Constructs concrete finite-torus objects (`d = 2`, `L = 3`) for both finite repulsion
`Repulsion.finite 100` and hard-core repulsion `Repulsion.infinite`, showing that `AdmissibleDM`,
`State`, `torusAdj`, `Repulsion.ge`, and the chemical-potential / density domains are inhabited
and non-degenerate.
-/

@[expose] public section

namespace FalicovKimball

open scoped BigOperators ComplexOrder

/-- Concrete non-vacuity witness on the `3 × 3` torus (`d = 2, L = 3`):
    both finite repulsion (`U = 100`) and hard-core repulsion (`U = ∞`) possess concrete states
    with nonempty heavy set `W = {0}`, admissible density matrix `Γ = 0`, and `2 * d = 4`
    distinct nearest neighbors of `0`. -/
theorem finite_torus_nonvacuity_witness :
    let d : ℕ := 2
    let L : ℕ := 3
    letI : NeZero L := neZeroOfThreeLe (le_refl 3)
    let x0 : Torus d L := fun _ => 0
    let W : Finset (Torus d L) := {x0}
    let Γ0 : Matrix (Torus d L) (Torus d L) ℂ := 0
    (2 ≤ d) ∧
    (0 : ℝ) ∈ Set.Ioo (-(2 * (d : ℝ))) (2 * (d : ℝ)) ∧
    ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} ∧
    (Repulsion.finite 100).ge (16 * (d : ℝ)) ∧
    Repulsion.infinite.ge (16 * (d : ℝ)) ∧
    AdmissibleDM (Repulsion.finite 100) W Γ0 ∧
    AdmissibleDM Repulsion.infinite W Γ0 ∧
    (∃ f : State d L (Repulsion.finite 100), heavyDensityFinite f = 1 / 9) ∧
    (∃ f : State d L Repulsion.infinite, heavyDensityFinite f = 1 / 9) ∧
    (Finset.univ.filter (torusAdj x0)).card = 2 * d := by
  intro d L x0 W Γ0
  have hAdmFin : AdmissibleDM (Repulsion.finite 100) W Γ0 := by
    refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, fun h => by cases h⟩
    simpa [Γ0] using (Matrix.PosSemidef.one (n := Torus d L) (R := ℂ))
  have hAdmInf : AdmissibleDM Repulsion.infinite W Γ0 := by
    refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, fun _ _ _ _ => rfl⟩
    simpa [Γ0] using (Matrix.PosSemidef.one (n := Torus d L) (R := ℂ))
  have hLaw : ∀ U : Repulsion, ∃ f : State d L U, heavyDensityFinite f = 1 / 9 := by
    intro U
    refine ⟨{
      heavyLaw := fun V => if V = W then 1 else 0
      heavyLaw_nonneg := fun V => by split_ifs <;> norm_num
      heavyLaw_sum := by simp
      dm := fun _ => Γ0
      dm_admissible := fun V => by
        refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, fun _ _ _ _ => rfl⟩
        simpa [Γ0] using (Matrix.PosSemidef.one (n := Torus d L) (R := ℂ))
    }, ?_⟩
    simp [heavyDensityFinite, d, L, W]
  refine ⟨le_refl 2, by norm_num [d], by norm_num, by norm_num [Repulsion.ge, d], trivial,
    hAdmFin, hAdmInf, hLaw _, hLaw _, ?_⟩
  decide

end FalicovKimball
